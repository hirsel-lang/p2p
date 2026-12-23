# Peer-to-peer wire protocols

This local Hirsel package supplies independent codecs and byte-driven engines. It has no authenticated transport. Use an authenticated channel before releasing application data or trusting peer declarations. Beyond the toolchain standard library it depends only on [`hirsel.ai/proto`](https://github.com/hirsel-lang/proto), which reads the protobuf fields.

## Addresses and identity

`multiformats.read_varint` advances the offset on success only. It accepts minimal encodings of up to 63 bits. `multihash` hashes input with code 0 (identity) or 18 (SHA2-256). `digest` decodes one complete multihash. Raw base58btc preserves leading zeroes, while `multibase` adds the z prefix. Base conversion is quadratic, so bound arbitrary input first.

`parse_addr` produces binary multiaddrs and `format_addr` consumes them exactly. Supported components are ip4, ip6, dns4, dns6, tcp, udp, quic-v1, ws, p2p and p2p-circuit. This strict profile accepts canonical IP literals, mapped IPv6 with dotted suffix, lowercase ASCII DNS labels without a terminal dot, decimal ports without leading zeroes and raw base58btc PeerIds. The limits are 4096 binary bytes and 32768 text bytes. Routing, name resolution and relay services belong to the caller.

`peer_id.encode` and `decode` require exactly two protobuf fields in order, minimal varints, explicit type including RSA zero, and no duplicates, unknowns or trailing bytes. This deliberately applies the encoder's determinism rules on input. Ed25519 keys pass Hirsel's length, canonical-y and weak-point checks. Compressed secp256k1 keys have 33 bytes and prefix 02 or 03. RSA and ECDSA data are opaque SPKI bytes with a profile length of 39 through 8192. The codec does no DER or curve validation for those algorithms.

`derive` inlines encoded keys up to 42 bytes and hashes longer keys. `verify` checks the binding between an encoded key and a binary PeerId. Proof of possession requires a separate signature check. `parse` also accepts CIDv1 libp2p-key in lowercase unpadded base32 or z-prefixed base58btc. `display` emits raw base58btc.

## Driving protocols

* Start both multistream roles with `multistream.start`. Send its output before waiting for input. The dialer pipelines the first proposal. Each refusal advances to the next choice. Call `feed` with a mutable offset, flush appended replies and inspect `status`. On selection the suffix beginning at the offset belongs to the next layer. Tokens include a newline and occupy at most 1024 bytes. At EOF call `multistream.finish`. A listener answers [optional listing requests](https://github.com/multiformats/multistream-select#ls-example-in-detail) with nested tokens and a final newline, or `na` if the listing body would exceed 4096 bytes. Dialers can use `start_listing` to pipeline `ls` and `take_listing` for the advisory result. A list or `na` starts the same ordered proposals.
* Move an output buffer into `wire.writer`, offer `wire.remaining` to the transport and call `wire.advance` with the actual number written. Zero progress preserves the suffix. An excessive count fails without advancing. Keep the writer across stalls and finish its suffix before polling another frame.
* `wire.reader` accepts Noise, Identify, Ping or Token. Each `wire.feed` returns at most one body and advances the caller's offset. Continue on remaining bytes. At EOF check `wire.finish` for a partial frame. Discard a failed reader.
* `ping.feed` echoes each complete 32-byte block. The initiator supplies its own random challenge and checks `ping.matches`. `identify.frame` writes one delimited message. Pass each body to `identify.decode` with the authenticated PeerId. It checks every present key and supports separate signed-record frames. Addresses and signed records remain unverified raw bytes. The message limit is 4096 bytes.
* `hirsel.ai/proto`'s reader accepts unknown varint, fixed32, fixed64 and length-delimited fields and skips them. It rejects groups and malformed lengths. A field tag can occupy five bytes and any other varint ten. Repeated identity keys and Noise signatures are refused.

## Yamux ownership and funding

One owner calls `yamux.new(client, budget, pending_max)`. Allocate the budget from the owner's ordinary task limit. `reservation(n)` prices the stream table, a 64-entry control queue, 256 ranges of skipped peer IDs, a line of 256 unsent opens, header carry, one output frame, each stream's 256 KiB receive window and 16 KiB send slot, 64 KiB for the unread ends of finished streams and a second table row per stream that also pays for the headers of eight chunks, using charge-v1. The caller budgets separately for its input and returned data, driver buffers, stack and application state. The caller must keep this planned capacity available in the task. The engine takes little of it before it is needed: the stream table grows with the open streams, and a stream holds only its unread bodies and the frame it has queued. The payload budget does not bound the memory of the whole process. Both directions have a separate pending count bounded by pending_max, within the shared capacity of up to 256 streams.

1. Drain `poll_output` in order, finishing each write before taking another. Use `feed` for a chunk or `step` with an offset for at most one frame. A partial data frame reserves its entire credit on header arrival. Unknown and rejected streams drain their bodies. Peers may open their stream IDs in any order: a SYN is accepted if its ID has the correct parity and was never used on this connection. The engine remembers the 256 highest ranges of skipped IDs. A SYN for an ID in a lower range is refused like a reused one, with `Protocol`, and ends the connection.
2. `open_stream` queues SYN immediately if there is a place and fewer than `pending_max` opens are unacknowledged. Otherwise the stream waits in line, first come first served, and `send`, `recv`, `close` and `release` return Blocked until its turn. The engine has no clock: keep your own deadline and call `reset` when it passes. That leaves the line and sends nothing, and the peer sees a gap in the IDs. `open_stream` itself returns Blocked while 256 opens are unsent. `active` counts streams with a place and ended ones you have not released. Waiting absorbs bursts. It can't help when calls arrive faster than places free up: with P places and a round trip of T seconds, that is about P / T calls a second. `accept_stream` acknowledges the pending inbound stream with the lowest ID. Excess incoming opens get a reset. Exhausting the bounded reply queue ends the connection. On a protocol failure drain the terminal GoAway if possible.
3. `send` returns the accepted prefix length. Retry only the unused suffix when writable. Control frames precede round-robin data. `recv` returns Blocked until bytes or EOF arrive. Only consumption makes window credit eligible for output, and it goes out once at least 16 KiB of it has built up on a stream. Empty success means EOF. `close` queues a half-close after outstanding data. A stream gives up its place as soon as both sides have ended it or either has reset it, because the peer may open its next stream right behind its last frame. Until `release` it keeps its table row, and unread bytes beyond the first 64 KiB of all such streams, less any loan they still hold, count towards places. With n places the table holds at most 2n streams, so an application that never releases runs out of rows, not of memory. `release` recycles a drained, reset or terminated stream. A local `reset` releases immediately.
4. Normal GoAway stops new opens, including waiting ones, which then return Closed. Established streams drain. After remote GoAway, unsent pending opens stop and previously dispatched unacknowledged writes are uncertain. Call `disconnect` on transport loss and inspect `uncertain` before releasing slots. Handing payload to the writer counts as possible execution even before ACK. Neither an ACK nor a transport reply proves application completion. Only the application can resolve uncertainty or authorize replay.
5. A stream's window starts at 256 KiB and never falls below it while its reader keeps up. That limits one stream to 256 KiB per round trip. Windows can grow from budget that no stream needs. Budgets under 4 MiB are first divided into streams, so 2 MiB gives 7. From 4 MiB up, 3/16 of the budget, at most 3 MiB, is set aside before that for growth and the 64 KiB of unread ends, so 16 MiB gives 48 streams and just under 3 MiB for growth. A budget equal to `reservation(n)` gives exactly n streams and no growth. Pass that when the number of streams matters more: 16 MiB divided only into streams would hold 59. For both, pass `reservation(n)` plus 3 MiB: 19 MiB gives 59 streams and full growth.
6. Growth needs `yamux.path(rtt_us, min_rtt_us)` with fresh round-trip times of the carrier, such as the kernel's from `net.read_info`, before each `feed`. If you never call it, or pass 0, every window stays at 256 KiB. The engine then times rounds with a ping of its own, at most one at a time. A stream that read most of its window in a round gets a longer one, up to 3 MiB for one stream, while the round trip stays near its minimum. On paths over about 10 ms, once no stream has read only a little for about a second of round trips, it only has to stay near its usual value from while no window was longer, counted as at most an eighth above the minimum, because then no small call waits behind the bulk. A longer round trip means a queue: windows then shrink towards what the path needs without it, and grow again in small steps that double with each round the queue stays away. A slow reader or a peer that never answers the ping gets no growth. Growth and shrinking never take back credit that was sent, and all streams can still open with 256 KiB. A stream that goes idle keeps its longer window until it ends.
7. A peer may send a body as long as the stream's remaining credit in one frame. A longer one ends the connection with `Protocol`. Bodies are stored as they arrive, so an announced length allocates nothing.
8. The optional `tcp.flush` and `tcp.pump` use caller-owned split socket halves and a deadline. One pump flushes, reads up to 16 KiB and flushes reactions. `pump` also calls `path`. This synchronous driver can wait on a blocked writer. Full-duplex event loops can drive the engine directly over their own transports. Set `notsent_lowat` to 16384 on the socket when small requests share it with bulk data. Bulk bytes then wait in the engine, where requests take turns with them, instead of ahead of them in the kernel. Without it, small requests can wait for seconds on a long path that loses packets. Each loss makes TCP send more slowly, but a window that has grown stays long, so up to 3 MiB of bulk sits unsent in the sender's socket with every request behind it. The receiver's round-trip time does not show that queue, so the window does not shrink. Measured with one upload and 100 requests a second at 150 ms with 0.1% loss each way: the slowest tenth of requests took 2.9 s or more, and 0.3 s or more with the setting. It only covers what its own side sends, so set it on both peers. If a peer can't set it and its small requests matter more than its upload speed, drive the engine without `pump` and don't call `path`: windows then stay at 256 KiB.

This package has no live encrypted connection yet. The one that comes must call `path` like the TCP helper does, or its windows stay at 256 KiB.

[`proofs/credit`](proofs/credit/README.md) proves in Lean that receive credit is conserved, stays inside the budget with any mix of loans, is never taken back once sent and is returned once read.

## Noise scope

`noise_wire.frame` prefixes a nonempty message of up to 65535 bytes with its big-endian length. Payloads for messages two and three carry identity key, signature and optional certificate hashes and muxer lists. `verify_ed25519` checks the expected identity and the signature over the public static key with the libp2p domain prefix. Process extensions only after authentication and completion. Choose the first common initiator preference, fall back to multistream on an absent list, and abort on disjoint lists.

`transcript` starts with the 32-byte protocol name and hashes the prologue, including an empty one. `absorb` follows XX public wire token order, including empty opening payload and encrypted static and payload bytes. Hashing recorded ciphertext authenticates nothing. For [libp2p XX](https://github.com/libp2p/specs/blob/master/noise/README.md#xx), feed each complete unprefixed handshake body to `absorb_message` in order. It requires a 32-byte opening with empty payload, then at least 96 and 64 bytes respectively for the public tokens, encrypted statics and authentication tags. It checks layout before changing the transcript. Only authenticated decryption could establish what the payloads contain.

### Runtime and compiler requirements for live XX

Live XX stops at the first key derivation. The missing operations must keep every private value opaque on all backends.

1. **Reusable X25519 agreement.** Available: `secret.agreement_key` makes a fresh key and exposes only its public half, and `secret.agree_with` borrows it for each DH token.
2. **Protected [MixKey](https://noiseprotocol.org/noise.html#the-symmetricstate-object).** Support HKDF-SHA256 with a public initial then protected chaining key as salt, protected DH input and empty info. Return two dependent 32-byte outputs from one expansion. The first is the next protected chaining key. The second is a protected ChaCha20-Poly1305 key with the appropriate seal or open permission. The current public-salt, single-output HKDF cannot do this.
3. **Protected Split.** Support the same expansion with final protected chaining key and zero-length input. Return separate initiator-to-responder and responder-to-initiator keys in that order, with opposite seal/open permissions on the two peers. Reset each cipher counter at key installation. No DH, secret schedule, transport encryption or application release is implemented here.

## Offline evidence

Run `hirsel check --frozen`, `hirsel fmt --check .` and `hirsel test --frozen --rerun --all --grant Tasks -j 2`. Only the simulated TCP test requires Tasks. No real network grants are needed. Every command here reads the locked `proto` and `bitpack` from the package store; add `--package-store STORE` if yours is not the default. CI builds one with the shared `hirsel-package-store` action.

* [libp2p specs](https://github.com/libp2p/specs/tree/5f432e114507f910297e3c1093c0b9e0eed9a1f6) supply four public keys, PeerId examples, the Yamux header layout and Noise schema. The key hashes use independent SHA-256 expectations. [Multiaddr codes](https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/protocols.csv) determine the address fixtures.
* Yamux frames and the [Identify](https://github.com/libp2p/go-libp2p/blob/5ab8b55a7ce45e68d1b568c73ba762a0f266e2c5/p2p/protocol/identify/pb/identify.proto) and [Noise](https://github.com/libp2p/go-libp2p/blob/5ab8b55a7ce45e68d1b568c73ba762a0f266e2c5/p2p/security/noise/pb/payload.proto) protobuf fixtures were assembled independently from the pinned layouts. The sequential-byte signature exercises framing only. The separate signature fixture was signed offline with Python cryptography Ed25519 over the domain prefix and RFC 7748 Alice public key. Only public values are retained.
* The synthetic XX bodies each start at byte zero and count up for 32, 111 and 75 bytes. Independent SHA-256 expectations hash the protocol name with empty prologue, then each previous hash concatenated with the next token. Token lengths are (32, 0), (32, 48, 31) and (48, 27). These opaque samples exercise transcript boundaries only.
* [Cacophony](https://github.com/mcginty/snow/blob/043f45f2c68194f9ff03b7bf940e60c3b7df44c1/tests/vectors/cacophony.txt) supplies the three public handshake messages, prologue and expected XX hash. The empty opening hashes were calculated independently with SHA-256. These tests establish no live Go or Rust interoperability.

## Synthetic loopback interoperability

From the package root, build the local endpoint and run the independent peer.

```sh
hirsel build tools --frozen --grant Clock --grant Stdout --grant 'Net=Connect 127.0.0.1/32 1-65535;Listen 127.0.0.1/32 0-65535' -o endpoint
python3 tools/interop_synthetic_peer.py endpoint
```

Only the endpoint receives a loopback Net grant. Each case opens a fresh TCP connection on 127.0.0.1 with a kernel-assigned port.

The Python peer encodes public wire formats independently. Both roles exercise multistream listing and fallback, split Ping and Identify, and [Yamux](https://github.com/hashicorp/yamux/blob/master/spec.md) stream and connection control. The endpoint forces one-byte reads for small frames and combines selection with the first five payload bytes in a single feed where applicable. This keeps the split and over-read checks independent of TCP packet boundaries. The Identify receiver returns its re-encoding on stdout so that the protocol stays one-way.

These tests use public identity fixtures and plaintext streams. Noise coverage is limited to the two-byte length boundary. The checks establish neither authenticated transport nor compatibility with a deployed peer.

## Plaintext Yamux flow-control interop only

`tools/kubo` runs the Yamux engine against a stock Kubo over loopback TCP, with us dialling or Kubo dialling. It covers bulk Ping streams beside small Identify requests and a stalled stream, resets with unread data, many streams opened at once by either side, opens that wait for a place or are cancelled while waiting, closes from both sides and returned credit. `/plaintext/2.0.0` authenticates and encrypts nothing, so a pass says nothing about authenticated libp2p transport.

```sh
cd tools/kubo
hirsel build . --frozen -o kubo
./kubo 127.0.0.1:5001 127.0.0.1:4001 dial
./kubo 127.0.0.1:5001 127.0.0.1:4001 accept
```

The addresses are Kubo's RPC and swarm listeners. Run both programs in a container with `--network none` and a throwaway repository: `ipfs init --profile test`, no bootstrap peers, `Routing.Type` `none`, `Swarm.ResourceMgr.Enabled` `false`, then `ipfs daemon --disable-transport-encryption`. Checked with `ipfs/kubo` v0.43.2, `sha256:31b965f24ee47e3cb3832a5e3973f5102dd643932a9621a8c2fd7dbe5a0a799b`. A session has 20 seconds and takes about 10, so an overloaded machine can fail it.

## Mixed traffic

`tools/mixed` runs one case of the shared [mixed-traffic scenario](https://github.com/hirsel-lang/hirsel/tree/main/tools/perf/portable/mixed) with bulk streams, slow or stopped readers and small calls on one Yamux connection. It writes a trace for that harness's judge and exits with 1 when the trace is not a complete record of one connection.

```sh
cd tools/mixed
hirsel build . --release --frozen -o mixed
./mixed --scenario scenario.json --case budget --trace trace.json
```

That runs both peers in one process, which leaves `cpu_us` empty. To measure the CPU time of each peer, start the server first and the client second, on one machine:

```sh
./mixed --scenario scenario.json --case budget --serve 127.0.0.2:47810 &
./mixed --scenario scenario.json --case budget --trace trace.json --server 127.0.0.2:47810
```

With `--capture FILE` the client also counts the packets that carried window updates. `tcpdump -U -s 96 -w - tcp port 47810 > FILE` must be running before the client starts, on an interface without segmentation offloads. The client refuses a capture that misses any byte of the run. Capturing costs CPU time, so measure that in a run of its own.

Paths are relative to the working directory. Cases on a virtual clock use a simulated ordered carrier, so they cover neither TCP nor packet loss. Yamux promises each admitted stream 256 KiB. When the case's streams need more than its budget, the budget is raised to fit them and the trace reports that promise.

MetalBear's [Rammux post](https://metalbear.com/blog/rammux/) and [transit rules](https://github.com/Razz4780/rammux/blob/13e538f3bd69aa2db87fa3dbd6d3789f03c81a04/TRANSIT_CONTROL.md) prompted this test. It uses none of their code, and their results belong to their own configuration.
