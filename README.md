# Peer-to-peer wire protocols

This local Hirsel package supplies independent codecs and byte-driven engines. It has no authenticated transport. Use an authenticated channel before releasing application data or trusting peer declarations. The sole dependency is the toolchain standard library.

## Addresses and identity

`multiformats.read_varint` advances the offset on success only. It accepts minimal encodings of up to 63 bits. `multihash` hashes input with code 0 (identity) or 18 (SHA2-256). `digest` decodes one complete multihash. Raw base58btc preserves leading zeroes, while `multibase` adds the z prefix. Base conversion is quadratic, so bound arbitrary input first.

`parse_addr` produces binary multiaddrs and `format_addr` consumes them exactly. Supported components are ip4, ip6, dns4, dns6, tcp, udp, quic-v1, ws, p2p and p2p-circuit. This strict profile accepts canonical IP literals, mapped IPv6 with dotted suffix, lowercase ASCII DNS labels without a terminal dot, decimal ports without leading zeroes and raw base58btc PeerIds. The limits are 4096 binary bytes and 32768 text bytes. Routing, name resolution and relay services belong to the caller.

`peer_id.encode` and `decode` require exactly two protobuf fields in order, minimal varints, explicit type including RSA zero, and no duplicates, unknowns or trailing bytes. This deliberately applies the encoder's determinism rules on input. Ed25519 keys pass Hirsel's length, canonical-y and weak-point checks. Compressed secp256k1 keys have 33 bytes and prefix 02 or 03. RSA and ECDSA data are opaque SPKI bytes with a profile length of 39 through 8192. The codec does no DER or curve validation for those algorithms.

`derive` inlines encoded keys up to 42 bytes and hashes longer keys. `verify` checks the binding between an encoded key and a binary PeerId. Proof of possession requires a separate signature check. `parse` also accepts CIDv1 libp2p-key in lowercase unpadded base32 or z-prefixed base58btc. `display` emits raw base58btc.

## Driving protocols

* Start both multistream roles with `multistream.start`. Send its output before waiting for input. The dialer pipelines the first proposal. Each refusal advances to the next choice. Call `feed` with a mutable offset, flush appended replies and inspect `status`. On selection the suffix beginning at the offset belongs to the next layer. Tokens include a newline and occupy at most 1024 bytes.
* `wire.reader` accepts Noise, Identify, Ping or Token. Each `wire.feed` returns at most one body and advances the caller's offset. Continue on remaining bytes. At EOF check `wire.finish` for a partial frame. Discard a failed reader.
* `ping.feed` echoes each complete 32-byte block. The initiator supplies its own random challenge and checks `ping.matches`. `identify.frame` writes one delimited message. Pass each body to `identify.decode` with the authenticated PeerId. It checks every present key and supports separate signed-record frames. Addresses and signed records remain unverified raw bytes. The message limit is 4096 bytes.
* The shared protobuf reader accepts unknown varint, fixed32, fixed64 and length-delimited fields and skips them. It rejects groups and malformed lengths. Outer protobuf varints can occupy ten bytes. Repeated identity keys and Noise signatures are refused. The wire subset is local because the reference proto package's pinned bitpack dependency uses an incompatible package encoding.

## Yamux ownership and funding

One owner calls `yamux.new(client, budget, pending_max)`. Allocate the budget from the owner's ordinary task limit. `reservation(n)` prices the stream table, a 64-entry control queue, header carry, one output frame and each stream's 256 KiB receive ring and 16 KiB send slot using charge-v1. The caller budgets separately for its input and returned data, driver buffers, stack and application state. The caller must keep this planned capacity available in the task. Receive rings are allocated on first body input. Both directions have a separate pending count bounded by pending_max, within the shared capacity of up to 256 streams.

1. Drain `poll_output` in order, finishing each write before taking another. Use `feed` for a chunk or `step` with an offset for at most one frame. A partial data frame reserves its entire credit on header arrival. Unknown and rejected streams drain their bodies. This profile requires increasing peer SYN IDs with the correct parity.
2. `open_stream` queues SYN immediately. `accept_stream` acknowledges the oldest pending inbound stream. Excess incoming opens get a reset. Exhausting the bounded reply queue ends the connection. On a protocol failure drain the terminal GoAway if possible.
3. `send` returns the accepted prefix length. Retry only the unused suffix when writable. Control frames precede round-robin data. `recv` returns Blocked until bytes or EOF arrive. Only consumption makes window credit eligible for output. Empty success means EOF. `close` queues a half-close after outstanding data. `release` recycles a drained, reset or terminated slot. A local `reset` releases immediately.
4. Normal GoAway stops new opens. Established streams drain. After remote GoAway, unsent pending opens stop and previously dispatched unacknowledged writes are uncertain. Call `disconnect` on transport loss and inspect `uncertain` before releasing slots. Handing payload to the writer counts as possible execution even before ACK. Neither an ACK nor a transport reply proves application completion. Only the application can resolve uncertainty or authorize replay.
5. The optional `tcp.flush` and `tcp.pump` use caller-owned split socket halves and a deadline. One pump flushes, reads up to 16 KiB and flushes reactions. This synchronous driver can wait on a blocked writer. Full-duplex event loops can drive the engine directly over their own transports.

## Noise scope

`noise_wire.frame` prefixes a nonempty message of up to 65535 bytes with its big-endian length. Payloads for messages two and three carry identity key, signature and optional certificate hashes and muxer lists. `verify_ed25519` checks the expected identity and the signature over the public static key with the libp2p domain prefix. Process extensions only after authentication and completion. Choose the first common initiator preference, fall back to multistream on an absent list, and abort on disjoint lists.

`transcript` starts with the 32-byte protocol name and hashes the prologue, including an empty one. `absorb` follows XX public wire token order, including empty opening payload and encrypted static and payload bytes. Hashing recorded ciphertext authenticates nothing. Live XX stops before the first ee agreement. MixKey and Split need Platform 06 protected derivation with protected salt, dependent outputs and empty input. The same opaque ephemeral must support ee and es for the initiator or ee and se for the responder. This awaits Strategy's reusable agreement API. No DH, secret schedule, session encryption or application release is implemented.

## Offline evidence

Run `hirsel check --frozen`, `hirsel fmt --check .` and `hirsel test --frozen --rerun --backend eval,cranelift,llvm`. Only the simulated TCP test requires Tasks. No real network grants are needed.

* [libp2p specs](https://github.com/libp2p/specs/tree/5f432e114507f910297e3c1093c0b9e0eed9a1f6) supply four public keys, PeerId examples, the Yamux header layout and Noise schema. The key hashes use independent SHA-256 expectations. [Multiaddr codes](https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/protocols.csv) determine the address fixtures.
* Yamux frames and the [Identify](https://github.com/libp2p/go-libp2p/blob/5ab8b55a7ce45e68d1b568c73ba762a0f266e2c5/p2p/protocol/identify/pb/identify.proto) and [Noise](https://github.com/libp2p/go-libp2p/blob/5ab8b55a7ce45e68d1b568c73ba762a0f266e2c5/p2p/security/noise/pb/payload.proto) protobuf fixtures were assembled independently from the pinned layouts. The sequential-byte signature exercises framing only. The separate signature fixture was signed offline with Python cryptography Ed25519 over the domain prefix and RFC 7748 Alice public key. Only public values are retained.
* [Cacophony](https://github.com/mcginty/snow/blob/043f45f2c68194f9ff03b7bf940e60c3b7df44c1/tests/vectors/cacophony.txt) supplies the three public handshake messages, prologue and expected XX hash. The empty opening hashes were calculated independently with SHA-256. These tests establish no live Go or Rust interoperability.
