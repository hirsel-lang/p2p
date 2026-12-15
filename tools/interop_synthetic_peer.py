"""Loopback-only wire tests against a freshly compiled Hirsel endpoint.

Wire references: multiformats/multistream-select (including the ls example),
hashicorp/yamux spec.md, libp2p/specs (ping, identify, peer-ids and noise).
All reference encodings below use only the Python standard library.
"""

import argparse
import collections
import itertools
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import traceback


ROOT = Path(__file__).resolve().parents[1]
HOST = "127.0.0.1"
TIMEOUT = 12
HEADER = b"/multistream/1.0.0"
MUX = b"/yamux/1.0.0"
PING = b"/ipfs/ping/1.0.0"
IDENTIFY = b"/ipfs/id/1.0.0"


def build(hirsel, work, backend):
    # The package stays a library. Only the temporary workspace has a Net grant.
    (work / "hirsel.hcfg").write_text('pkg_v1.Workspace(members: ["p2p", "tools"])\n')
    package = work / "p2p"
    package.mkdir()
    shutil.copyfile(ROOT / "hirsel.hcfg", package / "hirsel.hcfg")
    for tree in ("src", "tests"):
        shutil.copytree(ROOT / tree, package / tree)
    tools = work / "tools"
    tools.mkdir()
    shutil.copyfile(ROOT / "tools/endpoint.hcfg", tools / "hirsel.hcfg")
    shutil.copyfile(ROOT / "tools/endpoint.hirsel", tools / "endpoint.hirsel")
    exe = work / "endpoint"
    subprocess.run(
        [hirsel, "build", "tools", "--offline", "--backend", backend,
         "--grant", "Clock", "--grant", "Stdout",
         "--grant", "Net=Connect 127.0.0.1/32 1-65535;Listen 127.0.0.1/32 0-65535",
         "-o", exe],
        cwd=work, check=True,
    )
    return exe


def exact(sock, size):
    buf = bytearray()
    while len(buf) < size:
        chunk = sock.recv(min(size - len(buf), 4096))
        if not chunk:
            raise EOFError(f"received {len(buf)}/{size} bytes")
        buf.extend(chunk)
    return bytes(buf)


def expect(sock, data):
    got = exact(sock, len(data))
    if got != data:
        raise AssertionError(f"received {got[:64]!r}, expected {data[:64]!r}")


def split(sock, data):
    for b in data:
        sock.sendall(bytes([b]))


def varint(n):
    buf = bytearray()
    while n >= 128:
        buf.append(128 | (n & 127))
        n >>= 7
    buf.append(n)
    return bytes(buf)


def sized(data):
    return varint(len(data)) + data


def token(text):
    return sized(text + b"\n")


def negotiate(sock, dialer, protocol, payload=b""):
    """Perform ls, two refusals and selection. Pipeline any first payload."""
    listing = token(token(protocol))
    split(sock, token(HEADER))
    expect(sock, token(HEADER))
    if dialer:
        split(sock, token(b"ls"))
        expect(sock, listing)
        for proposal in (b"/a", b"/b"):
            split(sock, token(proposal))
            expect(sock, token(b"na"))
        sock.sendall(token(protocol) + payload[:5])
        expect(sock, token(protocol))
    else:
        expect(sock, token(b"ls"))
        split(sock, listing)
        for proposal in (b"/a", b"/b"):
            expect(sock, token(proposal))
            split(sock, token(b"na"))
        expect(sock, token(protocol))
        sock.sendall(token(protocol) + payload[:5])
    split(sock, payload[5:])


def ping(sock, dialer):
    if dialer:
        challenge = bytes(range(32))
        negotiate(sock, True, PING, challenge)
        expect(sock, challenge)
    else:
        negotiate(sock, False, PING)
        challenge = exact(sock, 32)
        assert challenge == b"0123456789abcdef0123456789abcdef"
        split(sock, challenge)


def field(number, data):
    return varint(number << 3 | 2) + sized(data)


# RFC 8032 section 7.1, two distinct valid Ed25519 public keys.
PUBLIC = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
OTHER = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")


def key(raw):
    return b"\x08\x01" + field(2, raw)


def identify(sock, dialer):
    protocols = field(3, PING) + field(3, IDENTIFY)
    if dialer:
        negotiate(sock, True, IDENTIFY)
        expected = field(1, key(PUBLIC)) + protocols + field(6, b"synthetic/1")
        expect(sock, sized(expected))
        return
    address = bytes.fromhex("047f000001060fa1")
    body = (field(2, address) + protocols + field(4, address)
            + field(5, b"/ipfs/0.1.0") + field(6, b"synthetic/" + b"x" * 64))
    # Exercise all supported unknown wire types, including multi-byte tags.
    unknown = (varint(16 << 3) + varint(300) + varint(17 << 3 | 1) + bytes(8)
               + field(18, b"skip") + varint(19 << 3 | 5) + bytes(4))
    first = field(1, key(PUBLIC))
    negotiate(sock, False, IDENTIFY, sized(first + unknown + body))
    return sized(first + body)  # canonical re-encoding sent to stdout


def wrong_peer(sock, dialer):
    negotiate(sock, dialer, IDENTIFY, sized(field(1, key(OTHER))))


DATA, UPDATE, KEEPALIVE, AWAY = range(4)
SYN, ACK, FIN, RST = 1, 2, 4, 8
WINDOW = 256 * 1024


def frame(kind, flags=0, stream=0, value=0, version=0):
    return struct.pack("!BBHII", version, kind, flags, stream, value)


def data(stream, body, flags=0):
    return frame(DATA, flags, stream, len(body)) + body


def multistream(sock, dialer):
    negotiate(sock, dialer, MUX, frame(KEEPALIVE, SYN, 0, 0xFE12AB34))
    expect(sock, frame(KEEPALIVE, ACK, 0, 0xFE12AB34))


def ids(dialer):
    return (1, 2) if dialer else (2, 1)


def interleave(sock, dialer):
    a, remote = ids(dialer)
    b = a + 2
    expect(sock, frame(UPDATE, SYN, remote))
    split(sock, frame(UPDATE, SYN, a) + frame(UPDATE, SYN, b) + frame(UPDATE, ACK, remote))
    expect(sock, frame(UPDATE, ACK, a) + frame(UPDATE, ACK, b))
    split(sock, data(a, b"a") + data(b, b"b") + data(remote, b"z")
          + data(a, b"c", FIN) + data(b, b"d"))
    # Within each class either stream may be scheduled first.
    updates = [frame(UPDATE, 0, b, 2), frame(UPDATE, 0, remote, 1)]
    replies = [data(a, b"after", FIN), data(b, b"", FIN)]
    allowed = {u + v + x + y for u, v in itertools.permutations(updates)
               for x, y in itertools.permutations(replies)}
    assert exact(sock, sum(map(len, updates + replies))) in allowed
    split(sock, data(b, b"last", FIN) + frame(UPDATE, RST, remote))


def window(sock, dialer):
    _, stream = ids(dialer)
    expect(sock, frame(UPDATE, SYN, stream))
    split(sock, frame(UPDATE, ACK, stream))
    for i in range(16):
        expect(sock, data(stream, bytes([65 + i]) * 16384))
    split(sock, frame(KEEPALIVE, SYN, 0, 0x01234567))
    expect(sock, frame(KEEPALIVE, ACK, 0, 0x01234567))
    expect(sock, frame(KEEPALIVE, SYN, 0, 123))
    split(sock, frame(KEEPALIVE, ACK, 0, 123))
    split(sock, frame(UPDATE, 0, stream, 3))
    expect(sock, data(stream, b"nex"))
    split(sock, frame(DATA, 0, stream, WINDOW))
    for i in range(64):
        sock.sendall(bytes([97 + i // 4]) * 4096)
    expect(sock, frame(UPDATE, 0, stream, 3))
    split(sock, data(stream, b"end", FIN))


def go_away(sock, dialer):
    local, live = ids(dialer)
    pending = live + 2
    expect(sock, frame(UPDATE, SYN, live) + frame(UPDATE, SYN, pending))
    split(sock, frame(UPDATE, ACK, live) + frame(AWAY) + data(pending, b"x", ACK))
    split(sock, frame(UPDATE, SYN, local))
    expect(sock, frame(UPDATE, RST, local) + data(live, b"drain", FIN) + frame(AWAY))


def invalid(sock, dialer, name):
    local, remote = ids(dialer)
    if name == "overflow":
        expect(sock, frame(UPDATE, SYN, remote))
        split(sock, frame(UPDATE, ACK, remote, 0xFFFFFFFF - WINDOW))
        bad = frame(UPDATE, 0, remote, 1)
    else:
        bad = {
            "version": frame(UPDATE, SYN, local, version=1),
            "parity": frame(UPDATE, SYN, remote),
            "credit": frame(DATA, SYN, local, WINDOW + 1),
        }[name]
    split(sock, bad)
    expect(sock, frame(AWAY, value=1))


def noise_size(sock, dialer):
    body = bytes(range(256)) * 256
    split(sock, b"\0\0")
    sock.sendall(body)
    expect(sock, b"\xff\xff" + body[:-1])


def run(exe, name, test, dialer):
    with socket.socket() as listener:
        address = "listen"
        if not dialer:
            listener.bind((HOST, 0))
            listener.listen(1)
            listener.settimeout(TIMEOUT)
            address = f"{HOST}:{listener.getsockname()[1]}"
        # The child has its own absolute deadline on accept and all I/O.
        with subprocess.Popen([exe, name, address], stdout=subprocess.PIPE) as proc:
            if dialer:
                port = int(proc.stdout.readline())
                conn = socket.create_connection((HOST, port), TIMEOUT)
            else:
                conn, addr = listener.accept()
                assert addr[0] == HOST
            with conn:
                conn.settimeout(TIMEOUT)
                conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                if test is invalid:
                    expected = invalid(conn, dialer, name)
                else:
                    expected = test(conn, dialer)
                conn.shutdown(socket.SHUT_WR)
                assert conn.recv(1) == b"", "unexpected trailing wire output"
            assert proc.wait(timeout=TIMEOUT) == 0, f"endpoint exit {proc.returncode}"
            assert proc.stdout.read() == (expected or b""), "unexpected endpoint stdout"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hirsel", default="hirsel")
    parser.add_argument("--backend", choices=("cranelift", "llvm"), default="cranelift")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    cases = {
        "multistream": [multistream],
        "yamux": [interleave, window, go_away],
        "ping": [ping],
        "identify": [identify],
        "negative": [wrong_peer, noise_size, "version", "parity", "overflow", "credit"],
    }
    passed = collections.Counter()
    failed = collections.Counter()
    with tempfile.TemporaryDirectory(prefix="interop-") as tmp:
        exe = build(args.hirsel, Path(tmp), args.backend)
        for group, tests in cases.items():
            for case in tests:
                name, test = (case, invalid) if isinstance(case, str) else (case.__name__, case)
                for dialer in ([False] if case is wrong_peer else [True, False]):
                    role = "dialer" if dialer else "listener"
                    try:
                        run(exe, name, test, dialer)
                    except Exception:
                        failed[group] += 1
                        print(f"FAIL {name} Python {role}", flush=True)
                        traceback.print_exc()
                    else:
                        passed[group] += 1
                        print(f"PASS {name} Python {role}", flush=True)
    for group in cases:
        print(f"{group}: {passed[group]} passed, {failed[group]} failed")
    print(f"{args.backend}: {sum(passed.values())} passed, {sum(failed.values())} failed")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
