# Yamux receive credit

`Conservation.lean` proves that the Yamux engine never loses, duplicates or over-issues receive credit. It imports `Credit.lean`, which the compiler extracts from [`src/credit.hirsel`](../../src/credit.hirsel). The engine changes its receive window only through those functions, so the theorems are about the shipped arithmetic with its `u64` widths and overflow faults.

For every stream of every reachable connection:

* **Conservation** (`conserved`): credit the peer holds + body still arriving + unread bytes + consumed bytes not yet returned + bytes dropped by a reset = 262144 + the bytes on loan to the stream. Every term is a natural number.
* **No faults** (`arithmetic_never_faults`): no addition overflows, unread bytes fit the window and the loan, and an update fits its 32-bit field.
* **Shared budget** (`shared_budget`): if `slots` windows and send slots and the pool of loans fit the budget, all streams together stay inside it, whatever opens, closes, grows or stops reading. For 16 MiB and a 3 MiB pool that is at most 48 streams.
* **Storage of a loan** (`blocks_fit`): the 48 KiB a loan costs beside its bytes cover the partly filled first and last block and the table of blocks past the first 256 KiB.
* **A slot can open** (`slot_opens`): however much is lent, a free slot opens for either side with a whole 256 KiB window.
* **Sent credit stays** (`sent_credit_stays`): only the peer's own data lowers the credit it holds. Ending a loan does not.
* **Return** (`read_credit_returns`, `blocked_peer_is_owed`, `updates_end`): unless an update is due, less than one 16 KiB frame of read credit is held back. A peer without credit is owed an update once 16 KiB of the window is free. Without new reads, at most one update per stream follows, in any order.
* **Two engines** (`round_trip`, `never_refused`): over an ordered carrier, neither end refuses the other's data or updates over credit.

The model lets opens, headers, body pieces, reads, updates, half-closes, resets, loans of any size and slot removal happen in any order. The peer may open its stream IDs in any order, but each only once.

## Broken arithmetic

The last section proves that seven broken versions fail the laws the proof uses: a window that is not checked, a read that forgets the bytes, an update that leaves them pending, a reset that refunds unread bytes, a loan that costs the pool nothing, an ended loan that takes sent credit, and an update that ignores queued bytes. Making such a change in `src/credit.hirsel` and extracting again stops the proof from checking.

## What is assumed

* The transitions around the arithmetic are written by hand from `src/yamux.hirsel` and `src/receive.hirsel`: the remaining body length, the receiving stream, stream lookup and slot admission. When and how much `src/growth.hirsel` lends is left open: the theorems hold for every choice. The extractor does not accept those functions. The tests cover them.
* A SYN is accepted only if its ID was never used on the connection. `claim` in `src/yamux.hirsel` decides that from the skipped ranges and is not extracted. The random credit test compares it with the peer's own list of IDs.
* `new` admits `slots` only when `reservation(slots)` fits the budget, and `reservation` includes a window and a send slot for each. The pool is what is left over. The proof takes that as its hypothesis.
* Credit returns only if the caller keeps reading and draining `poll_output`. After a peer's FIN, a reset or an abandoned open, no update is due.
* The Lean kernel, the extractor and its [prelude](https://github.com/hirsel-lang/hirsel/tree/main/tools/lean) are trusted. The file rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.

## Run it

No workflow runs this proof. Run it after changing `src/credit.hirsel` or a caller of it. From the package root, set `HL` to a matching Hirsel source checkout, `HIRSEL` to its compiler and `WORK` to an empty directory, all absolute. Lean's version is in `$HL/tools/lean/lean-toolchain`.

```sh
cp "$HL"/tools/lean/{Hirsel.lean,Store.lean,lean-toolchain} proofs/credit/Conservation.lean "$WORK"
PYTHONPATH="$HL/core/tools:$HL" python3 -B - "$HL" "$HIRSEL" "$PWD/src/credit.hirsel" > "$WORK/inputs.json" <<'PY'
import json, sys
from pathlib import Path
from contract_exec import library_packages

core = library_packages(Path(sys.argv[1]), Path(sys.argv[2]))[0]
credit = {"file": sys.argv[3], "modules": ["yamux"], "package_path": "src/credit.hirsel", "signatures": False}
package = {"package": {"name": "hirsel.ai/p2p", "version": "1"}, "sources": [credit], "dependencies": [core["package"]]}
print(json.dumps({"core": core["package"], "packages": [core, package]}))
PY
cd "$WORK"
"$HIRSEL" lean extract hirsel.ai/p2p@1/yamux --inputs inputs.json -o Credit.lean -- \
    whole lend withhold reclaim admit arrive read discard grant spend widen
for file in Hirsel Store Credit Conservation; do
    LEAN_PATH="$WORK" lean -DwarningAsError=true -o "$file.olean" "$file.lean" || break
done
```
