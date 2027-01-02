# Reproducing Part IV

Part IV · 2 January 2027 · 216 pages · Public version 2.1.0

Use the [verification commands](RELEASE.md) for the active files, including the independent [source-map replay](history/revisions.py). The [input manifest](PROOF-SOURCES.sha256) lists the 29 top-level TeX inputs and main PDF.

Two earlier documentary checks remain executable. Run `python -B history/replay.py` and `python -B research/classifier/history/replay.py` in this directory. The first resolves the ten earlier assemblies by content, including inputs now in [the preceding edition](history/preceding/). Its negative test deliberately alters the requested source hash. The second verifies each edit of the historical classifier components and rejects an altered context. Both checks passed. The [historical dependencies](HISTORY-SOURCES.sha256) and [earlier classifier sources](research/classifier/HISTORY-SOURCES.sha256) use paths relative to the repository root. Both are checked by [the series verifier](../../research/series/verify.py). The earlier snapshots document the development of the proof.

No mathematical result depends on a computer search or on these tests. The local transfer, the power-set bounds and the external choice of a finite list of ground axioms are explained in §25 and [the verification inventory](INVENTORY.md).
