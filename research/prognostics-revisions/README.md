# Earlier manuscript revisions

This supplement updates the recovery status in the [main guide](../prognostics-handoff.md). The **[16-page substitution manuscript](substitution-16pp.tex)** has since been recovered. Its TeX has exactly the SHA-256 recorded in the [December 27 mathematical note](../orderable-images/development/gas-notes-1.md). The earlier PDF bitstream remains unavailable here. For the later stream-valued theorem, see the [manuscript source](../orderable-images/generalized-autonomous-substitution.tex).

## How to inspect a revision

The mathematical contents of 57 earlier source states from 16 manuscripts are stored as [TeX edits](tex-edits.json) against the [archived versions](../orderable-images/). The [revision inventory](revisions.json) binds the starting and resulting files at every step to SHA-256 digests. Each list starts with the most recent change. An entry with `back-01` precedes the corresponding archived file by one change, `back-02` by two, and so on.

Run `python research/prognostics-revisions/recover.py` at the repository root with Python 3.10 or newer to check context, line numbers, lengths, recorded hashes and the earlier substitution digest. A deliberately wrong input exercises the context check. To read the earlier TeX, give a new destination, for example `python research/prognostics-revisions/recover.py build/recovered-tex`. No third-party packages are needed.

Selected points in the development include

* **Substitution.** The first six-section argument is ten changes back. At five changes back it includes reversal of stopped experiments. The final manuscript extends substitution to stream-valued results.
* **Replacement.** The earlier drafts of the first-limit argument precede the later tests using a single bit. The hidden-branches paper three changes back treats a single unread branch. The fourth prior state is an incomplete source fragment.
* **Definability.** The early marginal papers record how the coverage criterion was extended. The full-measure argument and the uniform sentence each went through further changes. The [earlier definability report](../orderable-images/development/od-progress-2.md) concerns an intermediate draft.
* **Spreadability.** The counterexample three changes back predates the extension to a hierarchy of omissions. The trichotomy manuscript one change back predates the last section on a single Borel exception.

## Evidence and limits

These are reconstructions from saved mathematical file changes. Only complete edits matching the subsequent text at every specified position were used. The other manuscript digests in this inventory were calculated during recovery. They provide reproducibility from the recorded changes without independently authenticating the earlier versions. Recovery stops at truncated edits or a break in the sequence. For example the full definability and countable spreadability histories do not extend back to their earliest drafts. No gaps have been filled by guessing text.

The edits contain only TeX hunks, without conversations, command logs or account information. Some earlier arguments were revised or abandoned. File recovery carries no mathematical certification and makes no change to any release tag.
