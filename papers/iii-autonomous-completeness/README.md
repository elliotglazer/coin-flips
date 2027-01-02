# Strong axioms for coin flipping

Part III · 2 January 2027 · 69 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**CFA.** [Section 1](main.pdf#page=2) defines the coin-flipping axiom and proves the upper bound $\Sigma^4_1$. The axiom asserts that there is a Fubini law on the real sites satisfying autonomous completeness. Statements involving a particular given law retain their own hypotheses. A witness for CFA need not be that law.

## What follows from autonomous completeness?

Start with a fair Fubini probability on **all** events of the board indexed by the streams. A family of reports is autonomous if specified pairwise disjoint blocks determine its individual answers.

- [Strong axioms](main.pdf#page=2) compare autonomous completeness (AuC), robustness of randomness, pasting and finite-change mass transport. The transport criterion separates a pasting principle from a balance identity for binary guesses.
- [Substitution](main.pdf#page=16) characterizes AuC by equality of full joint laws with fixed individual laws. It covers arbitrary tests, finite alphabets of unbounded finite size, reconstruction, adaptive experiments and the specified reversal rules.
- [Applications](main.pdf#page=44) treat parameter choice after the draw, fresh observations, prediction and commutation.
- [Comparing unequal laws](main.pdf#page=61) distinguishes equality, absolute continuity and separation. [The internal theory](main.pdf#page=65) shows how one real-indexed quantifier suffices when the streams form a set.

All results here are deductions from stated properties of laws or from the corresponding internal schemes. Construction of the symmetric models is reserved for Part IV.

[Part II](../ii-full-domain/README.md) · [Earlier version 1.1.0](history/V1-SOURCES.tsv)

**Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-iii-v2.1.0/papers/iii-autonomous-completeness) at tag `prognostics-iii-v2.1.0`.
