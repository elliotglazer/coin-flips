# Strong axioms for coin flipping

Part III · 2 January 2027 · 69 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**CFA.** [Section 1](main.pdf#page=2) defines the coin-flipping axiom and proves the upper bound $\Sigma^4_1$. The axiom asserts that there is a Fubini law on the real sites satisfying autonomous completeness. Statements involving a particular given law retain their own hypotheses. A witness for CFA need not be that law.

## Scope and hypotheses

In ZF, fix $T=2^\omega$, $X=2^T$ and a probability on all of $\mathcal P(X)$ with the symmetries and two section identities in §1. Every use of a joint experiment is for this same law or for a law of a specified image. Existence of this background measure is a hypothesis. The mathematical problem is to characterize the additional hypotheses needed for unrestricted substitution and to identify their consequences.

Each autonomous family includes the blocks witnessing autonomy. The supports are disjoint within a family. AuC treats null events, even with a non-well-orderable set of indices. The finite-alphabet comparisons use the given enumerations and the sum of nonnegative numbers means the supremum of the finite subsums. Distinguish equality of laws, equality of null tests and uniform absolute continuity. Ordinary absolute continuity and separation by a single test at infinite Hellinger distance require the stated countable-subset hypothesis where invoked.

Finite-change transport uses cardinalities of sections as extended nonnegative numbers. The binary balance identity compares two integrals, with the value $+\infty$ permitted on both sides. The matching result retains the projections of the original relation. The finite-time reversal results have explicit invariance and information hypotheses.

The last section concerns schemes over the Power Set-free base of Part II. Internal experiments refer to one formula at a time in the expanded language. The existence of a set of all streams is an additional hypothesis for the one-quantifier presentation. The ambient model construction retains the stated Collection hypothesis. The paper provides no independent consistency proof.

## Research artifacts

**Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-iii-v2.1.0/papers/iii-autonomous-completeness) at tag `prognostics-iii-v2.1.0`. The operative inputs are all top-level TeX files in this directory, headed by [main.tex](main.tex). They produce [main.pdf](main.pdf). The proof is mathematical. The software checks source identity and typesetting. It supplies no axioms. Research drafts and additional studies are outside the proof unless incorporated explicitly.

[Earlier version 1.1.0](history/V1-SOURCES.tsv) · [Earlier project records](history/V1-SOURCES.tsv)
