# Strong coin flipping and its consistency

Part IV · 2 January 2027 · 216 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**SCFA.** [Definition 25.1](main.pdf#page=105) takes ZC, Zermelo set theory with Choice and full Separation, as the default presenting theory. [Theorem 25.7 and Corollaries 25.8–25.9](main.pdf#page=113) give the applications, the implication to CFA and the equiconsistency of ZF + SCFA with ZFC. The stronger assertions that use full transitive ZFC grounds keep that extra hypothesis.

## Scope and hypotheses

Use $T=2^\omega$ and $K=2^T$. The parameterized form $\mathrm{SCFA}(F)$ uses the same elementary presentations with presenting theory $F$. Distinguish the fixed finite fragment of ZC extracted in Corollary 25.8, the default ZC theory and the stronger ground theories. The equiconsistency in the abstract uses the default. A ground model for the symmetric construction satisfies Choice. Subsequent reflection and capture arguments retain the additional hypotheses stated there.

The overwrite ideals in §§26–27 refer **only** to the prescribed probability under SCFA. Write $\mathcal I_{\rm null}=\mathcal I_\omega$ in this setting. At $\omega_1$ the allowed assignments have countable domains, at $\mathbb R$ they have well-orderable domains. For a marginal pull back to the full board. At larger ground continuum sizes the intervening levels can be distinct. Oriented sets have a choice function on their two-element subsets. In the general axiom use the stated surjective presentation of the index sets, even when the actual classifier permits more.

The second symmetric model of §29 uses the same ambient forcing and group and enlarges the support filter. In that model every fair Fubini probability on the real sites agrees with the new frequency law. No supplementary completeness hypothesis is imposed on the rival beyond the definition in that section. In the original model the well-orderable marginals are unique and there is no conclusion that every probability on the original event domain extends. The enlarged model fails the axiom. The example and the weaker separation constructions use their individual measures throughout.

The closed-model and canonical-model assertions have the exact large-cardinal, presentation and capture assumptions in §§30–32. The two appendices test different principles.

## Research artifacts

**Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-iv-v2.1.0/papers/iv-strong-coin-flipping) at tag `prognostics-iv-v2.1.0`. The operative inputs are all top-level TeX files in this directory, headed by [main.tex](main.tex). They produce [main.pdf](main.pdf). The proof is mathematical. The software checks source identity and typesetting. It supplies no axioms. Research drafts and additional studies are outside the proof unless incorporated explicitly.

[Earlier version 1.1.0](history/V1-SOURCES.tsv) · [Earlier project records](history/V1-SOURCES.tsv)
