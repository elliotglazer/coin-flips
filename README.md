# Coin flips

When do comparisons between events determine a probability law? What follows if one can flip a fair coin at every real site, compare arbitrary events and exchange two independent experiments?

| Paper | Read | Verification | Research |
|---|---|---|---|
| I. Borel prognostics and Bernoulli probability | [PDF](borel-prognostics.pdf) · [TeX](borel-prognostics.tex) | [v1.0.0](RELEASE.md) · [Lean](BorelPrognostics/README.md) | [Notes](RESEARCH.md) |
| II. Prognostics, Fubini measures and coin-flipping theory | [PDF](papers/ii-full-domain/main.pdf) · [TeX](papers/ii-full-domain/main.tex) | [v2.0.0](papers/ii-full-domain/RELEASE.md) · [Proof inventory](papers/ii-full-domain/INVENTORY.md) | [Notes](papers/ii-full-domain/RESEARCH.md) |
| III. Strong axioms for coin flipping | [PDF](papers/iii-autonomous-completeness/main.pdf) · [TeX](papers/iii-autonomous-completeness/main.tex) | [v2.1.0](papers/iii-autonomous-completeness/RELEASE.md) · [Proof inventory](papers/iii-autonomous-completeness/INVENTORY.md) | [Notes](papers/iii-autonomous-completeness/RESEARCH.md) |
| IV. Strong coin flipping and its consistency | [PDF](papers/iv-strong-coin-flipping/main.pdf) · [TeX](papers/iv-strong-coin-flipping/main.tex) | [v2.1.0](papers/iv-strong-coin-flipping/RELEASE.md) · [Proof inventory](papers/iv-strong-coin-flipping/INVENTORY.md) | [Notes](papers/iv-strong-coin-flipping/RESEARCH.md) |

## The series

**II.** Start with the [full-domain correspondence](papers/ii-full-domain/main.pdf#page=2). A qualitative comparison now covers every subset of the space of boards. The examples from Lebesgue measurability and the small random extension illustrate existence. Null ideals, prediction games and cardinal bounds explain the obstructions. The final part develops coin flipping as a logical operation and proves a quasi-categoricity theorem under explicit simulation hypotheses.

**III.** [Autonomous completeness](papers/iii-autonomous-completeness/main.pdf#page=2) controls the joint behavior of experiments on disjoint blocks. CFA asserts the existence of a Fubini measure on real sites with this property. The paper gives a finite-type formula for CFA, proves a substitution theorem for arbitrary tests and compares it with robustness, pasting and finite-change mass transport.

**IV.** [Strong coin flipping](papers/iv-strong-coin-flipping/main.pdf#page=105) uses countable presentations over Zermelo set theory with Choice. It implies CFA over ZF. The theory ZF + SCFA is equiconsistent with ZFC. The [ideal hierarchy](papers/iv-strong-coin-flipping/main.pdf#page=118) distinguishes null events by how many coins one may prescribe. The [uniqueness theorem](papers/iv-strong-coin-flipping/main.pdf#page=134) passes to a larger symmetric model. Whether uniqueness already holds for the original classifier is open.

The [shared research guide](research/series/README.md) links the mathematical notebooks, abandoned approaches, revision histories, source maps and remaining questions. Each paper has its own ledger of findings and reproducible build instructions. Papers II–IV carry **Protocol_A tracked author verification**. The Lean companion below concerns Paper I only.

Earlier public editions of Paper II remain available at [1.2.1](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.2.1/papers/ii-full-domain), [1.3.0](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.3.0/papers/ii-full-domain) and [1.4.0](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.4.0/papers/ii-full-domain).

## Paper I. Borel prognostics and Bernoulli probability

[Read the paper](borel-prognostics.pdf) · [TeX](borel-prognostics.tex) · [Statement index](verification/INDEX.md) · [Lean theorems](BorelPrognostics/Prognostics/Borel/Characterization.lean) · [Verification](RELEASE.md) · [Research notes](RESEARCH.md)

For a sequence of binary trials, which qualitative comparisons between events determine a unique probability law?

**Theorem 1.2.** On the codable Borel events of $2^{\mathbb N}$, a preorder satisfying the six axioms in Definition 1.1 is exactly comparison by a unique Bernoulli product law. The axioms imply total comparability.

**Theorem 1.3.** Drop weak independence and nontriviality. Each remaining order takes the form

$$
 E\preceq F\quad\Longleftrightarrow\quad
 \forall p\in P\ \ \beta_p(E)\le\beta_p(F)
$$

for a unique $P\subseteq[0,1]$. To recover $P$, test which singleton limiting-frequency events are nonnull. The empty parameter set gives the relation accepting every comparison.

### Reading the proof

- [Scope and hypotheses](PROJECT.md) and [argument by claim](verification/ARGUMENT.md)
- [External theorems and applications](verification/SOURCES.md) and [a direct compression proof for §5](verification/ORBIT.md)
- [Objections and resolutions](FINDINGS.md) and [reproduction commands](verification/COMPUTATIONS.md)

### Lean companion

The [original ZIP](BorelPrognostics.zip) and its [unpacked project](BorelPrognostics/README.md) contain the classical Borel classification in Lean 4.30.0. Start with the [definitions](BorelPrognostics/Prognostics/Borel/Basic.lean), [example](BorelPrognostics/Example.lean) and [statement audit](verification/lean/README.md).

The formal development uses classical choice. The paper's ZF argument works with specified codes. Corollary 8.8 uses countable choice for sets of reals to obtain ordinary countable additivity. These distinctions matter when comparing the paper and the formalization.

### Paper I release v1.0.0

[Protocol_A tracked author verification](RELEASE.md) · [Findings](FINDINGS.md) · [Computational evidence](verification/lean/checks.txt) · [File hashes](SHA256SUMS)

The release preserves the supplied PDF, the corresponding TeX, and every original Lean file without edits. The [research handoff](RESEARCH.md) includes earlier mathematical arguments, objections, drafts and formal experiments. The review records the reading qualifications in [P06](FINDINGS.md#p06). No independent referee review is claimed.
