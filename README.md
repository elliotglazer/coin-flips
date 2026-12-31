# Borel prognostics and Bernoulli probability

[Read the paper](borel-prognostics.pdf) · [TeX](borel-prognostics.tex) · [Lean theorems](BorelPrognostics/Prognostics/Borel/Characterization.lean) · [Verification](RELEASE.md) · [Research notes](RESEARCH.md)

For a sequence of binary trials, which qualitative comparisons between events determine a unique probability law?

**Theorem 1.2.** On the codable Borel events of $2^{\mathbb N}$, a preorder satisfying the six axioms in Definition 1.1 is exactly comparison by a unique Bernoulli product law. The axioms imply total comparability.

**Theorem 1.3.** Drop weak independence and nontriviality. Each remaining order takes the form

$$
 E\preceq F\quad\Longleftrightarrow\quad
 \forall p\in P\ \ \beta_p(E)\le\beta_p(F)
$$

for a unique $P\subseteq[0,1]$. To recover $P$, test which singleton limiting-frequency events are nonnull. The empty parameter set gives the relation accepting every comparison.

## Reading the proof

- [Scope and hypotheses](PROJECT.md) and [argument by claim](verification/ARGUMENT.md)
- [External theorems and applications](verification/SOURCES.md) and [a direct compression proof for §5](verification/ORBIT.md)
- [Objections and resolutions](FINDINGS.md) and [reproduction commands](verification/COMPUTATIONS.md)

## Lean companion

The [original ZIP](BorelPrognostics.zip) and its [unpacked project](BorelPrognostics/README.md) contain the classical Borel classification in Lean 4.30.0. Start with the [definitions](BorelPrognostics/Prognostics/Borel/Basic.lean), [example](BorelPrognostics/Example.lean) and [statement audit](verification/lean/README.md).

The formal development uses classical choice. The paper's ZF argument works with specified codes. Corollary 8.8 uses countable choice for sets of reals to obtain ordinary countable additivity. These distinctions matter when comparing the paper and the formalization.

**Private working edition.** The paper, source and Lean archive are preserved unchanged. The proof ledger and historical handoff are available. The fresh Lean build is in progress. No release tag has been assigned.
