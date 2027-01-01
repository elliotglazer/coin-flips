# Full-domain prognostics and Fubini measures

Part II · Version 1.4.0 · 1 January 2027

**[Read the paper](main.pdf)** · [Version history](history/README.md) · [TeX](main.tex) · [Part I](https://github.com/elliotglazer/coin-flips/tree/v1.0.0)

How much of probability is forced by comparisons of arbitrary events? The paper starts from the correspondence between spreadable prognostics and full Fubini identities. Repetitions determine a probability in ZF. The difficult step is comparing an event on the whole board with a copy that leaves positions unused. The paper proves a comparability criterion, gives a bias parametrization on countable boards and studies observations, noise and the size of independent families.

## Guide to the results

* [Theorem 1.5](statements.tex) and [Appendix A](totality.tex) identify total comparability with spreadability and exact numerical representation on every board in the paper.
* [Lemma 4.1](reflection.tex) proves continuity along inclusion chains. A Fubini measure is determined by its null ideal, which is a chain-ideal.
* [Proposition 5.6](lebesgue.tex) gives existence and uniqueness on countably many positions under universal Lebesgue measurability, without any assumption of countable choice.
* [Corollary 12.3](applications.tex#L583) gives $|Y|<\beth_2$ if $Y\cong Y^2$ and every nonempty quotient of $Y$ absorbing countably many copies carries a Fubini measure. If $Y$ does not surject onto the reals, $|Y|<\beth_1$.
* [Theorem 12.4](applications.tex#L609) gives a random $\kappa$-sequence in $[0,1]$ whose range almost surely has Lebesgue outer measure one, given a Fubini measure on the well-ordered cardinal $\kappa$ and no surjection from $\mathbb R$ onto $\mathcal P(\kappa)$. It also gives simultaneous hits for every member of a fixed real-indexed family of positive sets.
* [Theorem 12.6](applications.tex#L711) and [Corollary 12.7](applications.tex#L769) show, under the cardinal hypothesis of Theorem 12.4 with $\kappa$ injecting into the reals, that a random subset of the unit square under a Fubini measure on real positions almost surely has measure $1/2$ in every vertical and horizontal section. The length measure comes from the same law. Every finite pattern on distinct parallel lines has the fair proportion on every Lebesgue measurable set of parameters.
* [Section 13](volume.tex) derives the failure of weak partition, invariant Euclidean volume and consequences for Banach–Tarski, Hahn–Banach and ultrafilters from a countable Fubini law. Every well-orderable set of reals is then meager.
* [Section 14](subsets.tex) gives simultaneous bisection for length, stationary splitting at regular uncountable cardinals, and parameter-free definability of the standard cut by initial segment coding for almost every predicate on a model of PA. Almost every set of reals fails the Baire property.
* [Theorem 15.3](patterns.tex) proves simultaneous stationarity of every finite pattern on distinct real-indexed rows of length $\operatorname{cf}(\lambda)$ under the quotient hypothesis of Corollary 12.3 for the reals and the uniform injection hypothesis (25), where $\aleph(\mathbb R)=\Theta=\lambda^+$. In particular the rows are almost surely distinct modulo the nonstationary ideal.

[Project](PROJECT.md) · [Inventory](INVENTORY.md) · [Findings](FINDINGS.md) · [Cumulative research](RESEARCH.md) · [Release](RELEASE.md)
