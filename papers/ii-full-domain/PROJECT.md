# Full-domain prognostics and Fubini measures

Part II in the series beginning with [Borel prognostics and Bernoulli probability](https://github.com/elliotglazer/coin-flips/tree/v1.0.0). The public edition is `prognostics-ii-v1.4.0` in `papers/ii-full-domain/` of the public repository [coin-flips](https://github.com/elliotglazer/coin-flips). This project covers the [TeX manuscript](main.tex), its [PDF](main.pdf), [inventory](INVENTORY.md), [findings](FINDINGS.md), [research handoff](RESEARCH.md), [working arguments](WORK.md) and [release record](RELEASE.md). The [review](review/INVENTORY.md) and [application records](research/laws/INVENTORY.md) have their own version keys.

## Target and limits

Work in ZF. The quantified object is a nonempty set $S$ supplied with a bijection with $\mathbb N\times S$. The board is $2^S$. All subsets of the board are events. Total probabilities are countably additive unless a separate finitely additive auxiliary functional is specified. Fix a decomposition into two copies of $S$. Definition 1.1 uses six axioms, including supported weak independence and comparison of every section in the original preorder. Definition 1.2 requires both permutation invariance and the two exact section identities. A fair Fubini law in this paper additionally has invariance under every binary translation.

The main questions are to represent comparisons on balanced copies, determine the consequences of invariance under all coordinate injections, recover biased laws from fair ones, and locate the precise role of comparability. Theorems 1.3–1.5 specify the quantifiers. The formulas give explicit constructions at each real bias in $[0,1]$. Distinct full laws on one board are singular. For countably many positions, each interior bias admits the same parametrization by fair Fubini laws, and exactly the two constant outcomes supply the two endpoints. On all the boards considered, trichotomy, spreadability and exact numerical representation are equivalent. See Appendix A for the implication from trichotomy.

There is no assumption that a Fubini law exists on a particular set. The general results assume ZF alone. Each additional premise of the examples below is local. The comparison with Part III uses autonomous completeness there. The general converse from trial-null reflection to spreadability is reduced to the obstructions of Theorem 1.5. For arbitrary $S$ the proof does not remove the interior obstruction without a fair threshold representation passing the column test, or the endpoint obstruction without concentration on the constant board. The other direction and the failure-of-reflection obstruction are unconditional.

Further targets are countably many integer observations under the address and order restrictions of §7, the sharp two-exponent and prediction bounds of §8, and the tests and consequences in §§9–12. In particular a well-ordered union of null events remains null under a self-commuting total probability, and the cardinal obstruction in Theorem 12.1 includes well-orderable subsets of the reals in ZF.

Corollary 12.3 gives the strict $\beth_2$ bound with its quotient hypothesis. Sections 13 and 14 cover weak choice and the extension of volume, bisection for any one fixed total extension of length, stationary splitting on a regular uncountable cardinal and definability of the standard cut of an arbitrary model of PA from a random predicate. Theorems 13.4 and 14.4 give the two category conclusions at their respective board sizes.

[Lemma 4.1](reflection.tex) allows finite additivity at the outset. The domain is the full power set of a set, and self-commutation is equality of both iterated integrals on every binary relation. The target is continuity on every nonempty inclusion chain, countable additivity, and closure of the null ideal under chains and well-ordered unions. The determination assertion concerns the ideal of a board law on the same space of boards.

[Proposition 5.6](lebesgue.tex) assumes universal interval-cover Lebesgue measurability. Its conclusion is existence and uniqueness on the countably infinite positions at every bias. It requires no countable choice for sets of reals. The model example uses the additional property that the first uncountable ordinal has countable cofinality. The separate model construction and its review scope are identified in LM4.

[Theorem 15.3](patterns.tex) assumes that for each quotient $Q$ of $T=2^\omega$ a Fubini measure exists on $Q\times\omega$, and that a single family supplies an injection into $T$ for each ordinal below $\aleph(T)$. The quotient hypothesis is equivalent to the convention of Corollary 12.3 for $T$. No choice of measures as a family is needed. Lemma 15.1 gives $\aleph(T)=\Theta$, the least positive ordinal not surjected by $T$. Write $\Theta=\lambda^+$. For row length $\operatorname{cf}(\lambda)$ and any fixed well-orderable family of stationary targets, one conull event works for all the targets, all finite tuples of distinct rows and all bit patterns. No minimality is claimed. This theorem uses no autonomous completeness.

## Outer measure of a random range

[Theorem 12.4](applications.tex#L609) takes an infinite well-ordered cardinal $\kappa$ and a Fubini measure on it. Assume there is no surjection from $\mathbb R$ onto $\mathcal P(\kappa)$. Reindex a single sample into $\kappa$ binary streams and evaluate them in $[0,1]$. Their range has Lebesgue outer measure one almost surely. For each fixed real-indexed family of sets of positive one-coordinate probability a single conull event ensures hits on the whole family. These tests can be arbitrary subsets. The conclusion uses no regularity of $\kappa$ or axiom of choice.

## Simultaneous integration on the square

In [Lemma 12.5 through Corollary 12.7](applications.tex#L681) let $\kappa$ be an infinite well-ordered cardinal embedding in the reals for which the reals do not surject onto $\mathcal P(\kappa)$. Fix a Fubini measure $M$ on the real positions and put $I=[0,1]$. Reindex by $I^2$. For a fixed point-null pushforward $\mu$ of $M$ on $I$ and a fixed real-indexed family of tests $I\times 2^I\to[0,1]$, almost surely the graph taking a height to its horizontal section gives every test its product integral.

For the binary pushforward of the countable marginal of $M$, all vertical and horizontal sections simultaneously have measure $1/2$. Prescribing bits on any $n$ distinct parallel lines of either kind gives measure $2^{-n}\lambda(Y)$ for their common parameter in any Lebesgue measurable $Y$ of length $\lambda(Y)$. Neither the uniqueness of the law nor an axiom of choice is assumed.

## Inputs and reproducibility

Paper I is an earlier project proof, pinned and checked as specified in [the inventory](INVENTORY.md). The collision argument is credited to an earlier preprint and proved here. Earlier project manuscripts and working notes are mathematical antecedents. All additional substantive arguments are supplied in the paper or the linked verification records. No numerical computation, solver output, sampled experiment or unproved preprint statement supplies a premise.

Run the following command from this directory until references stabilize. For exact reproduction use the script in [the release record](RELEASE.md).

```text
pdflatex -disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The first switch is MiKTeX-specific. On a TeX Live installation with the packages already installed, omit that switch. A different engine build, font installation or timestamp can change the PDF bytes. The versioned source and digest records identify the work checked.

## Public edition

The additional comparison in version 1.2.1 assumes autonomous completeness for the law on the real-indexed board. The new proof uses only the definitions and the section identities in this paper. It has no bearing on the hypotheses of the stationary pattern theorem. The public distribution includes the full paper, the verification records, and the research materials identified in the [source history](history/README.md).
