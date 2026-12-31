# Borel prognostics and Bernoulli probability

## Release target

The source pair is the original [21-page PDF](borel-prognostics.pdf) and its [standalone TeX](borel-prognostics.tex). This is the private edition of 31 December 2026. The author field is blank in the supplied manuscript. This archive makes no claim about priority or human authorship. Distribution is confined to the private repository `elliotglazer/coin-flips`.

## Statements under review

Write $\Omega=2^{\mathbb N}$, with coordinates numbered from zero. In ZF let $\mathcal B$ consist of the events in $\Omega$ that have real Borel codes. Different codes for the same set describe the same event. For a real $p\in[0,1]$ use the cylinder law $\beta_p$ of independent Bernoulli trials, including both endpoint atoms. For **every** set $P\subseteq[0,1]$ put

$$
 E\preceq_P F \quad\Longleftrightarrow\quad
 \forall p\in P\quad\beta_p(E)\leq\beta_p(F).
$$

1. **Theorem 1.3.** This map is a bijection onto the reflexive transitive relations on $\mathcal B$ satisfying positivity, cancellation of a common disjoint summand, eventwise equivalence under all coordinate permutations, and comparison by all even sections with the odd sequence fixed. Recover $P$ as the biases whose empirical-limit singleton events are nonnull. The empty set gives all comparisons.
2. **Theorem 1.2.** Adding nontriviality and the two-half implication about null intersections selects exactly one bias. Neither total comparability nor a numerical product rule is a premise.
3. Check also the minimum order, invariant quotient, rational tests, and scope counterexamples. Corollary 8.8 uses countable choice for sets of reals to obtain ordinary countable additivity. The two ultrafilter examples assume a free ultrafilter on the natural numbers. The last finite-cylinder example uses an ordered field with a positive infinitesimal.

The main assertion in ZF only uses countable operations for which a sequence of codes is given or constructed. It concerns the full algebra of codable Borel events. It does not settle arbitrary power-set orders, arbitrary algebras, or the separate consistency problem for Fubini measures. Background literature comparisons are distinguished from proof inputs.

## Intake

| Object | SHA-256 |
|---|---|
| Supplied PDF | `9a0929589dcb783123908ad68869c29b1c1e3c22084160c80bde81e10a6c57e0` |
| TeX at [source revision d5a2ebb](https://github.com/elliotglazer/prognostics/blob/d5a2ebb8d0e3a900696fd031e12a8813b10a8097/papers/borel-prognostics-20261231/borel-prognostics.tex) | `c1b7b20c2b3e4a3a1d80c8250b211d1d4f60ad6c29085825853c0e4ad9433506` |

Use [Protocol A, framework edition 2 with the 16 December handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). The prose argument is the proof object. The associated [original Lean package](BorelPrognostics.zip) and [unpacked project](BorelPrognostics/README.md) come from [the dated study](https://github.com/elliotglazer/prognostics/blob/07d67339c0e4601ef35cef5a06451d22f65e6686/research/study-2026-12-29/outputs/BorelPrognostics.zip). Its SHA-256 is `6f17a2e14812b73ed70be08f1ebe326885d6b0c18630e65849363de7627a6683`. Its statement audit concerns ordinary Mathlib Borel sets on countably many bits in Lean 4.30.0, with Mathlib pinned to `c5ea00351c28e24afc9f0f84379aa41082b1188f`. It is separate from the ZF claim for codable events, which must stand on its mathematical argument. No substantive assertion of the paper may rest on a software test or a prior review.
