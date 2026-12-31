# Savage's totality axiom and the ZF σ-additivity boundary

2026-12-31 · companion note for the [revised manuscript](../../borel-prognostics.tex) (blob a22b6d1595ea44dd245bf6bd0e2566ac544ef0b5). No changes to the manuscript.

## Exact Savage citation

Savage, *The Foundations of Statistics*, second revised ed. (1972), §2.6, printed [p. 18](https://gwern.net/doc/statistics/decision/1972-savage-foundationsofstatistics.pdf#page=36): P1 requires a simple ordering on acts. His definition expressly consists of comparability (either x ≤ y or y ≤ x, possibly both) and transitivity.

§3.2, printed [p. 31](https://gwern.net/doc/statistics/decision/1972-savage-foundationsofstatistics.pdf#page=49): fix preferred and less-preferred consequences, whose existence is P5. For each event A form the act f_A paying the better consequence on A and the worse one off A. P4 ensures the comparison f_A ≤ f_B is independent of the chosen pair of consequences. Thus P1 transfers total comparability of acts directly to the event order. The definition of qualitative probability on printed [p. 32](https://gwern.net/doc/statistics/decision/1972-savage-foundationsofstatistics.pdf#page=50) begins with simple ordering, then cancellation and the two positivity/nontriviality requirements. Theorem 1 there states that P1–5 imply qualitative probability. Distinguish a derived event order inherited from assumed total preferences on acts from the present theorem's derived totality with no underlying complete preference or event relation.

## Genuine need for extra choice for ordinary σ-additivity

The choice-free lemma on coded probability calculus and Corollary 8.8 of the pinned revision have different scopes. The latter assumes countable choice for sets of reals to select Borel codes for an arbitrary countable sequence of individually codable events. It is not enough that the union itself be codable.

**Proposition (relative consistency).** In a model of ZF in which the reals are a countable union of countable sets, for any 0 < p < 1 there exists a disjoint sequence of codable Borel events C_n in Cantor space with union all of Cantor space but every beta_p(C_n)=0. In particular, the prognostic induced by beta_p has no ordinary σ-additive probability representation even if σ-additivity only refers to sequences whose union belongs to the domain.

**Proof.** If needed, disjointify the countable cover of [0,1] by subtracting earlier members. The ternary embedding h(x)=sum_{k≥0} 2x_k/3^{k+1} is an injection of Cantor space into [0,1] in ZF. Take C_n to be the inverse images of the pieces under h. Each C_n is separately countable because h is injective. A single enumeration of C_n supplies a Borel code as a countable union of singleton codes (finite or empty cases are immediate). A singleton has beta_p mass 0, bounded above by max(p,1−p)^m for each length-m cylinder. Additivity for the explicitly coded sequence of distinct singletons yields beta_p(C_n)=0. No simultaneous choice of enumerations is made: this argument proves the universal assertion for each n by one arbitrary witness. Their union is the full sample space, with trivial clopen code and mass 1. In the induced preorder each C_n is equivalent to the empty set. Any normalized σ-additive numerical representation of that order would assign zero to each C_n and one to their union, contradiction. The six qualitative axioms for beta_p are unaffected because the representation calculus works with supplied codes.

The premise holds in the standard Feferman–Levy model; see Kanovei and Katz, *A Positive Function with Vanishing Lebesgue Integral in Zermelo–Fraenkel Set Theory*, [arXiv:1705.00493, §2 and footnote 1](https://arxiv.org/pdf/1705.00493#page=3), and their reference to Feferman and Levy (1963). Their example concerns Lebesgue measure; the Cantor/Bernoulli specialization above is an elementary deduction, not a claim of priority. Endpoint laws are Dirac measures and satisfy ordinary disjoint-union additivity whenever the union is in the domain even in ZF; this does not turn the domain into a σ-algebra. No optimality claim about the choice principle in Corollary 8.8.

**Optional brief manuscript remark (only if desired in next revision):** In the Feferman–Levy model Cantor space is a countable disjoint union of individually countable, hence codable Borel, sets. For every interior bias these pieces have Bernoulli mass zero, whereas their union is clopen and has mass one. Thus a code for the union is not a substitute for a sequence of codes for the pieces.


