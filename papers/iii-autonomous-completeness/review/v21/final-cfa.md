# Referee check of the coin-flipping axiom

**Verdict.** The direct definition in Paper III gives the advertised prefix in ZF. The definition and the use of the conclusion in Paper IV agree. The claim is an upper bound. The converse reviewed here is recovery of a law from a successful graph in the prefix. Paper IV makes only the implication from its elementary presentation principle to CFA.

## Text checked

| Source | Lines | SHA-256 |
| --- | --- | --- |
| III/main.tex | 103–217 | eafcbbd0cfb4cc8f67f75105957838ff71d9beafcb1fa8f3838f1fdf7639ddd4 |
| IV/intro.tex | 3–40, 52–85 | c19961675e77cd3b6a9388afd3b2f56d7a37aa1d35bf1af81fa56daf9c8b3419 |
| IV/presentations.tex | 12–30, 49–124, 289–311 | 2853e261f3c36ad8494496851db467ded5459af0c3a3d1d27388042f53fb759f |
| IV/prescription.tex | 7–14, 907–967 | cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8 |

## The strict prefix

Write $X=2^T$ with $T=2^\omega$. An event is a subset of $X$, of type 3. A probability assigning values to **all** events has a graph coded at type 4. The law and autonomous completeness are required of the same witness. The precise bound is

$$
\exists G^4\,\forall Z^3\,\exists W^3\ \theta(G,Z,W),
$$

where every quantifier in $\theta$ has type at most 2. In particular $\Sigma^4_1$ follows in the convention of both papers.

**Coding.** In the graph entry $a[E]\cup\{b(r)\}$ the marker board has a site beginning with one. No ordinary board in $a[E]$ does, including the empty board. The marker recovers the unique strict rational cut and taking inverse images under $a$ recovers $E$. The challenge tag and every finite tuple of input boards and lower data are readable by arithmetic and incidence using disjoint columns. A query event $B_i$ indexed by a board or lower data is used through its predicate $B_i(x)$ on boards. The assertion that $W$ codes that event and the proposed cut $r_i$ is the lower-sort condition

$$
\forall y\in X\quad
 y\in W\ \longleftrightarrow\
 \bigl(y=b(r_i)\ \lor\ \exists x\in X\,(y=a(x)\land B_i(x))\bigr).
$$

Thus a section depending on a variable board needs no extra event quantifier. Membership in $G$ is tested on the actual variable $W$.

**From the law to the prefix.** Form the set of its coded entries. For a totality challenge the entry is a response. For two distinct proposed values at the same event one of the codes is absent. A malformed entry is absent as well. A well-formed axiom challenge requires a disputed entry only if its proposed numerical table fails the test. If every queried pair belongs to the graph then all the inner values are correct. They determine precisely the actual outer level sets, whose values must then be correct as well. The test would pass. Hence a failed test has a queried code outside the graph. This gives a witness for that one challenge. No function selecting witnesses over all challenges is asserted.

**From the prefix to the law.** Each event can be used as an input in a totality challenge. Two graph entries for different values at that event would defeat the uniqueness challenge. The malformed-entry test can require the response to equal the challenged entry extensionally and to be outside the graph. Thus $G$ determines a total single-valued law candidate. If any required property fails, fix one violating input. The table of its actual queried values exists by Replacement, first for inner queries and then for outer queries. The challenge containing this table is well formed, fails the test, and has no disputed entry. This contradicts the prefix.

**Scope of the tests.** A sequence of events is a relation on $\omega\times X$. Both orders for an arbitrary $D\subseteq X^2$ use tables on $X\times T$ and a countable list of level probabilities. The dyadic lower sum differs pointwise from the integrand by at most $2^{-n}$ before integration. Hence the numerical limit tests precisely the full integral. These arbitrary relations have event codes. The site permutation is a board and the translation mask a board. Neither an enumeration of a family of null events nor a definability restriction on events is implicit. For autonomous completeness a null event with empty support is empty, since it is constant. Repeating each remaining event at every address of its support gives the equivalence-class test. For the converse the quotient of the address set supplies the indices, with one well-defined common event per class. Overlaps of sections as events cause no problem. Disjointness is required of the supports.

## Comparison with Paper IV

Paper IV calls the same board space $K$. Its elementary axiom ranges universally over an event and an auxiliary event-sized satisfaction relation. Every assignment to a finite tuple of the three lower sorts has a board code. The compositional clauses therefore have only lower quantifiers, and the unique correct satisfaction relation exists by recursion in ZF. The countable parameter list and embedding images fit in boards, and an enumerated presentation has real codes. This accounts for the $\Pi^3_1$ syntax of the elementary axiom. The subsequent transfer concerns the particular prescription $\Phi$ of IV, whose computation record permits evaluation on each given event. Once this prescription yields a law satisfying autonomous completeness, that law witnesses CFA. This is compatible with the type 4 graph bound in III. The check here concerns syntax and the interface with the stated transfer and prescription results, leaving their forcing and ground-theory proofs to their own reviews.

## Editorial observations

In the version checked, Paper III's abstract could repeat “on disjoint blocks” when it says the individual success probabilities determine the joint law. Overlapping reports need not have that property. Paper IV's introduction could spell out $\Sigma^3_1$ and $\Pi^3_1$ at the statement about strict rational cuts, since the surrounding discussion now also mentions $\Sigma^4_1$. Neither observation alters the proofs above.
