# Paper III. The coin-flipping axiom

2 January 2027. The added subsection of Section 1 states a single parameter-free upper bound over ZF. It introduces no new premise for Theorem 1.2. The axiom $\mathsf{CFA}$ asserts that some law as in Definition 1.1 satisfies $\mathrm{AuC}$. Each bit is fair by adding its unit mask. More generally, masks permute the $2^m$ outcomes on $m$ distinct fixed sites transitively, so each has probability $2^{-m}$ by finite additivity.

## Types and coding

Use full types as in the introduction and the section on elementary presentations of Paper IV. Type zero is arithmetic, type one is $T=2^\omega$, type two is $X=2^T$, type three is $\mathcal P(X)$ and type four is $\mathcal P(\mathcal P(X))$. Use the fixed arithmetic coding of rationals. For $p\in[0,1]$ its strict rational cut is a stream, including at zero and one. The tests of being such a cut, numerical equality, finite sums and limits require only types zero and one.

Interpret a board by its positive coordinates. The image of $a$ consists of boards having only zero-prefixed sites, including the empty board. The image of $b$ consists of singleton boards with a one-prefixed site. Thus $c(E,r)=a[E]\cup\{b(r)\}$ recovers its event from all the first kind of boards in it and its cut from the unique second kind. The test of this coding uses only incidence and quantifiers over streams and boards when the two events and the cut are supplied.

One existential variable $G$ of type four suffices. Require that its members be codes of this form and that every event have a unique coded value. In strict incidence syntax the assertion that a queried event $E$ has value coded by $r$ means that some type-three variable $W$ codes $(E,r)$ and belongs to $G$. If $E$ is given by a defining formula one may quantify an event and require agreement at each board. This uses no further type-four variable, even for nested evaluations. Conversely every genuine law gives $G$ by Replacement, and such a graph determines a unique function in ZF. The proof asserts no lower bound on the complexity of existence.

## Tests of the law

Interleaving two streams codes a pair of sites by a site, hence a permutation graph by a board. Prefixing by zero and one combines two boards into one board. A stream can occupy one board component as a singleton, and a natural number by a fixed recursive stream. Consequently any relation on a fixed finite tuple of lower arguments has a type-three code. In particular one event suffices for the graph of a sequence of events as a relation on $\omega\times X$. Test disjointness by incidence and compare the value of its union with the limit of the finite sums. The union event is characterized by existential quantification over an integer. Normalization and each transformed event for a permutation or translation use the same graph test as above.

Fix a relation on two boards. The table of one-variable section values is a subset of $X\times T$, coded by an event. Each entry is checked on the unique event agreeing pointwise with the corresponding section. Existence of the table follows by Separation, since the value is unique for each input. The set where that value exceeds or equals a given dyadic rational is again an event. The approximating sum in the subsection integrates $2^{-n}\lfloor 2^n p\rfloor$ at each section value $p$. Its error is at most $2^{-n}$ uniformly, with exact evaluation at both endpoints. This proves the numerical test in either order with no convergence theorem requiring a choice of approximations. The left side of the Fubini identity uses the event obtained by the fixed splitting of a board into two boards.

## Arbitrary index sets

For a null event with empty support, membership is constant on $X$. Since the whole space has mass one the event is empty. Deleting any number of these indices leaves the union unchanged. For the remaining indices, pairwise disjointness of the nonempty supports gives a unique supporting index at every used site. Form the equivalence relation whose classes are these supports together with singletons on the unused sites. Repeat each event on its whole class, using the empty event on every unused singleton. A board codes the equivalence relation. An event codes the site-by-board membership relation, since $T\times X$ injects canonically into $X$. Nullity is tested for each section, support by agreement of boards on the class, and constancy by comparing the sections pointwise. A board belongs to the union exactly when some site witnesses membership. Conversely, the quotient set of classes is an index set and each class has a unique common section, so Replacement gives the family. The union has not changed. No representative has been chosen and no embedding of the original indices in $T$ is assumed. In particular the test does not use the later result on indices with nonconstant law.

## Cross-check and integration

The separate finite-type check in `cfa-types.md` supplies the sharper incidence prefix. Its challenge test is sound because all queried graph arguments for a single test are indexed by at most boards. If a proposed table leads to a failure, a legitimate graph must omit at least one proposed query code. For a false axiom the actual table gives no such defense. Malformed graph entries are excluded by using the challenged decoded event itself as the event required to be outside the graph. For the statement in the paper it suffices to quantify over types at most three in any order after the initial type-four existential. The type-three test from Paper IV for a particular prescribed law has no analogous graph quantifier and does not establish a lower type for an arbitrary witnessing law.

The isolated integration placed the unnumbered subsection between the autonomous-family paragraph and the autonomous substitution theorem. Three passes of pdfLaTeX with shell escape and package installation disabled produced 69 pages. The final pass had no unresolved references, warnings or overfull boxes. Definition 1.1 and Theorems 1.2, 2.2, 2.4 and 2.6 retained their labels. This checks the proposed insertion on the named input, independently of later editorial changes.

## SHA-256 of reviewed inputs

| Source | SHA-256 |
| --- | --- |
| TeX insertion | `083c85b131682f147ae59915298ac98140f9c12ac492e14fd2ab7824692d346e` |
| III with the isolated insertion in its main source | `a9e121abf42ed935d3c7dde3a78545ab1622209355f81357f85d156847703dad` |
| III, applications.tex | `ecfc60d0d37d7bd51e10a20b18c38ef7921ca75c673b962d62ee57d7428bd5a4` |
| III, axioms.tex | `d6c6f2ac90d6c289a5f0e5a06a05ae1bf57ccbb4bf43089914f2da8c16aeb33b` |
| III, bias.tex | `11ca4a9e7138c51ea3f5eed470cd3d9cf1c3bc6efd370db4a5f3df0b7a5b7b58` |
| III, comparison.tex | `675f2b34e82766a6c2c50a00fc9b0f493ba0a31c396c46793d16476520b29479` |
| III, internal.tex | `2b804610bbb77f9b8a3f978c1dd3f794220bc35d8a9da3cdae6c74874d09f447` |
| III, main.tex | `3af3824b8655510ca9009a2293f7f73fc90e062c81fc9b80ca3779dcdf61b288` |
| IV, intro.tex | `b8ac7b92c4caeb81094c8ebac1036351e55ed81c103f50457ebf6e21492dd0e0` |
| IV, presentations.tex | `37b8e564409f8232729252d0049b2fd377fc5606ea0288f181b541c4fcb29f43` |
| IV, prescription.tex | `cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8` |
