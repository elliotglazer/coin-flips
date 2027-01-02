# CFA and finite types

**Verdict.** In ZF the assertion CFA that some Fubini probability on all events of the real-indexed board satisfies autonomous completeness has a single parameter-free $\Sigma^4_1$ expression. In the language with just arithmetic and incidence one can in fact use the prefix
$$
\exists G^4\ \forall Z^3\ \exists W^3\quad \theta(G,Z,W),
$$
where $\theta$ quantifies only over numbers, streams and boards. This is an upper bound, with no claim of optimality.

## Type convention

Paper IV, *intro.tex* 52–58 and *presentations.tex* 12–30, counts $\omega$, $T=2^\omega$, $X=2^T$ and $\mathcal E=\mathcal P(X)$ as types $0,1,2,3$. Thus an existential event is the leading quantifier at $\Sigma^3_1$. A collection of events has type 4. The probability graph can be such a collection. Code a real number by its canonical strict rational cut $r\in T$. Tag $(E,r)$ by the event
$$
\bigl\{\{0^\frown t:t\in x\}:x\in E\bigr\}
\ \cup\ \bigl\{\{1^\frown r\}\bigr\}.
$$
The two kinds of boards are disjoint, even for $x=\varnothing$. Require $G$ to contain exactly one such code per event, with value in $[0,1]$, and no malformed codes. Replacing the graph by the null ideal keeps the same leading type. Paper II, *reflection.tex* 61–74, recovers each value by the frequency test from that ideal.

## Full range of the tests

For the law and autonomous completeness use Paper III, *main.tex*, def:law and the following autonomous-family definition (lines 103–147, SHA-256 3af3824b8655510ca9009a2293f7f73fc90e062c81fc9b80ca3779dcdf61b288). No restriction to definable events, countable blocks or a chosen list of parameters is intended.

* Products of finitely many boards and a specified sequence of boards fit in a board by disjoint address prefixes. A countable sequence of **events** fits in an event on $\omega\times X$. A field of events indexed by $T$ or $X$ fits in an event on $T\times X$ or $X^2$. All these domains embed by fixed tags in $X$. Thus normalization, countable additivity, translations and site permutations have input data of type at most 3. In particular a permutation of $T$ is given by a relation on $T^2$ of type 2.
* For $D\subseteq X^2$, a table of section values $p(x)=\mu(D_x)$ has type at most 3, using the relation of cut digits on $X\times\omega$. To integrate it, ask for the values of $\{x:p(x)\ge j2^{-n}\}$ for $1\le j\le 2^n$. The sum of these values multiplied by $2^{-n}$ differs from the integral by at most $2^{-n}$. Test the limit against the value of the split-board event. Repeat with the two coordinates interchanged. This accounts for genuinely arbitrary section parameters.
* For autonomous completeness take an equivalence relation on $T$ and a relation $U\subseteq T\times X$. Require $x\in U_t$ to depend only on $x\cap[t]$ and require identical events at equivalent labels. Test that nullity of every $U_t$ implies nullity of their union. Given any family with specified pairwise disjoint supports and null events, discard empty supports, whose events must be empty. Repeat the event at every address of its support. Unused sites have singleton classes with empty event. Conversely index the common sections by the quotient set of classes. This uses no transversal, no injection of the original index set into $T$ and no prior consequence of autonomous completeness. Compare Paper IV, *prescription.tex* 926–949.

## Prefix check in the incidence language

One cannot silently apply the unary predicate $G$ to an unevaluated section formula. Here is a direct verification of the displayed bound. Use tags in $Z$ for a proposed test, its input parameters and a proposed complete table of its numerical queries. A query is indexed by a board or lower data and asks for an event defined by a lower-sort formula from $Z$ and the index. Its proposed value is read from the table. The table includes the inner and outer queries in the integral calculation. The outer sets are computed from the proposed inner values. Totality and validity of the proposed numerical entries, and success of the test on those entries, can be checked with lower sorts alone.

Ignore malformed challenges. If a well-formed test fails on its table, require $W$ to be the tagged event for one queried pair **outside** $G$. This is checked by a lower-sort index, extensional agreement on all boards with the required code, and $W\notin G$. A true law always admits such a response to a failed test, since correct inner values fix the outer queries. Conversely, for a single-valued total graph the actual table exists by Replacement and Separation in ZF. A failed axiom on this table has no possible response. There is no need to choose tables for several tests simultaneously.

Graph validity uses the same prefix. For a given event in $Z$, totality requires a code $W\in G$ with that event component. For two proposed different values of one event, require $W$ to be one of the two codes and outside $G$. For any malformed graph entry require its absence. The finitely many challenge forms share one universally quantified event by tagging. Thus verification for a given graph admits a $\Pi^3_2$ matrix relative to that graph, and the only quantifier of type 4 is the initial existential one.

Paper IV, *prescription.tex* 907–966, verifies a **particular prescription** from an event-sized computation record. Its $\Pi^3_1$ sufficient principle and the associated definitions of rational cuts do not provide a reduction of arbitrary CFA to $\Sigma^3_1$ or $\Pi^3_1$. The type count alone would not rule out some other equivalence at a lower level.
