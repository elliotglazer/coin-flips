# Paper II. Coherent systems and hereditary size

Mathematical working record and tracked author check for 2 January 2027. The main text is the section “Coherent laws and hereditary size” in Paper II. The mathematical arguments below were used in preparing and checking the section. There is no essential numerical or computer-assisted inference.

## Scope and working revisions

Work in ambient ZF. Admit a definable class of sizes closed under equipotence, surjective images and finite products, with the empty and countable sizes included. The largest-size specialization is for a nonempty set $P$ absorbing its square and countably many copies, with $t(P)$ a surjective image of $P$. Here $t(x)$ is the transitive closure of the singleton of $x$. The results distinguish three questions.

1. Which simultaneous assignment of external probabilities is sufficient?
2. When do the expanded set axioms hold on the hereditary universe?
3. Can one recover a simultaneous assignment from a model of the ordinary schemes alone?

The first working section had SHA-256 f312955565dcfe4a513e381a1bf495152d1439477b8406a40e7dbdf5a330b24e. The CFP and interpretation checks of this version both requested an explicit common set of binder data for the ambient-predicate converse. The criterion, the new clarification and a countable separation example are in the next version e87b46343334269624ec4bb78027d47dc786a19145b96e32034025c4fa6bac95. The first version is superseded and is not supplied as a separate snapshot. No proof from it is needed in addition to these versions. The earlier countable example is preserved below as a reversible source change. The final example uses the new random extension theorem. The larger-cardinal version retains the entire model comparison and gives a concrete application in the same paper.

## Mathematical notebook

### Common marginals

An assignment obtained by choosing a host separately at each site would have two potential failures. The choices are indexed by a class, and the laws obtained from different hosts might disagree even on an intersection. The common test $\mathbf 1_A(x+y)$ resolves both issues when the host measures commute. If $\rho$ and $\sigma$ are the projected candidates on the same sites, its integral is $\rho(A)$ when integrating in $x$ first and $\sigma(A)$ in the reverse order. Their commutation is checked by precomposition on the two hosts. The self case uses two independent copies and the two half-board integrals. Thus *the value itself* is defined uniquely without selecting a host, embedding or block arrangement for each site.

Injection coherence now follows by composition. For a joint experiment the two sites can be sent into opposite halves of a single host containing their sum. Its two section integrals then give exactly the required marginal identities. This also covers finite experiments by the same placement. The only empty-board law is a point mass. The converse requires disjoint sums in the system, which force pairwise commutation. The conclusion is uniqueness relative to the supplied cofinal data. It does not establish uniqueness of an arbitrary Fubini measure or commutation of independently obtained measures.

For a quotient $P/E$ the elementary pullback map codes a quotient board as a $P$-board constant along the classes. This gives an injection of *board spaces*. It does not give an injection of site sets as needed for a marginal. Retaining the quotient-site hypotheses removes this possible gap. If all quotients embed into $P$, a single law there suffices.

### Heritage, Replacement and Collection

The union $t(B)=\{B\}\cup\bigcup_{b\in B}t(b)$ is the relevant size calculation. A small set of possible values in $H$ need not a priori contain enough information to bound all their descendants. For an externally given function $f$ on an element of $H$, Replacement requires exactly that $\bigcup_i t(f(i))$ be small. For all ambient predicates this is the fixed point equation in the paper. One direction uses the graph of a bijection from an $H$-representative onto a small subset of $H$. The other uses smallness of the image of every function with small domain. Closure under all small sums suffices, but neither a choice function for arbitrary nonempty sets nor such a sum hypothesis is built into the criterion.

Full Collection asks for one small hitting set for every small family of nonempty subsets of $H$. The predicates can name the relation of admissible witnesses. Conversely the fixed point equation places any such hitting set in $H$. If desired, one can code the finite-arity predicates by unary predicates, since ordered tuples from $H$ are in $H$. This still requires a single expansion accepting all the predicates. Allowing a different expansion for each predicate would not provide a common measure on all tests.

The class $H$ is bounded in the presence of the system. If the streams form a small set, represent each small size by a range inside their power set. Otherwise use a range inside the streams themselves, so the transitive closure bound does not require the collection of all streams. Marked relations on subsets of the power set of the streams then supply a set of codes for $H$. There is no need to choose such codes simultaneously. This is also why two descriptions of a small size have an ambient change of coordinates and why the class of laws has a set-sized presentation.

In the converse for a transitive model with all ambient subsets, an arbitrary surjection from an element induces a kernel relation present in the model by subset closure. The set of equivalence classes is in the model by Replacement. A code transported to a member of the model remains well-founded there. The collapse is unique and computed by set recursion, using Replacement and Separation. These checks do not require Collection.

### Tests on all ambient events

All individual boards on a site in $H$ lie in $H$. Each finite tuple of parameters lies there too, and real cuts have small hereditary size. An external probability assignment therefore evaluates every nested binder by ordinary satisfaction recursion over the set domain. For the converse the extra predicates include every event on a site, even when the collection of its boards is not in $H$. They include arbitrary sequences of such events as a single binary relation. Extensionality identifies values for each section with those for the corresponding individual predicates. Thus uniform countable additivity suffices. The same argument with pairs of boards gives both section identities. Real cuts, finite dyadic sums and comparisons with rationals are unchanged on passage to $H$.

The distinction between a set of values for all formulas and a separate value for each externally chosen syntax is important. A set expansion over the full set language supplies a set of values indexed by formula codes and assignments. Restricting to unary predicates gives the graph of the law in the ambient universe. The two procedures of evaluation and extraction are inverse by formula induction and by invariance under change of presentation. No internal truth predicate or definable global choice appears.

### The largest surjective size

A relation on $P$ with witnesses in $H$ can be replaced by a relation whose witnesses are marked codes in $2^P$. A root and two binary relations record a presenting surjection, its equality relation and the pulled-back membership structure. Retain only valid codes, with every quotient node accessible below the root. Decoding such a code gives an explicit covering map from $P$ onto the full transitive closure of its value. This extra map is the decisive detail. A mere list of values covering the requests would not bound their hereditary size. A list of *codes* covers all those descendants from part of $P^2$. Neither a choice of one code per request nor an extra simultaneous choice of descendant enumerations is needed. The index which supplies a witness may differ from the requesting index.

For a well-ordered infinite $P=\kappa$, the supply condition is equivalent to choice for $\kappa$-indexed families of nonempty subsets of $2^\kappa$. Use the first successful supply index for each request. In the countable instance the additional choice assumption concerns expanded Collection. It is not invoked to prove the Lebesgue example itself.

### Separation of ordinary and full expansions

The early comparison needed a pair of universes agreeing on reals. The following block is the exact countable passage from the intermediate TeX. Replacing the entire example labelled coh:distinction in the checked source by this block, with UTF-8 and LF preserved, reproduces e87b4634 in full. The replay was checked against the complete historical SHA-256 above.

```tex
\begin{example}\label{coh:distinction}
Suppose $T$ is well-orderable and an inner model $W$ of $\ZF$
with all the reals has a Fubini measure on $\N$. Then the
hereditarily countable sets admit ordinary $\mathsf{CFP}$ with
Collection but admit no $\mathsf{CFP}$ expansion with all
ambient predicates.

Indeed $W$ has countable choice for sets of reals. A choice
sequence exists in the ambient universe by well-orderability
and can be coded by one real. Also the two universes have the
same hereditarily countable sets. Each such set is the value of
a real coding a pointed well-founded extensional relation on a
subset of $\N$, and the collapse is absolute.
Apply Corollary~\ref{coh:largest} in $W$ and retain the
interpretations of the ordinary formulas with parameters.
Truth for these formulas is unchanged by induction, since the
domain and all the board variables are unchanged and the
interpretations of the binders on these tests have been retained.
An expansion admitting all ambient predicates would give a
Fubini measure on $\N$ in the ambient universe by
Theorem~\ref{coh:external}, contrary to
Proposition~\ref{siz:nochoice}.
\end{example}
```

The generalization replaces real codes by subsets of $\kappa$ throughout. In the full random extension $W$, the model $M=L(\mathcal P(\kappa)^W)$ has all of them. The same single-subset coding handles both a whole list of witnesses for the supply condition and each separate pointed well-founded relation for the comparison of hereditary universes. The latter comparison is two-way. Upward inclusion takes the covering map from $M$ to $W$. Downward inclusion collapses in $M$ a code constructed in $W$, with its inherited bound. A pairing for $\kappa$ can be fixed in $M$ even if $\kappa$ is singular. The needed existence of a law on $\kappa$ comes from the random extension theorem. The stronger uniqueness and closure conclusions of that theorem are unnecessary here.

The ordinary binder data over $H_{\kappa^+}$ in $M$ are sets retained in $W$. All ordinary formula codes and the assignments for each finite tuple are the same. Formula induction preserves satisfaction, including the expanded Replacement and Collection schemes with ordinary parameters. A new ambient predicate in $W$ may describe an event outside the original data. Existence of an expansion supporting all such predicates would give a full measure in $W$ and contradict the choice obstruction there. Thus the converse for all predicates cannot be inferred from the ordinary schemes.

## Bound verification inputs

The following SHA-256 values bind this check to the indicated Paper II sources.

| Source | SHA-256 | Use |
| --- | --- | --- |
| coherence.tex | 073b72012401d0f026e94f30e6a54acc786427a404cfea35af628ac76cbd79c3 | Section checked here |
| statements.tex | 318a6faf917d17353f3653d023e3752e1c25160b05f8add3372a2e3875212ff0 | Half-board identities and translation invariance |
| size.tex | b2d2e6b1a743cadec5a12d5d2ca43bc02eddf76cac5080c4a27f3263fe5786f0 | Corollary siz:coherent bounds the representatives |
| cfp.tex | f4414ed2feb56dfa7fa61719b0df549654e810470cc428c4269fd9c449332ac3 | Numerical formulation and binder equivalence |
| lebesgue.tex | ce9bbc0377f5e8ee4122696b519f49ff37577bcb7bcc45010d15a035989416eb | Proposition prop:lm in the countable application |
| random-extension.tex | 9fc1d7d57e203f584891ee77714f7e95112a6b1e48682192b569fef9a2422438 | Theorem re:model gives a measure in $M$ |
| choice.tex | d1abd8a7a78958060815e76f2219a22a99bb631f7f35b193863826d63517b466 | Proposition siz:nochoice in $W$ |

I checked the applications of these inputs. Their underlying proofs belong to their respective sections. In particular the translations in the numerical equivalence use the same proofs with additional predicate symbols carried along unchanged. The more recent formulation of the random extension theorem adds the null-cover description. It retains precisely the measure existence used here. No separate literature input is required for the elementary set and coding arguments of this section.

The author check was supplemented by mathematical cross-checks of the criterion and model comparison. The countable variant was also checked before generalization. The separate record on cardinal bounds and coherent systems checks the generalized version. A two-pass isolated typesetting check using the paper preamble and the external cross-reference numbers from the integrated build produced four pages with no unresolved references or overflowing boxes. This typesetting check does not certify the mathematics or replace the final integrated build.

## Independent check of the related sampling argument

I also checked rigidity-sampling.tex at SHA-256 044c222f4a5bd72cc350768fe5edcdcbd52755e471aad7acad90f5669915b604. The assumptions used here are the base numerical theory and the stream set. The later transport statements invoke the identification from the main quasi-categoricity theorem.

The triangular group on triples of binary functions on the finite binary strings preserves the stream law by a triangular translation followed by two translations of the first coordinates. Finite support is a normal subgroup, and pairwise almost disjoint branches give the independent classes used in the commutator computation. In each selected generating family, opposite first and second generators at a common index are never selected together, so the generators commute modulo finite support. The central constant cannot be generated. Assigning independent streams to cosets labels the relevant pairs differently almost everywhere by Fubini. This yields a sign in each required class separately.

For a selected branch in the difference of two masks, the second-coordinate generator changes the sign of exactly one member of the orbit given by the first-coordinate generators, fixing the others almost everywhere. This proves finite orthogonality. The finite Bessel bound requires only finite simultaneous choices. For a given bounded function and fixed positive threshold, a maximal-length finite list of possible masks exists among the bounded finite lengths. Its range exhausts the definable class above that threshold. Replacement collects these uniquely determined finite sets over the reciprocal thresholds and then over the family of functions. The resulting set of masks is null by the finite packing argument in the main theorem.

The row exchange step uses a fresh board and reverses two averages. A single good section suffices to obtain an almost surely constant vector of integrals. Each test function is bounded jointly over its two inputs, with no uniform bound over the index set needed. The small-board-space corollary uses the shared stream law on all subsets of the stream set and the two fixed arrays. The equivariant variant uses exactly the positive invariant domain and the two orders of translation averaging. No argument here recovers arbitrary quotient reports from real-site simulation alone.
