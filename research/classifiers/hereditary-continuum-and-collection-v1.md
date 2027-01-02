# Collection at the size of the continuum

**Abstract.** In the real classifier model, take the sets whose transitive closures inject into the reals. We prove Collection in this structure, even for relations supplied by the ambient symmetric model. Every set in the structure is well-orderable or has the cardinality of the reals. Zorn's lemma, the Partition Principle and cardinal comparability hold, while a family of countable sets of reals has no choice function. Power sets exist exactly for countable sets. The proof of Collection uses a change of variables in the forcing which allows the real on which a witness depends to vary as a row index.

## 1. The structure and the claims

We work with the construction of *Autonomous completeness and real classifiers*, second draft, abbreviated ACQ. The choice ground is \(V\), the full forcing extension is \(W\), and the symmetric model is \(M\). Put
\[
       \kappa=(2^{\aleph_0})^V,\qquad T=2^\omega,\qquad
       H=\{a\in M:M\models {\rm tc}(\{a\})\preccurlyeq T\}.
\]
Here \(\preccurlyeq\) means that there is an injection. Including the root \(a\) does not affect this definition. We write countable to include finite sets. All the size comparisons defining \(H\) take place in \(M\).

**Theorem.** In this construction the following assertions hold.

**Set theory.** The transitive structure \(H\) satisfies all the axioms of ZF except Power Set, with full Separation, Replacement and Collection. In fact if \(a\in H\) and \(R\in M\) is any relation from \(a\) to \(H\) with domain \(a\), some \(b\in H\) consists of witnesses and meets every section \(R_x\), \(x\in a\).

**Ordinals and choice.** The ordinal height of \(H\) is \((\kappa^+)^V\). Its largest well-orderable cardinal is \(\kappa\). Dependent choice holds for every ordinal length in \(H\), including the scheme for definable serial rules on histories. There is choice for all well-ordered families and for all families of nonempty finite sets. Choice for arbitrary families of nonempty countable sets of reals fails.

**Sizes and partitions.** In \(H\) every set is well-orderable or equipotent to \(T\), and \(T\) is not well-orderable. Any two sets are comparable by injection. Every surjection \(a\to b\) implies the existence of an injection \(b\to a\). This is the full Partition Principle in \(H\).

**Maximality.** Zorn's lemma and Reflection hold. The Hausdorff maximal principle and the Boolean Prime Ideal Theorem fail.

**Power sets.** In \(H\) the power set of \(a\) exists if and only if \(a\) is countable. In particular \(H\) has the set of all reals and contains every individual subset of it belonging to \(M\).

Two issues require care. Zorn's lemma concerns chains that belong to the structure. Collection concerns sets of witnesses that can be presented simultaneously. Knowing separately that a real-indexed family of objects has small transitive closures gives no simultaneous list of injections of those closures into \(T\). The proof in §§5–8 supplies a real-indexed collection of codes for witnesses. It need not select a single witness at each input.

## 2. Coding, supports and ordinals

**Coding.** The class \(H\) is a set in \(M\). A subset of \(T\) can code a domain \(U\subseteq T\), a well-founded extensional relation on \(U\), and one marked point. Use interleaving and disjoint prefix codes. Collapse the relation in \(M\) and read the marked point. Every such result belongs to \(H\), and every member of \(H\) is obtained in this way by transferring membership on its transitive closure. Thus Separation and Replacement on the set of codes in \(M\) suffice to form \(H\).

Transitivity, Empty Set, Pairing, Union, Infinity, Extensionality and Foundation follow directly. Every subset in \(M\) of a member of \(H\) is in \(H\). This gives full Separation by relativization in \(M\), including with predicates from \(M\). Finite products of members of \(H\) are in \(H\) by interleaving reals and coding the finitely many additional levels of ordered pairs. In particular every relation in \(M\) between two members of \(H\) belongs to \(H\). Injections and well-orderings between or on these sets can be used in \(H\).

**Forcing conventions.** We recall precisely which features of ACQ are used. All constructions with names and probability algebras are in \(V\). The full probability algebra is \(B\), its probability is \(m\), and its original array of independent bits is \(A\) of width \(\lambda>\kappa^+\). Small means of size at most \(\kappa\) in \(V\). A support consists of a small closed diagram \(D\) of tags and a small set \(P\) of raw positions containing the declared parameters of these tags. The named functions of a tag consist of a bit at every real outside a small deletion list and a distinct random real label for each class of a specified equivalence on a possibly partial domain. A memory is the closed set of earlier tags over which its data are given.

Use \(F_D(U)\) for the free probability algebra on \(D\) and raw positions \(U\). The named set of reals of a complete subalgebra \(C\) is \(T_C\), the range of its ground list of real names. Membership and equality here and below are Boolean assertions, including agreement on parts of the probability space. We use the following conclusions of ACQ. The group \(\Gamma\) is its symmetric group and CPP is the statement that every equivalence on \(T\) is the kernel of a function \(T\to T\).

**Terms and forgetting.** By ACQ Lemmas 3 and 4, after forgetting the other tags, \(B\) is \(F_D(U)\) for a full-width raw array containing \(A\) and the response tapes of the forgotten tags. Every Boolean and real name has a countable well-founded term in the retained graphs and raw bits. Inclusions of raw arrays are canonical on terms. Disjoint sets of additional positions give relatively independent algebras over the common experiment. At a service cut the same conclusions apply to the completed memory, with all other earlier response tapes counted as raw. A smaller experiment can be run to completion before adding further raw positions. In particular the new raw bits are independent of the entire earlier experiment.

**Tables.** A table on real arguments is a system of Boolean coefficients respecting equality on Boolean parts. By ACQ Lemmas 7 and 1, a table supported by \(D,P\) in the symmetric model is invariant under *all* probability automorphisms preserving the indicated graphs and fixing \(P\). It restricts to every raw subarray containing \(P\) with at least \(\kappa\) further positions. This holds also for a scalar Boolean, using a constant table. Conversely, a table with this invariance gives an internal relation, since all real names are hereditarily symmetric. These facts apply to predicates about sets of arbitrary rank when their free arguments are reals. We use the strong invariance only on the tables.

**Matching.** Over any small exact closed memory there are \(\lambda\) auxiliary tags of every admissible type. Memories can be enlarged along a well-founded order by lifting the old tables. ACQ Lemma 5 extends an isomorphism of two small full-width diagrams when it has the indicated raw action and the images and inverse images of the graphs are supported tables. We will use the identity and raw permutations as raw actions. Pair all distinguished samples outside both diagrams identically. Any exceptional unpaired samples can be matched among the other tags of their ordinary type, since each corresponding class has \(\lambda\) auxiliary copies. The resulting full map belongs to the group \(\Gamma\) of ACQ §7. Support therefore controls its action even on parameters of arbitrary rank.

**Lemma 1 (short sequences).** For every \(\delta<(\kappa^+)^V\), every sequence in \(W\) of length \(\delta\) of elements of \(M\) belongs to \(M\). The same assertion holds for \(H\).

**Proof.** For \(M\) use the argument of ACQ §7 at size \(\kappa\). For each position of a name of the sequence take a maximal antichain on the part where its entry agrees with a hereditarily symmetric name, choosing such a name on each piece. One can bound the required ranks by taking least ranks for the possible Boolean values and using Collection in \(V\). The antichains are countable. Default elsewhere, and include the supports of the conditions and of the chosen names. The union of at most \(\kappa\) small supports is small. The combined name is hereditarily symmetric and gives the required sequence whenever the original entries are in \(M\).

For a sequence of members \(a_i\) of \(H\), choose in \(W\) injections in \(M\) of their rooted transitive closures into \(T\). Equivalently one may choose codes in \(M\) from the set of codes above. Both sequences belong to \(M\) by the first assertion. Their transitive closures can now be combined using the first index at which a point occurs and the injection there. We have \(\delta\preccurlyeq T\) by a ground injection. The ordered pairs and the graph of the sequence add only a real-indexed set of objects. Thus the sequence belongs to \(H\). \(\square\)

**The height.** No injection of \((\kappa^+)^V\) into \(T\) exists in \(M\). Given a supported name for such a map, take \(S\supseteq P\) of size \(\kappa\) with \(\kappa\) spare positions. By the scalar table assertion, for each ground ordinal argument all output bits belong to \(C=F_D(S)\). This algebra has at most \(\kappa\) real names since \(\kappa^{\aleph_0}=\kappa\) in the ground. The forcing is ccc and preserves the cardinals. The alleged injection cannot have range in \(T_C\). Here and in similar arguments one may decide the hypotheses on a condition, add its support and use default values off that condition.

All smaller ordinals inject into the ground reals. Thus \({\rm Ord}\cap H=(\kappa^+)^V\), and the ground cardinal \(\kappa\) is the last well-orderable cardinal of \(H\). The continuum \(T\) cannot be well-ordered in \(M\), since it has at least \(\lambda\) elements in \(W\) by the raw array. The continuum partition principle in \(M\) also rules out a surjection of \(T\) onto \((\kappa^+)^V\).

For dependent choice of any length \(\delta\in H\) that is an ordinal, solve the recursion in \(W\) using its choice and the set structure \(H\). Every partial history, and finally the whole history, belongs to \(H\) by Lemma 1. The serial hypothesis therefore applies at every step. This includes choice for every well-ordered family in \(H\).

## 3. Every large set of reals contains a copy of the reals

**Lemma 2 (size dichotomy).** In \(M\), every subset \(E\) of \(T\) is well-orderable or admits an injection of \(T\) into \(E\).

**Proof.** Suppose a positive condition \(d\) forces failure, and include it in the support \(D,P\) of \(E\). As above let \(C=F_D(S)\) for a small \(S\supseteq P\) with \(\kappa\) spare positions. The set \(T_C\) is well-orderable in \(M\). In fact its ground enumeration by at most \(\kappa\) real names is supported by \(D,S\), since each bit is given by a term on these data. Hence on a positive part of \(d\) there is a real outside \(T_C\) in \(E\).

In the presentation forgotten to \(D\), write such a real as \(a(z)\), a term on \(D,S\) and one stream \(z\) of distinct raw positions outside \(S\). Pad the stream if necessary. By locality,
\[
                 c(z)=d\wedge\|a(z)\in E\setminus T_C\|
\]
belongs to the algebra on \(D,S\) and that stream. Let \(p=\mathbb E_m({\bf1}_{c(z)}\mid C)\), and let \(q=\|p>0\|\). Then \(0<q\leq d\). Any fresh ground stream in this presentation has the same conditional success probability, by permuting the raw positions over \(S\).

For disjoint fresh ground streams \(z_n\), the events \(c(z_n)\) are conditionally independent over \(C\). Apply relative independence with the first \(n\) streams on one side and the next stream on the other. The conditional probability of \(n\) consecutive failures is \((1-p)^n\). Thus on \(q\) some stream succeeds almost surely. Moreover two disjoint streams cannot give equal successful outputs on any positive part. Equality of the two terms would have a representative from \(C\) on that part by the equality case of ACQ Lemma 2. Success excludes this.

To realize enough trials inside \(M\), take an auxiliary tag outside \(D\) with empty memory and full label domain, classifying equality. Write \(g:T\to T\) for its label function. In the physical presentation allocate one entire stream of slots to each newly served real of this tag. This is possible since for equality the number of fresh labels is exactly the number of fresh real arguments, of deterministic size by ACQ Lemma 3. Forgetting to \(D\) makes these streams disjoint ground blocks of raw positions outside \(S\).

Split each such stream into countably many disjoint columns by a fixed pairing of the integers. On \(q\) every physical stream has a successful column and outputs from different streams are distinct. Indeed these are Boolean value one assertions relative to \(q\) for each ground stream and each ground pair, so they hold together. A single ground stream supplies *all* columns for its assigned argument. This avoids selecting a different physical stream for each trial depending on earlier outcomes.

In \(M\) send \(t\) to the first value \(a(g(t)_n)\) in \(E\setminus T_C\), where \(g(t)_n\) is column \(n\) of \(g(t)\). Term evaluation with a real variable is available by well-founded recursion. The rule uses only the supported data and \(g\). On \(q\) it is a total injection into \(E\), contradicting \(q\leq d\). \(\square\)

Every \(a\in H\) has an injection into \(T\) belonging to \(H\). Apply Lemma 2 to the image and transfer the maps back. Consequently the possible sizes in \(H\) are precisely the ground well-orderable cardinals through \(\kappa\), together with one larger size, that of \(T\). They are linearly ordered. If \(f:a\to b\) is onto and \(a\) is well-orderable, use the first preimage of each element. Otherwise \(T\) injects into \(a\), and \(b\) injects into \(T\). This proves the Partition Principle. Every set in \(H\) is linearly orderable by an injection into \(T\). Ordering the union of a family of nonempty finite sets gives a choice function by taking least elements.

**Failure of choice.** On \(T\) let \(E_0\) be agreement except at finitely many coordinates. In \(M\) the quotient \(T/E_0\) injects into \(T\) by CPP. Its members are countable sets of reals, and the entire family belongs to \(H\) since the remaining transitive closure is bounded by \(T\) and the hereditarily finite objects. A choice function in \(H\) would give a transversal in \(M\).

Project the ACQ probability onto any fixed countably infinite list of distinct coordinates. In \(M\) this gives a countably additive probability on all subsets of \(T\), invariant under finite flips. The translates of a transversal by the countable group of finite flips would be disjoint, have equal mass and cover \(T\). This is impossible. Thus the stated family has no choice function. The probability in this argument is used in \(M\). Its entire domain is too large to be a set of \(H\).

## 4. Where Power Set stops

**Lemma 3 (a missing power set).** In \(M\) there is no surjection from \(T\) onto \(\mathcal P(\omega_1)\).

**Proof.** Let \(f:T\to\mathcal P(\omega_1)\) have support \(D,P\), and choose \(S\) as in §3. Choose distinct original raw positions \(b_\xi\in A\setminus S\), \(\xi<\omega_1\). Let \(Z\subseteq\omega_1\) record which of their bits are one. This name is symmetric since \(\omega_1\leq\kappa\).

Fix any real name \(t\). After forgetting to \(D\), its term uses only a countable set \(U_t\) of positions beyond \(S\). For each \(\xi<\omega_1\), the table \(x\mapsto\|\xi\in f(x)\|\) has the same support \(D,P\). Therefore every bit of \(f(t)\) belongs to \(F_D(S\cup U_t)\). Infinitely many of the \(b_\xi\) are outside this array. Take a ground sequence of them. Their bits are independent fair bits over this entire subalgebra by delayed raw addition. The probability of agreement on its first \(n\) bits is \(2^{-n}\). Hence \(\|f(t)=Z\|=0\). Taking the Boolean join over all real names gives zero again. \(\square\)

For every \(a\in H\), the subsets of \(a\) in \(M\) are exactly the subsets present individually in \(H\). If \(a\) is countable, one enumeration or injection into \(\omega\) codes all those subsets by reals. The remaining transitive closure uses only that of \(a\), so \(\mathcal P^M(a)\in H\). If \(a\) is uncountable, \(\omega_1\) injects into \(a\) by the dichotomy. A power set of \(a\) in \(H\) would therefore give an injection of \(\mathcal P^M(\omega_1)\) into \(T\), and hence a surjection in the other direction in \(M\), contrary to Lemma 3. This proves the exact assertion about Power Set.

## 5. Varying a real parameter

To prove Collection we will first cover the possible inputs of a relation on reals by a real-indexed family of candidate witnesses. There is an obstacle even for a single formula evaluated at a real of the form \(a(z)\). A chosen witness may use a classifier whose equivalence was declared with the bits of \(z\) as fixed parameters. We need the witness to be available as \(z\) varies. We first explain how to vary a parameter of a table. In §6 we do the same for an entire supporting diagram.

**Lemma 4 (extension of a table).** On a free probability algebra fix some graphs and raw positions and let \(G\) be the full group of probability automorphisms preserving those data. Let \(z\) be a real name. A table \(Q(u)\) invariant under the subgroup fixing \(z\) is the section at \(z\) of a \(G\)-invariant table \(\widehat Q(t,u)\). The variable \(u\) may be a tuple. A domain and equivalence on it may be extended together, with an empty domain where there is no prescribed section.

**Proof.** For \(\pi\in G\) let \((\pi Q)(u)=\pi(Q(\pi^{-1}u))\). Set
\[
      \widehat Q(t,u)=\bigvee_{\pi\in G}
                      \bigl(\|t=\pi z\|\wedge(\pi Q)(u)\bigr).
\]
It suffices to prove agreement on overlaps. We claim that \(\gamma Q\) agrees with \(Q\) on \(\|\gamma z=z\|\) for any \(\gamma\in G\). Suppose a positive Boolean \(e\) there witnesses disagreement at some argument. If \(e\wedge b=e\wedge\gamma b\) for every Boolean \(b\), all names and coefficients are unchanged on \(e\), an immediate contradiction. Otherwise, replacing \(b\) by its complement if needed, take
\[
                 0<d=e\wedge b\wedge\neg\gamma b.
\]
Then \(d\) and \(\gamma^{-1}d\) are disjoint. Exchange these pieces by \(\gamma\) from \(\gamma^{-1}d\) to \(d\), and by \(\gamma^{-1}\) in reverse, fixing the rest. This is an involution in \(G\), since the prescribed graphs and bits are preserved on each piece. It fixes \(z\) by the agreement on \(d\) and its inverse image. Its action on the table on the target piece \(d\) agrees with that of \(\gamma\). This contradicts the hypothesized disagreement.

Applying the claim to the relative automorphism of two prescribed sections gives compatibility. Invariance follows by reindexing the join. On the union of the agreement pieces all Boolean assertions about the domain and equivalence hold by transport. Elsewhere put the domain empty. \(\square\)

We will apply this lemma with \(z\) a stream of bits at fixed distinct raw positions. Its stabilizer fixes each of those bits. The lemma needs no assertion that all real names lie in the orbit of that stream.

## 6. Removing a stream from the supporting parameters

**Lemma 5 (changing the support).** Let \(D\subseteq J\) be small closed diagrams. Let \(P\) include the parameters of \(D\), let \(Z\) be a countably infinite set of raw positions disjoint from \(P\), and use a fixed enumeration of \(Z\) to form the real \(z\). Let \(Q\) be small, disjoint from \(P\cup Z\), with all parameters of \(J\) in \(P\cup Q\cup Z\). Assume \(P\) is small.

There is a small closed diagram \(D\cup U\) of which the added tags are auxiliary, with declared parameters in \(P\cup Q\), and an element \(\sigma\in\Gamma\) fixing all original raw positions and the \(D\)-graphs such that the images of the \(J\)-graphs are supported on
\[
                      D\cup U,\qquad P\cup Q\cup Z.
\]
In particular the positions \(Z\) may occur in the formulas reading the images, but are no longer among the required parameters of the supporting tags.

**Proof.** Well-order \(J\setminus D\) in predecessor order as \((j_i:i<\gamma)\), \(\gamma<\kappa^+\). At each step we replace a pair of source tags \(j_i,v_i\) by a single target tag \(u_i\), with \(v_i,u_i\) new auxiliary tags. The row of \(u_i\) at \(z\) carries \(j_i\). The other requests of \(u_i\) are carried by \(v_i\). Both sides must use every independent bit to obtain an invertible change of presentation.

At step \(i\) the two previous diagrams are
\[
    D_i^- = D\cup\{j_k,v_k:k<i\},\qquad
    D_i^+ = D\cup\{u_k:k<i\}.
\]
Use \(D_i^-\) as the memory of both source tags, enlarging the old memory of \(j_i\) by ACQ Lemma 4, and \(D_i^+\) for the target. The actual tags \(v_i,u_i\) will be taken from the exact supplies over these memories. The old \(j_i\) never depends originally on a new tag. The earlier diagrams are original-closed, and the enlarged order remains well founded. All new tags may be chosen distinct and outside \(J\).

Suppose we have constructed the isomorphism \(\beta_i\) of the previous full-width diagrams, fixing the raw positions and \(D\), with supported graph formulas in both directions using \(P\cup Q\cup Z\). Initially it is the identity. Transport the type of \(j_i\) by \(\beta_i\). Denote its deleted set on the target side by \(K\), its label domain by \(L\), and its equivalence by \(E\). The data are invariant under the full stabilizer of the target memory and \(P\cup Q\cup Z\). Indeed such an automorphism conjugates to one preserving the source graphs and required parameters. The deletion list transports term by term.

**The label requests.** Apply Lemma 4 on the target memory, with the group fixing its graphs and \(P\cup Q\), to the domain and equivalence of the transported type. Obtain \(\widehat L(t,x)\) and \(\widehat E(t,x,y)\) agreeing at \(t=z\) with \(L,E\). Give \(u_i\) the domain of pairs \((t,x)\) satisfying \(\widehat L(t,x)\), and compare pairs exactly when their first coordinates agree and the corresponding \(\widehat E\) holds. We identify pairs with reals by interleaving. Its binary function is total. The whole declaration uses only \(P\cup Q\) as raw support, by induction on the target memories. Choose an auxiliary tag with this declaration and support.

For the label part of \(v_i\) pull back by \(\beta_i\) the restriction of this declaration to \(t\ne z\). Give \(v_i\) a total binary function. This type is supported using \(P\cup Q\cup Z\). Choose the auxiliary source tag accordingly. The classes in the row \(t=z\) are exactly the transported \(j_i\)-classes and cannot merge with a class on any other row. Thus on the target side the images of the two label graphs are the row at \(z\) and the remaining rows, respectively, on their proper domains.

**The bit requests.** At the target, send the bit request of \(j_i\) at \(x\notin K\) to \((z,x)\), with argument transport understood. The auxiliary binary function must supply precisely the remaining positions
\[
                  B_i=\{(t,x):t\ne z\ \text{or}\ x\in K\}.
\]
There is a canonical bijection from \(T\) to \(B_i\) using \(z,K\). For precision, put \(a\) equal to \(z\) with its first bit reversed and let \(p(t,x)\) be the interleaving. On the whole address space use the injection
\[
                  j(t,x)=(a,p(t,x))
\]
into \(B_i\). For \(C_0=T^2\setminus B_i\) put \(C_*=\bigcup_{n<\omega}j^n[C_0]\). The map equal to \(j\) on \(C_*\) and the identity elsewhere is a bijection of \(T^2\) onto \(B_i\). Precompose by deinterleaving. This construction and its inverse restrict to every complete memory history containing the parameters. Indeed membership in \(C_*\) is tested by finitely many successive inverse steps for each fixed \(n\), then a countable disjunction. A predecessor, when it exists, is recovered by decoding the second coordinate. Membership in \(K\) is given by the transported deletion list. Thus a request already present at an earlier common service is carried to an already present request in both directions.

**Realization, including at limits.** Here is the verification that the prescribed changes give probability isomorphisms at every prefix. Use common periods for the two source tags at each step and the corresponding target tag, above all periods in their memories. Take equal calendars for \(D\). At a fixed prefix, including a limit prefix, run the entire diagram with these periods. Transport the physical histories successively. For \(D\) this is pure transport. At a paired service the previous memories are complete on the histories. All earlier graph formulas on the reals of the histories are already valid by cofinality of their lower services and the previous identifications. The isomorphism on the canonical memory nodes is \(\beta_i\), by its formulas on generating terms.

More explicitly, forgetting the other tags at the cut realizes these histories as memory experiments with extra raw arrays, possibly indexed differently on the two sides. On the canonical nodes the two type readings agree after transport. On the whole history the transported reading is invariant under the target memory stabilizer fixing \(P\cup Q\cup Z\), by the earlier graph and inverse formulas. ACQ Lemmas 1 and 4 therefore identify it there with the lift of the canonical reading. The row decomposition and the bijection for \(B_i\) are natural in these same histories. An old class is recognized by having some representative in an earlier domain. The current history map extends the preceding service maps, so this test is preserved too. Hence the fresh requests, including the bits of every label stream, match bijectively. Conditional reindexing of independent bits realizes the next step. At limits of physical time take the completed history and its compatible isomorphisms.

At the final horizon all queries have been served. The source graphs are recovered by restricting the target graphs to the specified ranges and using the prescribed addresses. The inverse formulas assemble the two graphs on those ranges. The formulas in either direction are supported by the indicated memory graphs and \(P\cup Q\cup Z\). This verifies the induction. At a limit of tag indices one works on the whole prefix just described, using only the earlier \(\beta_i\) for its proper memories. The resulting map restricts to each earlier one by the term formulas. No density of a union of prefix nodes is required.

Finally the two full-width small diagrams, with the old source memories read by enlargement, are original-closed. ACQ Lemma 5 extends their isomorphism to a member of \(\Gamma\) as in §2. Taking \(U=\{u_i:i<\gamma\}\) proves the lemma. \(\square\)

## 7. A real-indexed supply of witnesses

**Lemma 6 (covering witnesses).** In \(M\), if \(\mathcal R\subseteq T\times\mathcal P(T)\) has domain \(T\), there is a family \((Y_s:s\in T)\) of subsets of \(T\) such that
\[
                 (\forall x\in T)(\exists s\in T)\quad
                                   \mathcal R(x,Y_s).
\]

**Proof.** Choose a support \(D,P\) of the given relation. Enlarge \(P\) by \(\kappa\) spare positions if necessary. Choose a countable stream \(z\) on a set \(Z\) of distinct original raw positions outside \(P\). Work with a name forced to have the stated domain, defaulting to a trivial relation outside a given condition if needed.

List in \(V\) all countable real terms \(f(t)\) on \(D,P\) and a variable real \(t\). Let \(I\) index this list. There are at most \(\kappa\) terms. They are interpreted in \(M\) by recursion, yielding functions of \(t\) supported by \(D,P\). On any array extending \(P\), a real name given by a term on \(D\) and raw positions can be written as \(f(w)\) for a term from this list and a stream \(w\) of distinct positions outside \(P\). Enumerate the positions used outside \(P\), repeat variables in the term when a bit recurs, and pad with unused positions to make the stream infinite.

**Witnesses for the fixed stream.** For each \(f\in I\) choose in the ground a symmetric name \(Y_f\subseteq T\) with \(\|\mathcal R(f(z),Y_f)\|=1\). Indeed the possible witnesses are given by a set of supported membership tables. Their success values have join one. Mix witnesses along a countable maximal antichain, including supports of its conditions. A single small closed diagram \(J\supseteq D\) and a set of positions \(P\cup Q\cup Z\) as in Lemma 5 support all these names, since \(|I|\leq\kappa\).

Apply Lemma 5. The resulting \(\sigma\) fixes \(\mathcal R\), the terms \(f\) as functions, and \(z\). Thus \(\sigma Y_f\) is still a witness at \(f(z)\). Its membership table is supported by the target graphs \(D\cup U\) and \(P\cup Q\cup Z\). To see this, conjugate a member of the supporting subgroup back by \(\sigma\). It fixes the original supporting graphs and positions by the prescribed image formulas. ACQ Lemma 7 promotes the resulting table invariance to the full stabilizer.

Apply Lemma 4 in \(B\) with the group fixing \(D\cup U,P\cup Q\). We obtain a supported family \(t\mapsto Y_f(t)\) with \(Y_f(z)=\sigma Y_f\). All these families together are internal, with the common support \(D\cup U,P\cup Q\). In particular the unary table
\[
                         t\longmapsto
                   \|\mathcal R(f(t),Y_f(t))\|
\]
has that support. By ACQ Lemma 7 it is invariant under the full stabilizer. In a presentation forgotten to \(D\cup U\), permute the raw stream \(z\) onto any ground stream of distinct raw positions outside \(P\cup Q\). We obtain success with value one at every such stream. The same argument works in any presentation of this kind retaining the original raw positions, even when the destination stream uses forgotten response positions. The success assertion need not hold at every real argument of this one family.

**Disjoint copies over the background.** Make \(\omega_1\) copies indexed by \(\xi<\omega_1\) with additional graphs \(U^\xi\) and additional raw supports \(Q^\xi\). The added tag sets are disjoint from each other and from \(D\). The \(Q^\xi\) are pairwise disjoint and avoid \(P\cup Z\). Each diagram \(D\cup U^\xi\) is closed and uses only \(P\cup Q^\xi\) as declared parameters.

For the construction take a raw permutation over \(P\cup Z\) carrying \(Q\) onto \(Q^\xi\), and transport \(U\) over \(D\) in predecessor order. Each successive transported declaration is supported over the corresponding earlier graphs and \(P\cup Q^\xi\). Choose an unused auxiliary copy with precisely that memory and support. The matching argument of ACQ Lemma 5 gives a group element fixing \(D,P,z\) and carrying the old added graphs to the selected ones. In particular it preserves \(\mathcal R\). Transporting the families gives \(Y_f^\xi(t)\) with
\[
                    \|\mathcal R(f(w),Y_f^\xi(w))\|=1
\]
for every ground stream \(w\) of distinct raw positions outside \(P\cup Q^\xi\) in the presentation forgotten to \(D\cup U^\xi\). This uses the unary table test anew on the copy. All the copies together have a small support, since \(\omega_1\leq\kappa\).

**Coverage.** Write \(D^*=D\cup\bigcup_\xi U^\xi\) and \(P^*=P\cup\bigcup_\xi Q^\xi\). Suppose some real has positive Boolean value for the predicate
\[
                \neg\exists \xi,f,t\quad
                       \mathcal R(x,Y_f^\xi(t)).
\]
This is a unary table supported by \(D^*,P^*\). In the presentation forgotten to \(D^*\), move the countably many extra raw positions of a term for that real into \(A\) by a raw permutation over \(P^*\). Strong support preserves positivity. We may therefore take the real \(x\) in \(F_{D^*}(A)\).

A term for \(x\) mentions only countably many tags and positions. Choose \(\xi\) such that it mentions no tag in \(U^\xi\) and no position in \(Q^\xi\). The other copies have no dependency on these data. Put
\[
             D^- = D\cup\bigcup_{\eta\ne\xi}U^\eta,\qquad
             C^- = F_{D^-}(A\setminus Q^\xi).
\]
Thus \(x\) lies in \(C^-\). We explain why the stream representing this term can now be taken fresh for copy \(\xi\).

Run \(C^-\) to a complete cut, before releasing \(Q^\xi\) and before starting \(U^\xi\). The order is permitted since the other copies use none of these parameters or graphs. If the postponed raw set is nonempty and finite one can postpone also infinitely many unused positions outside \(P^*\cup Z\) and the term for \(x\), reducing the prefix accordingly. This is the delayed presentation of ACQ Lemmas 3 and 4, with the same comparison as in ACQ Lemma 6 if a later tag has a delayed parameter. All the earlier memories already have their parameters and full width.

Within this prefix forget to \(D\). Its raw positions are the initial ones and the physical tapes of the other copies through the cut. When the entire diagram is forgotten to \(D\cup U^\xi\), these very positions are raw in that presentation as well. They exclude \(Q^\xi\). The canonical embeddings agree because the retained \(D\)-services have the same physical histories and every \(D\)-request on a prefix real is answered inside the prefix. All the data here can be read on the full algebra by first forgetting to \(D^*\), or by extending the presentation at the last complete cut by the additional raw positions. The original raw bits and indicated graphs are preserved by the identifications.

It follows that \(x=f(w)\) for a listed term and a stream of distinct positions outside \(P\cup Q^\xi\) in the presentation for copy \(\xi\). Its success assertion contradicts the positive failure. This argument uses an unused copy for the particular term. A claim that all input reals were independent of one fixed collection of witnesses would be insufficient.

The family indexed by \(\omega_1\times I\times T\) therefore supplies the required witnesses. The first two factors together inject into the ground reals, and interleaving codes the full index set by reals. Fill unused indices by the empty set. \(\square\)

## 8. Collection and its consequences

Let \(a\in H\) and let \(R\in M\) be a relation from \(a\) to \(H\) with domain \(a\). Fix an injection \(j:a\to T\) in \(M\). On \(x=j(u)\) ask for a code \(Y\subseteq T\) of an object \(v\in H\) with \(uRv\). For other \(x\) ask for a fixed trivial code. This defines a total relation in \(M\) of the form in Lemma 6. Obtain the family \((Y_s:s\in T)\) from that lemma.

Discard invalid codes and those whose decoded object witnesses no instance of \(R\). Let \(b\) consist of the remaining decoded objects. It meets every section. There is a surjection onto the union of their rooted transitive closures from a subset of \(T^2\). In fact a pair \((s,t)\) gives the collapse of the node \(t\) of code \(Y_s\), when \(t\) is the root or lies below the root. Every object required occurs this way. All these collapses are formed in \(M\), and the codes already supply the presentations simultaneously.

By CPP in \(M\) any image of a subset of \(T^2\) injects into \(T\). Interleave the pair, classify the fibers, and if needed give the unused inputs a separate equivalence class. Thus this union of transitive closures injects into \(T\). Adding the single root \(b\) shows \(b\in H\). This proves the strong form of Collection in §1. In particular every formula of \(H\) with set parameters gives such a relation in \(M\) by relativization. Replacement follows by Separation, completing the theorem. \(\square\)

## 9. Zorn's lemma and maximal chains

The full choice extension \(W\) may have new chains in orders from \(H\). The next bound applies even to those chains.

**Lemma 7 (length of a chain).** If an asymmetric relation on \(T\) belongs to \(M\), then in \(W\) it has no increasing sequence of length \((\kappa^+)^V\), where every earlier term is required to precede every later term.

**Proof.** Suppose a Boolean \(d>0\) forces such a sequence \((x_\alpha:\alpha<\kappa^+)\). Use a supported name for the relation, including \(d\) in its support \(D,P\) and making the relation empty off \(d\) if necessary. The sequence need not have a symmetric name. Its individual terms have real names, using defaults off \(d\).

Forget to \(D\). Write each \(x_\alpha\) by a countable term in \(D,P\) and a tuple of distinct raw positions outside \(P\), padded to length \(\omega\). There are at most \(\kappa\) possible terms with the tuple positions replaced by formal variables. In \(V\) restrict to \(\kappa^+\) indices with the same term. Their tuples must be distinct.

We give the thinning argument to account for the order of positions within a tuple. Build a set \(L\) of raw positions of size at most \(\kappa\) in \(\omega_1\) steps. At each step, for each partial function from \(\omega\) into the current set that extends to a tuple on our list, include the entire range of one such tuple. Take unions at limits. There are at most \(\kappa\) choices to make per step since \(\kappa^{\aleph_0}=\kappa\). A partial assignment into the final \(L\) already has range in an earlier stage. Choose a listed tuple \(u\) not wholly in \(L\), possible since at most \(\kappa\) tuples are wholly in \(L\). Its restriction to entries in \(L\) is matched by a listed tuple \(v\) wholly in \(L\). The two tuples have identical entries on their common range and their other entries are disjoint.

Swap the unequal corresponding entries by a permutation fixing \(P\). It exchanges the two real names. It preserves \(d\) and the relation table by ACQ Lemma 7 and the free law after forgetting. Whichever of the two indices came first, on \(d\) both strict comparisons now hold. This contradicts asymmetry. \(\square\)

**Zorn's lemma.** Suppose in \(H\) a nonempty partial order has upper bounds for all chains but no maximal element. Carry its strict order to a subset of \(T\) by an injection, making the relation false elsewhere. In \(W\) build a strictly increasing sequence of length \(\kappa^+\). At each earlier stage the entire previous sequence belongs to \(H\) by Lemma 1. Its range is a chain there, so it has an upper bound, and there is a point strictly above that bound. The choices in \(W\) complete the recursion. Lemma 7 forbids the resulting sequence. In particular the proof never assumes that \(H\) and \(W\) have the same collection of chains.

**Failure of the Hausdorff maximal principle.** Choose in \(H\) a real classifier of \(E_0\). Strictly order two reals when their distinct class labels are strictly ordered lexicographically. A chain has at most one member of each class. A maximal chain would have exactly one, since a point of any missing class could be adjoined. This contradicts §3. Thus even existence of a maximal chain in each partial order fails. The familiar use of Zorn's lemma on the set of all chains would require that set to exist.

## 10. Further consequences

**Reflection.** Every \(a\in H\) belongs to some transitive \(K\in H\) elementary in \(H\), in the external sense of elementarity of two set structures. This works also with any fixed finite list of predicates on \(H\) belonging to \(M\). Start with the rooted transitive closure of \(a\). From a transitive \(K_n\in H\) take the set of all formula codes with finite tuples from \(K_n\). It belongs to \(H\) by finite-sequence coding. In \(M\) use satisfaction for the set structure \(H\) to request a witness for every true existential instance, using a default for the other instances. Section 8 gives a set in \(H\) of witnesses. Form \(K_{n+1}\) by adjoining it and taking transitive closure. The sequence can be chosen in \(W\) and belongs to \(H\) by Lemma 1. Its union is elementary by the Tarski-Vaught test. In particular the usual first-order Reflection scheme holds.

**Failure of the Boolean Prime Ideal Theorem.** We give a direct check that \(M\) has no free ultrafilter on \(\omega\). Use the countable-coordinate marginal on \(T^\omega\). It is translation invariant and satisfies the two-order section formula on its whole square by projecting both copies in ACQ §9.

Suppose \(\mathcal U\) is a free ultrafilter. For \(x=(x_m)\in T^\omega\) take its coordinatewise ultralimit \(\ell_x\in T\) and put
\[
  a_x(m)=\max\{k\le m:x_m\restriction k=\ell_x\restriction k\},
  \qquad
  A_y=\{x:\{m:a_x(m)\ge a_y(m)\}\in\mathcal U\}.
\]
Each \(a_x\) tends to infinity along \(\mathcal U\). For fixed \(y\), put \(q_m=\lfloor a_y(m)/2\rfloor\). For \(t\in T\), form a translate \(d^t\) whose \(m\)-th row places the first \(q_m\) bits of \(t\) in positions \(q_m,\ldots,2q_m-1\) and is zero elsewhere. The ultralimit of \(d^t\) is zero. If \(x,x+d^s+d^t\) both belong to \(A_y\), their common ultralimit forces them to agree through the first \(a_y(m)\) bits on a member of \(\mathcal U\). For \(s\ne t\) the inserted blocks differ there for \(\mathcal U\)-almost all \(m\), a contradiction. Thus the translates of \(A_y\) are pairwise disjoint and its mass is zero. But for every pair \(x,y\) either \(x\in A_y\) or \(y\in A_x\). The two-order formula makes both events null, which is impossible.

The Boolean algebra \(\mathcal P(\omega)/{\rm Fin}\) belongs to \(H\) by CPP, just as for \(T/E_0\). A prime ideal there would yield a free ultrafilter in \(M\) by pulling back its complementary filter. Thus \(H\) fails the Boolean Prime Ideal Theorem even in the formulation that every nontrivial Boolean algebra has a prime ideal.

**Scope.** The proof of Collection uses the symmetry extension and the supply of classifiers in ACQ. The size dichotomy uses the full label streams of an equality classifier. The proofs of autonomous completeness and finite-change transport are unnecessary here. The Hartogs ordinal of \(T\) computed in \(M\) is the height of \(H\), outside the structure. The proof of Zorn's lemma needs just the short-sequence closure and the obstruction to a long strict chain. A separate note gives a Cohen model for the separation from Choice.

**References.** *Autonomous completeness and real classifiers*, second research draft, 11 December 2026, §§1–9. V. Gitman, J. D. Hamkins and T. A. Johnstone discuss the difference between Replacement and Collection in *What is the theory ZFC without power set?*, arXiv:1110.2430. V. Gitman discusses the Zorn question in *Reflection principles in set theory without powersets*, 23 April 2025.
