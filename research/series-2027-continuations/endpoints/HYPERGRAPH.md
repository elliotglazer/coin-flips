# Null reflection need not imply spreadability on arbitrary positions

Research draft H0, 1 January 2027.

## H1. Statement and mechanism

Relative to ZFC there is a model of
$\mathsf{ZF}+\mathsf{DC}_{<\Theta}$ with an autonomously complete fair Fubini measure on the real positions, and with the following additional objects.

* There is a set $A$ and a position set $S=A\times\omega$, with a given identification $S\times\omega\cong S$.
* There is a board law $\eta$ on the full power set of $\Omega=2^S$ with bias zero. It takes intermediate values. A sample almost surely has precisely one occupied position in each integer row, with distinct first coordinates.
* There is a prognostic on $\Omega$ in the sense of Paper II, Definition 1.1, whose trial law is $\eta$. Its null events are exactly the $\eta$-null events. An event and its even-row copy each have probability $1/2$ but are incomparable.

Here $T=2^\omega$, and $\Theta$ is the least nonzero ordinal which is not the image of $T$. In particular this refutes the implication from (v) to (i) in the unrestricted setting of Paper II, Theorem 1.5. It also refutes (v) implying (iii), even though the restriction to the trial-null ideal is trivial. The position set is new. No assertion follows here about this implication on $S=T$ or for every pair being comparable.

The additional structure on $A$ is a bit $\chi(D)$ for every countably infinite subset $D$ of $A$, unchanged by finite modifications. We use the following family of tests of a board $x$:
\[
 L(x)=\{a\in A:(\exists n)\ x(a,n)=1\},\qquad
 W_C(x)=\chi(C\cup L(x))\quad(C\subseteq A\text{ at most countable}),
\]
where $\chi$ is extended by zero off its domain. The union of two observed sets of packets is the observed set after interleaving. Hence fixing a board in one half simply enlarges $C$ by the set it observes, or gives the constant zero test. This is the section argument. The role of the construction is to ensure that $W_\varnothing$ is a fair bit independent of its even-row copy while every allowed position permutation preserves $L(x)$ almost surely.

Write $[D]^\omega$ for the countably infinite subsets, $[D]^{\le\omega}$ for the at most countable subsets and $=^*$ for finite symmetric difference. All probabilities on boards below have full power-set domain in the model in which they are used.

## H2. Starting system and three further forcings

We use the choice ground and first forcing of Paper IV, Theorem 2.1. In the notation of that construction write $P$ for the complete ccc Boolean algebra, $\Gamma$ for its automorphism group and $\mathcal F$ for its normal filter. Set
\[
  \kappa=(2^{\aleph_0})^V,\qquad \delta=(\kappa^+)^V,\qquad
  W=V[G],\qquad M\subset W
\]
where $M$ is the first symmetric model. We use these precise properties.

1. The filter admits intersections of at most $\kappa$ members and every Boolean has a supporting subgroup.
2. $W$ satisfies Choice. $M$ contains every real of $W$ and is closed in $W$ under sequences of length at most $\kappa$ of its members.
3. In $M$ one has $\Theta=h(T)=\delta$, the continuum partition principle, and a fair Fubini measure $\mu$ on $2^T$ with autonomous completeness. The continuum partition principle says that every equivalence relation on $T$ is the equality relation of values of a map from $T$ to $T$. This gives an injection of the quotient into $T$ without choosing representatives.

Take a ground regular $\rho>\delta$ larger than $|P|$ and above a forced bound on the size of $V_{\delta+\omega}^W$. The ccc preserves regularity. One may obtain a bound by taking all possible values of a name for this cardinal and then taking a larger regular cardinal. Small will mean admitting an injection into $\kappa$.

In $W$ force with the product of the following three orders, with stronger conditions extending the prescribed data.
\[
 Q_0=(\operatorname{Fn}_{<\rho}(\rho\times\rho,2))^V,\qquad
 Q_1=(\operatorname{Fn}_{<\rho}(\rho,\rho))^W,\qquad
 Q_2=\{(D,h):D\in[\rho]^{\le\kappa},\
        h:[D]^\omega\longrightarrow 2,\ 
        h\text{ constant modulo }=^*,\ h\in M\}.
\]
In the last order extension requires literal restriction on every old countably infinite subset. The size bound on $D$ is in $W$. Each such $D$ with a short enumeration belongs to $M$, and $M$ and $W$ have the same countable subsets of $D$ by short-sequence closure. In particular $Q_2$ is the interpretation of a $\Gamma$-invariant $P$-name. For example form by the first-stage symmetric semantics the internal set in $M$ defined by these conditions on $\rho,\kappa$. Its interpretation has the displayed meaning since all the needed short enumerations are present. Its invariant name can use the usual successive internal power-set names and the Boolean values of the defining formula.

Two conditions of $Q_2$ whose colorings agree on their common domain admit a common extension. If an edge on one side is almost equal to an edge on the other, their intersection is a countably infinite subset of the common domain and has their same class. On the union domain prescribe the common value on every class already represented and zero on all other classes. This is a table in $M$. The same union rule for an increasing chain of tables of length at most $\kappa$ gives a bound in $Q_2$. The chain belongs to $M$ by closure and its union domain is small in $W$. A countably infinite subset of the union need not occur at an earlier stage. This is the reason for filling the unrepresented classes.

Let $L=W[H]$ be the full product extension. The product of the first two orders adds no sequences of length below $\rho$ of elements of any fixed $W$-set, as in PACKETS §5. Briefly, commute $Q_0$ with $P$ over $V$. The ground $Q_0$ adds no short sequences by closure and preserves the ccc of $P$. After $Q_0$ a $P$-name for a short ordinal sequence admits a short list of countable deciding antichains with ordinal labels. This list was already in $V$. Thus $Q_0$ adds no short ordinal sequences over $W$. Choice codes the entries from any fixed $W$-set. The $W$-version of $Q_1$ remains the full indicated partial-function order after $Q_0$ and is still closed under descending sequences of length below $\rho$. The product may be read as an iteration by deciding a name for the next condition on a stronger part. In particular $Q_2$ remains closed under chains of length at most $\kappa$ after these two forcings, since no such sequence of its elements has been added. Consequently $L$ adds no sequences of length at most $\kappa$ of elements of any fixed $W$-set over $W$. This last assertion suffices. We do **not** assume that $Q_2$ preserves all subsets of $T$ in the full extension.

The first order adds raw sets $x_\alpha\subseteq\rho$ by reading its rows, and the second adds a function $c:\rho\to\rho$. Density makes the raw sets distinct and every fiber of $c$ nonempty. The third adds by union a coloring $h$ on all of $[\rho]^\omega$ constant modulo $=^*$. Indeed every small set of ordinals in $L$ comes from $W$ and can be included in a condition domain by the same extension rule. Use the packets
\[
      a_i=\{x_\alpha:c(\alpha)=i\},\quad A=\{a_i:i<\rho\},\quad
      \chi(\{a_i:i\in D\})=h(D)\qquad(D\in[\rho]^\omega).
\]
The indexing and these formulas are initially in $L$. The packets are nonempty disjoint sets of pure sets.

## H3. The symmetric extension

Use the completion of $P*\dot Q$ in $V$ with $Q=Q_0\times Q_1\times Q_2$. As in PACKETS §6, use a dense presentation
\[
                 (p,u,\dot d,\dot v).
\]
Here $p\in P^+$, $u$ is a ground condition of $Q_0$, and $\dot d,\dot v$ are $P$-names forced to belong to $Q_1,Q_2$ respectively. These names may be coded by Boolean values modulo equality one, and order on named parts is forced on the stronger first component. The ground part can be decided by strengthening. Use defaults off the part on which a name has the appropriate type.

Use these actions, with $\gamma$ applied first in a triple $(\gamma,\pi,\sigma)$.

* $\gamma\in\Gamma$ acts on $p$ and on the names in the last two components.
* $\pi$ is a ground permutation of $\rho$. It relabels the rows of $u$ and the arguments of $\dot d$ in tandem.
* $\sigma$ is any $P$-name forced to be a permutation of $\rho$. Postcompose $\dot d$ by $\sigma$ and relabel the vertices of $\dot v$ by $\sigma$. Thus a prescribed bit on $D'$ becomes the same bit on $\sigma[D']$.

In $W$ every permutation of $\rho$ preserves the last order in this sense. On the domain of any given condition its restriction belongs to $M$, by enumerating the domain and the images by short sequences of ordinals. The renamed table thus belongs to $M$, and likewise with the inverse. So these are automorphisms of the iteration and act on the completion. Raw and vertex actions commute, and $\gamma$ conjugates the vertex action by acting on its name.

Use the normal filter generated by the subgroups
\[
 \gamma\in U,\qquad \pi\restriction C=\mathrm{id},\qquad
  1_P\Vdash\sigma\restriction F=\mathrm{id},                     \tag{1}
\]
where $U\in\mathcal F$ and $C,F$ are small ground subsets of $\rho$. These subgroups admit common refinements for ground families of size at most $\kappa$. For conjugation by a named permutation $\tau$, protect all possible values of $\tau(i)$ for each $i\in F$, and shrink $U$ to fix all their Boolean coefficients. The ccc makes the collection for each $i$ countable. The conjugate by $\tau^{-1}$ then has vertex component $\tau^{-1}\sigma(\gamma\tau)$ fixing $F$ with value one. Other conjugations just use the first normal filter and ground relabeling of $C$.

Let $N$ be the interpretations of hereditarily symmetric names. We use the symmetric interpretation proof of ZF in Paper IV and PACKETS §6. In brief, Boolean values for the restricted quantifiers use a set of names witnessing each needed join, by choosing least ranks in the ground. Formula values are equivariant by induction. Separation intersects coefficients with these values, the internal power set lists all symmetric restrictions on a given domain, and Collection closes sets of witnesses under a common supporting subgroup. This applies instance by instance in the choice ground. Thus the construction gives relative consistency without a transitive set model hypothesis.

Every hereditarily symmetric first-stage name lifts, so $M\subseteq N$. The names for $x_\alpha$ and $a_i$ have supports protecting the raw address $\alpha$ and the vertex $i$, respectively. In the packet name list the raw sets with coefficients for $c(\alpha)=i$. For an invariant name for $A$, close the list of packet names under the whole group with top coefficient. Mixed images still name packets, since the action at a given first generic renames each vertex and moves both uses of each raw address together.

Also $\chi$ is internal. To see this, take the invariant domain of hereditarily symmetric names for subsets of $A$ from the power-set construction, and list each such name $X$ with the ordinary unrestricted forcing value of
\[
   (\exists D\in[\rho]^\omega)\ 
       \big(X=\{a_i:i\in D\}\ \land\ h(D)=1\big).
\]
This gives an invariant name for the edges of color one. The action on a coefficient sends the displayed predicate to the one with the transformed $X$, by changing the variable $D$ via the same vertex permutation on the packet indices and the prescribed colors. The raw action changes neither correspondence. Restrict to internally countably infinite sets and assign zero to all others.

If $X\in N$, every sequence in $L$ of length at most $\kappa$ of members of $X$ belongs to $N$. In $L$ select names from the ground domain of a hereditarily symmetric name for $X$ evaluating to the terms. This sequence of labels belongs to $W$ by H2. Read its entries by countable $P$-antichains and ground labels, with empty defaults if necessary. All antichain Booleans and all possible labels have common support by (1). Mix on those lifted Boolean pieces and assemble the sequence. This proves the assertion and shows in particular that $N$ sees all countably infinite subsets of $A$ from $L$. It gives dependent choice through $\kappa$ by performing the recursion in $L$, since every initial segment and the final sequence are in $N$. Small subsets of $A$ in $L$ are small in $N$ using the same enumerations.

## H4. Descent in the presence of the extra coloring

We prove
\[
                         V_{\delta+\omega}^{N}=V_{\delta+\omega}^{M}. \tag{2}
\]
It suffices by rank induction to descend any $x\in N$ with $x\subseteq Y\in V_{\delta+\omega}^{M}$. Give $x$ an iteration name with support (1) and $Y$ a first-stage hereditarily symmetric name. Work at the actual first generic $G$. In $W$ the iteration name gives a $Q$-name $\dot x_G$. Precisely as in PACKETS §7, at each Boolean coefficient use the join of the second parts of dense-presentation conditions below it with first part in $G$. This evaluation commutes with the second-stage actions and is equivariant as a name construction under $\Gamma$.

Put
\[
       d_*=c\restriction C,\qquad B=F\cup c[C],\qquad
       v_*=(B,h\restriction[B]^\omega).
\]
All three parameters are in $W$. The first two are short data. After fixing $B\in W$, a condition in $H$ has vertex domain including $B$ by density, so the last table is a restriction of one in $M$ and lies in $M$. Likewise $d_*\in M$ by first-stage closure.

Here is the compatibility observation used twice below. Suppose $r,s\in Q$ both extend $d_*,v_*$ in their last two components and their first components agree wherever both prescribe a bit on $C\times\rho$. A symmetry fixing $\dot x_G$ moves $r$ to a condition compatible with $s$.

1. Displace the raw addresses of $r$ outside $C$ off those of $s$ by one ground permutation fixing $C$. Include both the rows of the first component and the arguments of the second. Every set of fewer than $\rho$ addresses in $W$ is covered by a ground set of size below $\rho$, using an enumeration, countably many possible values per entry, and regularity. Swap a ground cover outside $C$ with a fresh disjoint ground set of the same size.
2. In $W$ move the vertex domain of the last component of $r$ outside $B$ off that of $s$ by a permutation fixing $B$. It suffices to displace these small domains. The two last tables now agree on the intersection, so H2 gives compatibility. Off $C$ there is no conflict between any raw color assignments, and on $C$ they agree since the permutation fixes $c[C]$.

The second permutation can be named with top value for fixing $F$, using the identity elsewhere. Thus these moves together are the specialization of (1) with first automorphism the identity. In particular they preserve any decision about $\check y\in\dot x_G$ with $y\in W$.

First we show $x\in W$. It would be incorrect to infer this just from the short closure of $Q_2$, or to fix the entire protected raw rows by one condition. For each $y\in Y$ define in $W$ the set $O_y$ of restrictions $u\restriction(C\times\rho)$ arising from some $(u,d,v)\in Q$ extending $d_*,v_*$ in its last two parts and forcing $\check y\in\dot x_G$. For the actual product generic,
\[
                         y\in x\quad\Longleftrightarrow\quad
                         H_0\cap O_y\ne\varnothing .
\]
The forward implication uses an actual deciding condition strengthened within $H$ to include both restrictions. If the other decision holds, such an actual deciding condition for nonmembership contradicts any witness to the right side by the compatibility observation. Its protected raw part would be compatible with the purported one. Consequently $x\in W[H_0]$. But $|Y|^W<\rho$ and $Q_0$ adds no such subsets over $W$, proving $x\in W$.

Now take an actual condition $r=(u,d,v)\in H$ forcing $\dot x_G=\check x$, strengthened to include $d_*,v_*$. The restriction
\[
                       r_*=(u\restriction(C\times\rho),d_*,v_*)
\]
already decides each $\check y\in\dot x_G$ in agreement with $x$, by applying the compatibility observation to any alleged contrary extension and $r$. Its first component is ground and its other two components are in $M$. Thus $r_*$ has a hereditarily symmetric first-stage name. For each entry $\dot y$ of the first-stage name for $Y$ intersect its coefficient with the $P$-Boolean of the assertion, evaluated in the first extension,
\[
     r_*[G]\text{ is a condition of }Q
     \quad\text{and}\quad
     r_*[G]\Vdash_Q \check{\dot y[G]}\in\dot x_G .
\]
Here $r_*[G]$ means evaluation of the chosen first-stage name. This operation is equivariant, so the subname is supported by a common refinement of $U$ and the first-stage supports of $Y$ and $r_*$. At the actual $G$ it evaluates to $x$. This proves descent.

Equation (2) preserves the reals, all their quotients used in the continuum partition principle, all functions relevant to $\Theta=h(T)=\delta$, and all boards, probabilities and events on the real positions. Autonomous completeness is also preserved, since the union in that assertion can be indexed by the set of pairs of a null event and its given support. Every ordinal below $\delta$ has a ground injection into $\kappa$, so the asserted instances of dependent choice follow from H3.

## H5. Tables on fresh boards

In $N$ use $S=A\times\omega$. For an injection $e:\omega\to A$ put
\[
       x_e(a,n)=\mathbf 1_{\{a=e(n)\}} .
\]
For a small $F\subset A$ say that $e$ is fresh over $F$ if its range misses $F$. There are such injections outside any given small set. In $L$ the cardinality of $A$ exceeds $\kappa$ since a short enumeration of $\rho$ could not have been added over $W$, and H3 brings the fresh sequence into $N$. Use the index set and table
\[
 I_F=([F]^{\le\omega}/{=^*})\times([\omega]^\omega/{=^*}),
 \qquad t_F(e)([C],[J])=\chi(C\cup e[J]) .                           \tag{3}
\]
Both coordinates are taken modulo finite modifications. The second requires an infinite representative. The first allows the empty class. Since $F$ embeds in $\kappa$ and $\kappa$ in $T$, a single real can code a countable list in $F$ with an extra blank symbol and an infinite subset of $\omega$. With defaults this gives a surjection $T\to I_F$. By the continuum partition principle $I_F$ embeds in $T$.

**Realization.** Every $t\in 2^{I_F}$ in $N$ is $t_F(e)$ for an $e$ fresh even over any specified larger small set. Here and below tables are internal. To prove this, in $L$ enumerate $F$ without repetition by an ordinal $\lambda\le\kappa$, using the corresponding packet indices. The index list belongs to $W$ by H2 and to $M$ by first-stage short closure. The packet list belongs to $N$ by H3. The table transported to the analogous domain $I_\lambda$ belongs to $M$ by (2), since its rank is below $\delta+\omega$. Transport back to the set $B\subset\rho$ of packet indices using the index list in $M$. Thus the desired table on the ordinal labels belongs to $M$. The indices to avoid form a small set in $W$ too.

Now work in $W$. Given any last-order condition, first enlarge its domain $D$ to contain $B$. Choose a sequence $b$ of distinct vertices outside $D$ and the prescribed forbidden set. This sequence is in $M$. Extend the condition to $D\cup b[\omega]$. Any edge with only finitely many of the new vertices gets its old color on deleting them. For an edge with infinitely many new vertices, read the prescribed table at its intersection with $B$ and at the set of integers coding its new vertices. Ignore the other old vertices for this assignment. This is an $M$-table and is constant under finite changes. The extension establishes the desired dense assertion in $W$ for the fixed transported table and fixed forbidden set. Its witness in the generic, interpreted as a sequence of packets, belongs to $N$ by H3. This proves realization.

**Determination.** Say $F$ is admissible for an event $E$ if, for injections fresh over $F$, equality of tables implies agreement about $x_e\in E$. Every event has an admissible small set. To prove it take a support $(U,C_0,F_0)$ of a name for $E$ as in (1), put $B=F_0\cup c[C_0]$, and let $F$ be the corresponding set of packets. Two actual injections $e,e'$ fresh over $F$ give two sequences of distinct ordinals in $W$. If their boards gave opposite answers, choose a single condition in the actual $H$ forcing both answers over $W$, using the packet names at those ordinal indices. Strengthen it there to include the raw color assignment on $C_0$ and to include in its vertex domain $D$ the set $B$ and both sequences of vertices.

In $W$ take a permutation of $\rho$ fixing $B$, sending the first sequence to the second in order, and sending every remaining element of $D$ outside $D$. Such a partial bijection extends to a permutation as both complements have cardinality $\rho$ in $W$. Move the raw addresses off themselves outside $C_0$ as in H4. The two vertex domains now overlap exactly in $B$ and the second sequence. The tables agree there if $t_F(e)=t_F(e')$. Edges involving only finitely many sequence vertices reduce to the old table on $B$, and the others use exactly (3). Thus the transformed condition is compatible with the original one. It forces the first answer about the second board since the action fixes the event name, a contradiction. This argument is about forcing names, without any claim that permutations of pure sets induce automorphisms of the universe.

Inside $N$ define the trace
\[
 R_{F,E}=\{t_F(e):e\text{ fresh over }F,\ x_e\in E\}.
\]
For admissible $F$ this exactly decides membership on fresh boards. For small $F'\supseteq F$ the natural inclusion $I_F\hookrightarrow I_{F'}$ gives $t_F$ by restriction, so $F'$ is admissible and $R_{F',E}$ is the full inverse image of $R_{F,E}$ by realization. With an admissible base in common, taking traces preserves complements, unions and disjointness.

**Position permutations.** Every internal permutation $f$ of $S$ has a small exceptional $F\subset A$ and a single $\theta\in\operatorname{Sym}(\omega)$ such that
\[
                      f(a,n)=(a,\theta(n))\qquad(a\notin F).          \tag{4}
\]
Use a support of the graph as in the preceding proof. On any finite tuple of packets and integers all finite transpositions of vertex labels outside $B$ preserve graph membership. Indeed the argument with a common deciding condition works with that transposition and the same raw displacement. The transported last table agrees on the overlap since the preimage of every countably infinite edge differs by at most finitely many vertices. If an input at a fresh packet had output at a protected packet, moving the input would contradict injectivity. If its output were at a different fresh packet, moving that output alone would contradict functionality. Transposing the input packet with another fresh one shows that the output integer does not depend on that packet. Apply the same argument to the inverse graph to get bijectivity of the integer map. It can be read at one fresh packet in $N$. This proves (4).

## H6. A full-domain board law

For every set $I$ admitting an injection into $T$, write $\mu_I$ for the marginal of $\mu$ obtained by reading those positions. It is independent of the injection. Indeed the section identity for $\mu$ gives invariance under injections $T\to T$ with complement equipotent to $T$, and composing with such an injection gives the same for all injections by Cantor–Bernstein. Two placements of $I$ can first be moved into a common half, where the matching bijection extends to a permutation since both complements contain the other half. For disjoint $I_0,I_1$ whose union embeds into $T$, the marginal on their union satisfies both iterated section identities with these two marginals. Place them in separate halves and apply the section identity on $T$. A single coordinate is fair by translation invariance of $\mu$.

In $N$ put
\[
                         \eta(E)=\mu_{I_F}(R_{F,E})                    \tag{5}
\]
for any admissible small $F$. Enlargement does not change this value by H5 and marginal consistency. Any two bases have a common enlargement. This defines a function on the entire power set by unique values. For a given sequence of disjoint events take a common small base by countable choice of bases with witnessing enumerations, followed by union. Countable additivity and normalization now follow by taking traces. The event of being some $x_e$ fresh over any given small set has measure one by its full trace. Thus the bias is zero.

For a permutation $f$ take a base also containing the exception set in (4). Then $x_e\circ f=x_{e\circ\theta}$ on the fresh boards, since all protected rows map within the protected part as well. This sends a table to its reindexing by $([C],[J])\mapsto([C],[\theta[J]])$. The marginal is invariant under this permutation. Hence $\eta$ is invariant under every position permutation.

For clarity we verify the section identity for arbitrary events. Use even and odd integer rows for the interleaving, and write $E^x=\{y:x\oplus y\in E\}$. Fix a small admissible $F$ for $E$. Fix $x=x_e$ fresh over $F$ and put $F'=F\cup e[\omega]$. For $y=x_g$ fresh over $F'$, the interleaving is the board of the interleaved injection. Its table is the union of two disjointly indexed tables. Specifically the following two maps are a bijection from the disjoint sum onto $I_F$:
\[
 \begin{array}{lll}
 I_F &\longrightarrow I_F,&([C],[K])\longmapsto([C],[2K]),\\
 I_{F'} &\longrightarrow I_F,&
 ([C\cup e[K]],[J])\longmapsto([C],[2K\cup(2J+1)]).
 \end{array}                                                        \tag{6}
\]
In the second line $K$ may be finite or empty and $J$ is infinite. Here $2K=\{2k:k\in K\}$, and likewise for $2J+1$. An edge with finitely many odd vertices belongs to the first part, all others to the second. Taking classes forgets precisely the finite changes in these descriptions. The entries read by (6) are $t_F(e)$ and $t_{F'}(g)$, respectively, by (3).

It follows that $F'$ is admissible for $E^{x_e}$. Its trace is the full slice of $R_{F,E}$ at $t_F(e)$ on the first part, transported by the second map of (6). This uses realization for every table on $F'$. The second image in (6) is fixed independently of $e$, so the inner mass is just a function $b(t_F(e))$, where $b$ is the $\mu$-marginal of the corresponding slice on that fixed image. For every rational $q$ the event $\{x:\eta(E^x)>q\}$ has admissible base $F$ with trace $\{t:b(t)>q\}$. Thus the integral of $x\mapsto\eta(E^x)$ is computed by integrating $b$ against the first marginal in (6), by (5) applied to rational levels. The disjoint section identity for the real-position measure gives
\[
                            \int\eta(E^x)\,d\eta(x)=\eta(E).
\]
Swapping even and odd rows gives the other identity. Therefore $\eta$ is a board law.

## H7. The prognostic

For $C\in[A]^{\le\omega}$ use the tests $W_C$ from H1. With a base containing $C$, on fresh boards $W_C$ is the single coordinate $([C],[\omega])$ of the table. Consequently it has mean $1/2$. Use
\[
 \mathcal W=\{1\}\cup\{W_C,1-W_C:C\in[A]^{\le\omega}\},\qquad
 E\preceq D\quad\Longleftrightarrow\quad
 (\forall w\in\mathcal W)\ \int_E w\,d\eta\le\int_D w\,d\eta .            \tag{7}
\]
This is a preorder. Nontriviality, positivity and cancellation follow from the ordinary and weighted masses. Permutation invariance follows from H6 and $L(x\circ f)=L(x)$ almost surely for each $f$, by (4) on fresh boards. Its null events are exactly the $\eta$-null events by the constant weight and boundedness. Thus weak independence follows from independence of the two blocks under $\eta$.

For conglomerability suppose $E_y\preceq D_y$ for every $y$. If $L(y)$ is at most countable then $W_C(x\oplus y)=W_{C\cup L(y)}(x)$. Otherwise $W_C(x\oplus y)$ is identically zero in $x$. The complementary weights give respectively the complementary test or the constant one. The required inner inequality therefore holds for each fixed $y$ and each test, including the constant test. Integrating and using the section identity proves (7) for $E,D$. This verifies all six axioms.

Take the even-row injection $j$. For any event $E$ and any $C$, use an admissible base for $E$ containing $C$. The test $W_C$ on a full fresh board reads $([C],[\omega])$, whereas $j^*E$ uses only the first part of (6). In fact the even projection of the fresh injection reads exactly the corresponding restricted table. Thus
\[
       \int_{j^*E} W_C\,d\eta=\int_{j^*E}(1-W_C)\,d\eta
                          =\tfrac12\eta(E).
\]
The same is true for every balanced injection by permutation invariance. Hence balanced comparisons are exactly numerical comparisons by $\eta$, identifying the trial law directly.

Finally let $U=\{x:W_\varnothing(x)=1\}$. It and $j^*U$ have ordinary probability $1/2$. For the weight $W_\varnothing$ their respective masses are $1/2$ and $1/4$, while for the complementary weight they are $0$ and $1/4$. This is the claimed incomparability. The same calculation for the events $\{W_C=1\}$ and $\{W_{C'}=1\}$ gives incomparability whenever $C\ne^* C'$. Indeed these are different coordinates in a common table. Fixing a countable list of distinct packets indexed by the finite binary strings and taking the sets of prefixes along each branch yields a family indexed by $T$ of pairwise incomparable events of the same positive mass. On the trial-null ideal there is just one equivalence class.

## Source dependencies and scope

* Paper II, Definition 1.1, Theorems 1.3 and 1.5. D2 ten-file source manifest SHA-256 13d6b7c0d30562cec73a3c2e959446df527c8f0b15e11a80e74c795a44131fe2.
* Paper IV, Theorem 2.1, the initial forcing conventions and the subsection on the symmetric model and its probability. Source model.tex SHA-256 af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a. The ordinary forcing inputs are identified there and in its INVENTORY.md, B2a–B2e.
* PACKETS.md SHA-256 b9eabf13bbaadc52e4dbeb207591543f18ed309bfee511498cd18c664a1ecbea, §§5–8. The raw labels, vertex labels, first-stage group, old-set descent for sets already in $W$, and short-sequence closure are adapted from that argument. The extra coloring requires the preliminary $Q_0$ factor in H4. The full first-stage continuum partition principle is used for (3).

The counterexample uses arbitrary position sets and a bias-zero board law on the new positions. The fair law with autonomous completeness is on the real positions. No transfer of that property to $S$ is used. The argument does not give a total nonspreadable order.
