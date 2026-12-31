# Verification of the Borel classification

[Index](INDEX.md) · [Scope](../PROJECT.md) · [TeX](../borel-prognostics.tex) · [External inputs](SOURCES.md) · [Findings](../FINDINGS.md) · [Checks](COMPUTATIONS.md) · [History](../RESEARCH.md)

The references below are to the 21-page text identified in PROJECT.md. The numbers in parentheses are line ranges in that TeX file. A proof in the manuscript can be used at the next step only with the hypotheses checked here. The specialized external input in the manuscript is Borel compression at N3. S1 in the [source ledger](SOURCES.md) gives a published form with the needed hypotheses. The [direct orbit argument](ORBIT.md) supplies a second, internal proof of this precise application.

| Conclusion | Supporting steps |
|---|---|
| Title, abstract and Theorem 1.2 (33–51, 117–129) | C2, R3, R4. The nontrivial case with weak independence gives one bias, including either endpoint. |
| Theorem 1.3 (131–158) | C2 gives one direction. F1–F2, N1–N3, L1–L3 and M1–M5 give the comparison used in R1–R3 for the other direction. |
| Corollaries 8.4, 8.5, 8.7–8.9 | R3–R6. The assertion about arbitrary countable additivity in 8.8 has an extra hypothesis. |
| Examples and limitations in §9 | X1–X4. Free ultrafilters are assumed only in the examples that use them. |

## Getting numerical facts without choosing a sequence of codes

<a name="c1"></a>

### C1. Coded probability calculus (66–74, 137–142, 239–295)

A code for a sequence includes the sequence. If all that is known is that each set in a given sequence admits some code, this argument does not concatenate them. A single real codes all the specified data in any one countable construction. Coordinate maps act by substitution on cylinders. A section at a given point is a substitution with that real as a parameter.

**Inner model.** For a real $c$, use the relativized constructible hierarchy, retaining $c$ as a predicate at each definability step. Here is the background justification in ZF. The levels are transitive by induction, include the smaller levels as elements at subsequent stages and exhaust the ordinals. Every element becomes definable at some successor step from a formula and a finite tuple of earlier elements. Ordering first by stage, then by formula and then lexicographically by the earlier well-orders of tuples of the specified length gives a canonical well-order on each level extending the previous ones. The predicate on the natural numbers recovers $c$ in the hierarchy. For a finite list of formulas closed under subformulas, start at any sufficiently large level. Bound the first stages of witnesses for each existential subformula on all tuples from that level, using ambient Replacement on the least ordinals. Repeating this through $\omega$ and taking the union reflects the list by the witness criterion. This gives Separation and Replacement by definability at a reflecting level containing the parameters and domain. For Power Set bound the first stages of the constructible subsets of the given set by ambient Power Set and Replacement, then collect them by definability. Pairing, Union and Infinity follow from the levels, Extensionality and Foundation from transitivity. The canonical well-order construction is absolute inside the class by the same recursion on set structures, giving Choice there. This supplies $L[c]$ even when the ambient universe lacks countable choice.

**Absolute certificates.** Truth of membership in a coded Borel set can be certified by a real labelling its countably many nodes, with witnesses for true union nodes. Use the least successful child when one is needed. Local consistency and the root requirement are arithmetic. Coding integer witnesses at finite stages gives a tree whose branches certify nonemptiness. Conversely the well-founded recursion fixes the truth value on every node. A rank in the inner model excludes any branch in the universe, and an inner branch remains a branch. Apply this also to differences for inclusion. This argument transfers identities of interpreted codes. It never asserts that the inner and outer universes have the same reals.

**Cylinder law.** In a ZFC model the mass of a prefix $s$ is $p^{\#1(s)}(1-p)^{\#0(s)}$, with empty products equal to one. Child weights sum to the parent weight. Finite common refinement gives a probability on the clopen algebra. For clarity, take the infimum of sums of countably many covering clopen weights. Near-optimal covers with errors $\epsilon 2^{-j-1}$ give countable subadditivity in the inner model. A clopen set has its assigned mass, since a clopen cover of it has a finite subcover by the binary tree argument. Splitting covers along a clopen set proves the outer-measure cutting equality for that set. The sets having this equality are closed under complement and finite unions by successive cuts. For a disjoint sequence of such sets, successive cuts give a lower bound by every finite sum of the inside pieces plus the piece off the entire union. Subadditivity gives the opposite bound and measurability of the union. Disjointification yields the Borel law and countable additivity. Clopen covers give open outer approximations and complementation gives closed inner approximations. This construction works for any consistent binary-tree weights, as also used in N3.

Equality of probabilities on cylinders gives equality on all Borel sets. In detail, the equalizer contains the whole space and is closed under differences of nested members and disjoint countable unions. In the least such class containing cylinders, intersection with each cylinder preserves membership, by testing that property on the generating cylinders and using these closures. Testing a second time gives intersection with every member. It follows that the least class is a sigma algebra. Thus arbitrary injective coordinate selections preserve the law, including selections that omit only finitely many coordinates. The same check on rectangles gives independence of disjoint coordinate families. For the integral over the second coordinate of a section mass, the rectangle identity extends by the same closure argument. Increasing bounded nonnegative functions have integrals increasing to the integral of the limit, since for any lower simple function and any factor $0<t<1$ the approximants eventually dominate $t$ times the simple function pointwise on its positive cells. Continuity from below on these finitely many cells and $t\uparrow1$ suffice. This justifies the passage through disjoint unions.

The open and closed certificates in lines 258–266 work together in any larger model with the parameters. Open masses are suprema of the increasing finite clopen masses and the inclusions just checked are absolute. In particular codes that agree in the universe can be compared in a common inner model. Simple dyadic approximations give the same integral in every such model.

**Uniformity.** In lines 268–288 the bad assertion is existential over reals with a coanalytic matrix. A rational strict separation permits a closed lower or open upper certificate for the actual value on the correct side of the separating rational. A real witness gives a well-founded tree of failed tests on integers, hence an ordinal bound on its rank. A tree with no branch on a well-ordered alphabet is well-founded, since a set of nodes with no terminal member under extension would give a branch by taking the least available proper extension successively. For the rank bound, put both finite witness approximations and partial assignments of decreasing ordinals to the tested nodes on a second tree. A branch in the universe precludes an inner rank on this second tree. The inner model therefore already has a witness. This is the instance of absoluteness used here.

There is also a direct construction avoiding that last transfer. For a joint code on bits and parameters, seek the section probability of the intersection of a **finite list** of coded sets at once. For basic rectangles it is a cylinder weight times a parameter indicator. Replace a complemented entry by subtracting the value with its child from the value with that entry removed. For a union entry take the supremum of the finite initial union values, computed by inclusion and exclusion with the remaining entries. Each recursive call replaces one code node by finitely many nodes of strictly smaller rank or deletes it. The formal sum of powers $\omega^{\mathrm{rank}}$ in nonincreasing order decreases strictly. The countably many calls are indexed by finite lists of node addresses. For rational cuts all these finite arithmetic operations, countable suprema and limits have explicit Borel codes. Countable additivity in a model containing the particular parameters proves the value identity. Thus one joint code works also for new parameters. The same procedure applies to every kernel in §§3, 6 and 8.

<a name="c2"></a>

### C2. Frequency tests and the converse direction (297–334)

For the centered sum only a quadruple at one index or two pairs survives. The six orders for a pair of pairs give the bound $n+6\binom n2\le 3n^2$. Dividing by $(n\epsilon)^4$ bounds the deviation probability. The union after a cutoff has mass at most the tail of this convergent series. Use positive rational tolerances with the indicated codes. In particular $\beta_p(B_D)={\bf1}_D(p)$ on every specified infinite subsequence, also at $0,1$.

Positivity and cancellation hold numerically, permutation invariance holds eventwise, and the formula for integrating sections in C1 transfers all section comparisons at a fixed bias. These properties survive intersections of relations, including the empty intersection. If $P$ consists of one bias, the mass of the intersection in (WI) is the product of the two masses. No integration over $P$, or measurability of $P$, is used.

<a name="c3"></a>

### C3. Prescribing a subevent profile (335–360)

The first differing ternary digit in the displayed encoding dominates the remaining tail. At an interior bias every singleton has mass bounded by $\max(p,1-p)^n$ for all $n$, so the distribution restricted to $C$ has no jump under that encoding. C1 gives the joint kernel. For $0<a(p)<\beta_p(C)$, the cut defining $q(p)$ is nonempty and its infimum is Borel by testing for a rational below a proposed bound. Continuity and monotonicity give equality at the cut even if the distribution has flat intervals. Apply the zero convention first when both bounds agree. Substitution of the empirical limit produces one set for all interior biases, and excludes both constant sequences. Endpoint masses will be handled separately.

## Passing from sections to a null ideal

<a name="f1"></a>

### F1. Finite operations (363–389)

A null event can be added to any event by adding only its difference from that event. Cancellation gives nullity of the difference between nested equivalent sets. For finite pasting the critical case is $A\preceq B$, $C\preceq D$, with $A\cap C=B\cap D=\varnothing$. Add $C\setminus B$ to the first comparison and $B\setminus C$ to the second. Transitivity then permits adding $B\cap C$ to **both endpoints**, as this set meets neither endpoint. This proves the union comparison without cross-disjointness. Induction gives all finite partitions used below.

<a name="f2"></a>

### F2. Coordinate copies (391–435)

For variable coordinates enumerated by $t$, map $t(n)$ to $2n$ and the unused coordinates into the odds. This is a permutation if the complement is infinite and assigned onto the odds. For an arbitrary injection one needs the extra hypothesis (S) of §5. In the preorder pulled back by a co-infinite $j$, both $j$ and $j\circ t$ have infinite complements, so a permutation relates the lifts. For (P6) use the set $j[2\mathbb N]$ together with infinite padding outside the range of $j$. Its complement contains $j[2\mathbb N+1]$. In each section the variable positions used form a co-infinite copy of the original even section. The same assignment fixes both odd parameters. This proves (S) for the induced order only. Global (S) is proved later at M5.

<a name="n1"></a>

### N1. Closure with (S), Proposition 5.1 (437–496)

Disjointifying gives numbered null pieces $B_b$. On the space of rows, the event $K$ of at least one hit has the same order value as its restriction $K_i$ to each of three tracks by (S). F1 makes $K\setminus K_i$ null and hence $G=\bigcap_i K_i$ equivalent to $K$. For a point of $G$ at most two tracks are unique maxima for either of the two ranks. On the complement $L_i$ of these winning cases within $G$, fixing all other tracks bounds both the first hit time and its piece number by finite maxima from those tracks. Ties satisfy these same bounds. Thus each such section lies in a **finite** union of lifted $B_b$ and is null, including the empty section when a competing hit is absent. F2 and (P6) give nullity of $L_i$. Their union is $G$. A single row copy is contained in $K$ and is equivalent by (S) to the desired union. No earlier closure under countable unions of order-null events has been used.

<a name="n2"></a>

### N2. Compression defect, Lemma 5.2 (498–578)

On the invariant subspace $X$ the map has range in $X$, so extension by the identity remains injective. Split by the first implementing finite permutation in the fixed enumeration. Images of the cells under these permutations are Borel with a specified sequence of codes. Thus the defect $C$ and the branch index $d$ are coded.

Use six tracks now. A hit is a row in $C$. The first rank is the first hit time. The second takes a maximum of $d$ over the rows through the **global** last first hit. For a nonwinning track $i$ and fixed competitors that bound is exactly the largest first hit among its competitors, $A_0$. The competitors consequently bound all the chosen branch indices on track $i$ by a fixed $B_0$. The tuples of length $A_0+1$ in that finite range define finitely many disjoint pieces in this section, each moved by one permutation. Injectivity gives disjoint images, and the first $A_0+1$ image rows miss $C$. The target event $Q_i$ allows no hit at all or a strictly later first hit. It is defined globally before using (P6), regardless of the different finite bounds for different sections. Since $Q_i\setminus G\subset K\setminus K_i$ and $Q_i\cap G\subseteq R_i$, the result is $L_i\preceq R_i$.

Partition $G$ by the exact set of winning tracks. At most two win. Track symmetry identifies all pieces of each fixed size. $R_0$ uses one singleton and five pairs. Its relative complement contains five singletons and ten pairs plus the zero-winner piece. Form two disjoint groups each with the same pattern as $R_0$. Both are equivalent to $R_0$ by F1. Each lies below $L_0\preceq R_0$, so cancelling the first group shows its complement in $L_0$ is null. The second group lies in that complement and is equivalent to $L_0$. This works if some or all pieces are empty. The six translates of $L_0$ cover $G$, giving nullity of $C$ by the one-row test. This calculation does not divide an inequality in a preorder by an integer.

<a name="n3"></a>

### N3. Exchangeability and the compression theorem, Theorem 5.3 (581–642)

For a universally null $E$ use the saturation by the countable group of finite permutations. The saturation $X$ is universally null by the **numerical** coded countable-union rule. If $X$ is empty there is nothing to do. In $L[c]$ an invariant probability on $X$ extends by zero and is exchangeable. To check the mixture step, for each fixed word of length $k$ choose ordered distinct indices among $n\ge k$ uniformly. Exchangeability identifies its probability with the expected sampling-without-replacement frequency. Using independent uniform indices instead changes this value by at most $\binom{k}{2}/n$, by conditioning on no collision. This is uniform in the realized number of ones and holds also for zero counts.

Here is a direct compactness justification inside $L[c]$. Encode $S_n/n$ in binary, using terminating digits at dyadic points below one and all ones at one. Successively pass to subsequences for the countably many prefix weights in $[0,1]$, using nested closed intervals, and take a diagonal subsequence. Limiting weights satisfy the tree equations in C1. Push the resulting law down by binary summation. Continuous functions of the sum are uniformly approximable by functions of a finite prefix, so their integrals converge. This gives a limit law $\lambda$ without having to choose interval boundaries of zero mass. The cylinder probabilities are precisely the integrals of $p^a(1-p)^{k-a}$ against $\lambda$. By C1 the mixture is a probability and agreement on cylinders suffices. Applying it to $X$ gives zero for a probability supported there, a contradiction.

Apply [S1](SOURCES.md) to the Borel graph on $X$ joining distinct members of each orbit, inside the model. Obtain a Borel injection with a defect meeting each orbit. Transfer only the countable partition into implementing permutations, containment and disjointness of their images, and the equation that translates of the defect cover $X$. Each is an equality or inclusion of interpreted codes, so C1 applies. The preorder itself need not be in $L[c]$. In the universe apply N2 to the defect and N1 to its countably many translates. This is precisely the use of the two historical obligations B1 and B2. For an independent check, [ORBIT.md](ORBIT.md) constructs the requisite compression directly from nullity of the saturation, so the finite-orbit method can replace the mixture and published compression steps together.

<a name="l1"></a>

### L1. Sparse events and limits, Lemmas 6.1–6.2 (643–690)

For an infinite co-infinite support enumerate it increasingly and fill the unused coordinates with zeros. Taking the preimage under this filling gives a coded event whose lift is the original one. The numerical laws agree. Apply N3 to the induced preorder from F2. To compare two limits, first require that the union of their infinite supports be co-infinite. Their joint failure is sparse and universally null by C2. Join the even and odd supports through the residues zero and one modulo four, using three such comparisons. Equal half limits give the full limit by counting the two types of positions. For a fixed further support $S$, use an infinite subset of the evens whose union with $S$ is co-infinite. The intersection case and the splitting case of lines 685–688 exhaust the possibilities. All exceptional unions here are finite.

<a name="l2"></a>

### L2. Localization, Lemmas 6.3–6.4 (692–766)

Work at one $0<p<1$ in a model containing $p$ and the event code. Take open covers of mass at most $2^{-j-1}$. Use the disjoint minimal prefix cylinders of each open set, grouping repeated strings by length without multiplicities. The sum over lengths is bounded by the sum of cover masses. A covered point has unbounded hit lengths since every prefix of that point has positive probability. The covers, containment and the bounds transfer by C1.

When deleting a prefix of length $n$, each retained word has at least one compatible initial word of probability at least $\min(p,1-p)^n$. Distinct retained words give disjoint cylinders. Thus the two tail cutoffs in lines 714–720 exist, using e.g. $\epsilon_k=2^{-k-1}$ and least eligible integers. Their two ranges of prefix lengths partition a tail. Unboundedly many hits give infinitely many block hits in one family, since each range is finite. Summability makes either limsup null. Splitting the block indices by parity gives four supports with infinite complements.

Intersect each covering event with the requirement of subsequence limit $p$ on its own support. At $p$ it is null by construction, at other biases by C2. L1 brings this conclusion back to the desired slice of the full limit. At $p=0$ the all-zero sequence is absent. The first one then lies on one of two halves. On each half the requirement of limit zero and some one is universally null. The case $p=1$ interchanges the digits. This avoids using a positive lower cylinder bound at an endpoint.

<a name="l3"></a>

### L3. From fixed sections to Theorem 6.5 (768–822)

Use the joint kernel of C1 to form a single Borel event $Z$ of odd sequences with a defined limit and positive mass of the even section at that limit. Under any $\beta_p$ the odd limit is $p$ almost surely. The nonnegative kernel integrates to zero. Hence $Z$ is universally null and its odd lift is order-null by L1. Intersect $E$ with the good event of equal defined half limits and odd sequence outside $Z$. Every even section is empty or is order-null by L2 at the particular odd limit. This is a universal assertion about the sections and requires no simultaneous choice of their covers. By (P6) the intersection is null. Its discarded part is null by L1 and F1. The same conclusion applies to the convergence events in Corollary 6.6 by the coded laws.

## Simultaneous comparison

Theorem 7.1 (826–835) assumes only positivity, cancellation, permutation invariance and absorption of the universally null events. In this section L3 is a source of that last hypothesis when the original order is a section preorder. In particular the proof of 7.1 uses neither global spreadability nor a new instance of (P6).

<a name="m1"></a>

### M1. A single matching, Lemma 7.2 (837–940)

Take the finite family of generators with their inverses as coded Borel maps, with a fixed ordering of words. Restrict to edges crossing the labelled parts. For fixed $i$, simplicity, endpoints and the first word realizing a given vertex sequence are finite tests. Encode each candidate path by its finite word and vertex codes. Each conflicting candidate lies in a finite ball about one of its vertices and can be enumerated by finite words from those vertices. Hence the least prefix distinguishing each candidate from its distinct conflicting neighbors is Borel. The length together with that prefix is a countable color. Same-color paths are disjoint.

Within a stage revisit each color infinitely often and flip exactly its currently augmenting paths. Every flip adds two previously unmatched endpoints while retaining all matched vertices. For a given edge each flip using it consumes a new endpoint in the finite ball of radius $2i+1$. The edge therefore stabilizes. On a finite path all incident edges eventually stabilize. An augmenting path of the allowed length in the limit would still have been augmenting at a sufficiently late visit of its color. Starting with the empty matching, stage $i$ thus has no augmenting path through length $2i-1$. The eventual-membership operation for edges inside a stage, and the liminf across stages, are given by prescribed countable unions and intersections. The latter is a matching even at vertices that change infinitely often. Neither the stage choices nor any of these codes depend on a measure.

Fix a single eligible invariant probability. Splitting matched edges by their first generator gives disjoint domains and images of equal total mass. Thus both unmatched sides have mass $u_i$. For a fixed substep and word, evaluation at any path position is a composition of measure-preserving injections on the set of starts. Each path has at most $i+1$ positions on either side. Distinct substeps of the stage consume disjoint starts in the original unmatched set, because no matched vertex becomes unmatched. The measure of vertices on either side whose partner changes between stages is at most $(i+1)u_i$ by coded subadditivity.

In the directed alternating search, every matching neighbor of a reached left vertex already occurred as its predecessor, except that an unmatched start has no such neighbor. This proves $B_j=N(A_j)$. For $j\le i-1$, reaching an unmatched vertex of $B_j$ would contradict the path bound, so the next left mass is $u_i+\mu(B_j)$. Apply the same calculation with directions and parts reversed. At $k=\lfloor(i-1)/2\rfloor$, $i\ge1$, the forward left set at radius $2k$ and the backward left set at radius $2k+1$ cannot meet. Concatenation and deletion of directed cycles would give an augmenting path of length at most $4k+1\le2i-1$. One of those two left sets has mass at most $m/2$. In the forward case use $\mu(B_j)\le\mu(A_{j+1})\le\mu(A_k)$ for $j<k$. In the backward case the corresponding odd sets are contained in the small backward set. In either direction there are $k$ applications of growth, giving

$$
 u_i\le m(1+c)^{-k},\qquad
 \mu(\text{missed on either specified side})\le
 u_i+\sum_{j\ge i}(j+1)u_j .
$$

The bound for $k=0$ is trivial. The tail tends to zero, since each exponent occurs only twice. A vertex matched at stage $i$ and never changed thereafter is covered by the liminf. This proves the stated estimate on its complement. The very same Borel missed sets have measure zero for every eligible measure. There is no intersection of conull sets indexed by biases. This supplies the simultaneous part of historical obligation B3.

<a name="m2"></a>

### M2. Uniform expansion, Lemma 7.3 (941–977)

Use reduced words to identify the coordinates with the free group on two generators. All calculations may be made in $L[c,p]$ at one interior bias. The centered products on the subsets of any finite coordinate set form an orthonormal basis there by independence and the dimension count. The empty product is the constant. Finite-coordinate functions are dense by the clopen approximation of C1, first for indicators and then for simple functions. On the nonempty products, translation acts freely. If some power of a translation fixes one group point the power is the identity, and a nonempty cyclically reduced word has nonempty powers. Conjugating to such a word proves torsion-freeness. Each orbit of these products therefore carries the regular representation.

Orient toward a fixed end of the four-regular tree. For the quadratic form of adjacency on finitely supported vectors, put $u$ at the parent and $v$ at the child in the inequality of line 964. Each vertex receives $3/\sqrt3+\sqrt3=2\sqrt3$ times its squared modulus. This bounds the absolute quadratic form. For a symmetric real operator a bound by $K$ on unit vectors gives the same bound on the bilinear form at unit vectors by polarization at $x+y$ and $x-y$. Density gives the operator bound. Dividing by four gives $\rho=\sqrt3/2$ on mean-zero functions.

The averaging operator preserves the constant and the integral. The mean-zero summand of an indicator has squared norm $u(1-u)$. Cauchy–Schwarz on the support of the twentieth iterate gives the stated fraction when $u>0$. The exponent is forty in the **squared** norm. With $(3/4)^{20}\le1/256$, the denominator is at most $17/256<1/8$ for $u\le1/16$. For $u\ge1/16$ monotonicity gives at least $256/271>15/16$. The zero case is immediate. The words of length at most twenty give a fixed symmetric finite set with identity, independent of $p,Y$. C1 transfers the measure inequality.

<a name="m3"></a>

### M3. Bisection and two translates, Lemmas 7.4–7.5 (979–1065)

The adjacent-pair involution fixes a set of mass at most $(p^2+(1-p)^2)^n$ for every $n$, hence zero at each interior bias. Its two-point orbits admit the lexicographic selector. Record the two membership bits at the representative and the two at its mate. C3 halves each of these sixteen cells at **all** interior biases. Taking the selected half and the mates of the rest gives one point per orbit. Each cell contributes half its total orbit mass in each of the two events. This proves the required three identities on both sides of the partition, with one involution and one pair of sets.

With $T=\{1,\sigma\}$ and $Q$ from M2, the family $TQ\cup QT$ is symmetric. Use the product of the original probability with the uniform probability on the two labels. Sending $(x,i)$ to $(wx,1-i)$ preserves that probability. The opposite part $C$ and its translate cover up to a null set. The two intersections with $QY$ have total mass at least $\mu(QY)$ and each can be placed in the neighbor set by one of the two translates. Their images may overlap, giving the factor $1/2$. If $\mu(QY)\ge8u$ the result is at least $4u$. Otherwise M2 gives $\mu(QY)\ge15/16$ and intersecting directly with $C$ gives at least $m_p-1/16>m_p/2$. Scaling both sides by the label weight preserves both alternatives with $c=1$ in M1.

The single matching leaves coded remainders null at every interior bias. Both omit the constant sequences by hypothesis, so the endpoint masses also vanish. Partition the source of the matching by the first of the finitely many maps implementing its edge. Forget the labels. Each side remains individually disjoint, which is exactly what F1 needs even if the two original events overlap. Null absorption completes Lemma 7.5.

<a name="m4"></a>

### M4. Equality and domination, Proposition 7.6 and Theorem 7.1 (1067–1095, 1114–1133)

Equality at $0$ and $1$ permits removing the identical constant atoms first. For a fixed half $R_i$ of M3, pad the two restrictions by the common disjoint $R_{1-i}$. Their mass is $(1+\beta_p(E))/2$ at interior biases and two translates cover the moved points. Apply M3, cancel the padding and paste the two comparisons by F1. The omitted fixed points within the reduced events are universally null. Only now restore the original common endpoint atoms.

For domination C3 cuts the desired interior profile out of $F$. Add exactly the constants belonging to $E$. The endpoint inequalities guarantee their membership in $F$. Equality of profiles and monotonicity now prove domination. No auxiliary order on an enlarged sample space was assumed.

<a name="m5"></a>

### M5. Global spreadability and closure, Lemma 7.7 and Theorem 7.8 (1097–1112, 1135–1144)

For a section preorder use L3 in M4. Every injection preserves the numerical profiles by C1, so the order identifies an event with any such pullback. Apply N1 **now** to the original order. This proves coded countable closure without circular use of global (S).

## Recovering the order

<a name="r1"></a>

### R1. The positivity set, Lemma 8.1 (1150–1182)

For $S_A=\{p:\beta_p(A)>0\}$, the kernel in C1 gives a code. Take fixed disjoint rows carrying the same code of $A$. M5 gives order-nullity of their union if $A$ is null. At any particular bias the probability of missing the first $n$ rows is $(1-\beta_p(A))^n$. Thus the union has the profile of $B_{S_A}$, so M4 identifies them. Conversely the profile of $A$ lies below that of $B_{S_A}$. These two steps give the stated equivalence of nullity.

<a name="r2"></a>

### R2. Comparing by a frequency event, Lemma 8.2 (1184–1224)

Let $D=\{p:e(p)>f(p)\}$ for the two mass profiles. Given $E\preceq F$, require the odd half to belong to $B_D$ and impose respectively $E,F$ on the even half. Each pair of sections is either the given comparison or a pair of empty events. Hence (P6) compares $A,B$ with profiles $e{\bf1}_D,f{\bf1}_D$. C3 finds $C\subseteq A$ realizing the latter profile. At either endpoint that target is zero, because a strict drop between endpoint indicators ends at zero. By M4, $C$ is equivalent to $B$, so $A\preceq C\subseteq A$ and F1 gives nullity of $A\setminus C$. Its numerical profile is $(e-f)_+$. Apply R1. Conversely if $B_D$ is null, remove it from both original events. This preserves both order values by F1 and erases precisely the offending biases in the numerical comparison by C2. Apply M4.

<a name="r3"></a>

### R3. The inverse parameter, Lemma 8.3, Theorem 1.3 and Corollary 8.4 (1226–1293)

Define $P$ by nonnullity of singleton tests in the original relation. If $B_D$ is null, inclusion excludes each point of $D$ from $P$. Conversely, when $D$ misses $P$, make the two half limits exist, agree and belong to $D$. Each fixed odd section is empty or one null singleton-frequency event. By (P6) the whole event is null. C2 gives it the same profile as $B_D$, so apply M4. This uses one code depending on $D$. There is no Borel test for an arbitrary $P$ assumed here and no use of uncountable additivity.

R2 now identifies the order with the unanimous relation for $P$, proving the forward direction of Theorem 1.3. C2 proves the inverse in the other direction, even for $P=\varnothing$. Inclusion is reversed. Indeed a point $q\in Q\setminus P$ gives a comparison of $B_{\{q\}}$ to the empty set valid for $P$ and false for $Q$. The full interval therefore gives the minimum relation and exactly the universally null ideal. R1–R3 close historical obligation B4.

<a name="r4"></a>

### R4. Selection, Theorem 1.2 and 8.5–8.7 (1295–1371)

Two distinct members $p,q$ make the corresponding singleton tests incomparable by C2. The lifted tests on the even and odd halves are separately nonnull, yet their intersection has mass zero at every bias because both limits would have to equal that bias. This violates (WI). For an empty set of biases all events are null and all comparisons hold. A singleton gives a total relation satisfying (WI) by C2. Thus either totality or (WI) gives **at most** one bias, and (P1) gives exactly one. The limit test for that bias is conull. Conversely the represented law is a prognostic and has all finite independence identities for disjoint coordinate families by C1. Bias uniqueness also follows from X4 on finite rectangles.

<a name="r5"></a>

### R5. Countable additivity, Corollary 8.8 (1373–1390)

Given a sequence of individually codable events, countable choice for sets of reals supplies a code for each from the corresponding nonempty set of possible codes. Their coded union is a code for the ordinary union and C1 now proves the disjoint sum formula for arbitrary such sequences. The proof only uses this as a sufficient assumption for this corollary. It establishes no exact equivalence between a choice principle and additivity.

<a name="r6"></a>

### R6. Invariant quotient and rational tests, Corollary 8.9 (1392–1437)

Use C1 to approximate an invariant event $E$ in symmetric-difference mass by a finite-coordinate $A$ within $\epsilon$, for a single bias. For example truncate an outer open approximation to a sufficiently large finite clopen union. A finite permutation moves its support to a disjoint one. Both $A$ and its translate then approximate $E$, so their intersection differs from $E$ in mass by at most $2\epsilon$. Its mass is $\beta_p(A)^2$. Consequently $|\beta_p(E)-\beta_p(E)^2|\le4\epsilon$. This is a separate proof of the zero-one conclusion and requires no sequence of chosen approximants in the universe.

For each $p\in P$ the zero-one values respect finite Boolean operations, and equality of two such values is precisely nullity of the symmetric difference at that $p$. C1 ensures that the image is relatively Borel. The tests $B_D$ are invariant under finite permutations and realize all traces by C2. This gives the quotient, which has two elements exactly for singleton $P$ among nonempty $P$. For two distinct points choose a rational strictly between them. The even lower cut and odd upper cut have null intersection at every bias yet are separately nonnull. Thus the countably many rational tests suffice under the other axioms.

## Boundary examples

<a name="x1"></a>

### X1. Failure on a smaller algebra (§§9.1–9.2, 1438–1472)

R3–R4 show that intersecting distinct prognostics yields a nontrivial section preorder failing (WI). The distinct singleton orders are incomparable and there is no least prognostic. A nonempty finite-coordinate event has a positive-mass cylinder at every interior bias. Two nonempty events on disjoint finite supports are jointly realizable. Thus finitary (WI) survives arbitrary nonempty interior sets of biases. Sections and permutations remain finite-coordinate, so the restriction to that algebra inherits the other axioms. The comparisons of a head and a tail at $1/4$ and $3/4$ go in opposite directions. This example is genuinely nontotal.

<a name="x2"></a>

### X2. Mixtures (§2, 162–182 and §9.3, 1474–1494)

For the equal mixture of the two constant laws, the two sections in lines 1482–1485 each have probability $1/2$ and the whole events have probabilities $1,1/2$. For the equal mixture at $1/4$ and $3/4$ the sections still tie but the agreement event has probability $1/16+9/16=5/8$. Thus neither exchangeability nor the latter mixture's small-event property implies (P6). The largest prefix mass of that mixture is at most $(3/4)^n$, enough to partition below any strict gap, and the bound excludes atoms by cutting a positive event into strictly smaller pieces. The single interior law has the analogous bound. For a constant law, test the empty set against the whole space and use the cell containing the atom to see the small-event property fail.

<a name="x3"></a>

### X3. The ultrafilter examples (§§9.4–9.5, 1496–1584)

Assume a free ultrafilter on the natural numbers. Order by membership of the comparison index sets at distinct interior biases. Finite intersections and upward closure give transitivity, and decisions of complementary index sets give totality. Cancellation holds at each index, and the null index set of the product of independent events is the union of their null index sets. Primality for finite unions proves (WI). A coded orbit bijection splits by its first implementing finite permutation. The images are disjoint and uniformly coded. Apply numerical coded additivity at each bias.

No singleton-frequency event is nonnull because its bias occurs at most once. But equality of the two empirical limits holds with mass one at every index while each section is empty or a null singleton-frequency event. This directly refutes (P6). The tests at the enumerated biases also show failure of coded countable closure. None of these arguments infers existence of a free ultrafilter from ZF.

For the sharper finite-agreement example, choose an interior transcendental real, for example by successively taking the first closed rational subinterval of positive length, of length below $2^{-n}$, inside the preceding interval and missing the roots of the next nonzero integer polynomial. There are only finitely many such roots at each step. Use a fixed enumeration to take distinct rationals converging to the limit. The difference of two finite-event masses is an integer polynomial. A zero at that limit forces the polynomial to vanish identically. All other signs are eventually stable, and the ultrafilter contains all cofinite sets. This proves agreement on the entire finite algebra. R4's singleton test still precludes any Bernoulli representation on the Borel algebra.

<a name="x4"></a>

### X4. Finite cuts, closure and the infinitesimal example (§2, 184–207 and 1580–1606)

For a proposed real product representation, padding by whole spaces puts $p^m$ and $(1-p)^n$ in the same finite experiment. At an interior bias division by the **negative** logarithm of $p$ gives $m/n\ge\log(1-p)/\log p$. This rational upper cut determines its positive threshold $h$ and $t^h+t=1$ has one solution in $(0,1)$ by strict increase and continuity. Endpoint parameters are detected by comparisons to the empty event. This is a uniqueness argument conditional on a real product representation.

The parameter set on which a given finite comparison holds is closed by polynomial continuity. Hence testing a set and its closure gives identical finite comparisons, whereas an omitted irrational is detected by its singleton-frequency event. Finally the ordered-field cylinder weights at $1/2+\epsilon$ sum to one and refine consistently. For each fixed standard positive $n$, the difference $(1/2+\epsilon)^{n+1}-(1/2-\epsilon)^n$ has constant term $-2^{-(n+1)}$ and an infinitesimal remainder. A real interior $p>1/2$ instead gives $p(p/(1-p))^n>1$ eventually as the ratio of the two probabilities. A real bias of one fails already at the first comparison with tails. No Borel extension of the ordered-field assignment is needed.
