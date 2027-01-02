# Exactly which shifts lift through the first repair?

**Exploratory sequel, 1 January 2027.** This note continues [The first missing word](CLOSED-CLASSES.md), using the notation of §§1–4 there. The arguments are new proposals for independent checking. They do not amend [X5](history/x5.tex). The point of working with one countable marked sequence is to test the map requirement in `x:diagram`.

## Result and limitations

Use the assumptions of X5. There is a countably closed transitive **set** model \(Y\) with all ambient reals and the full internal classifier conclusions including \(\mathrm{SCFA}(\mathrm{ZFC})\), and an increasing sequence \(I=(d_n:n<\omega)\in Y\) of its ordinals, such that, for every strictly increasing \(u:\omega\to\omega\),
\[
 \exists j:Y\longrightarrow Y\text{ elementary with }j(d_n)=d_{u(n)}
       \text{ for all }n
 \quad\Longleftrightarrow\quad
          \omega\setminus\operatorname{ran}(u)\text{ is finite}.
\]
For the positive cases the maps can be chosen with the identity and composition laws. They fix the lower parameters of the classifier. This supplies the finite diagrams and, separately, a countable object with all cofinite self-maps. The latter object fails already for the even-index map if all countable increasing maps are required.

In the unrestricted first repair of the preceding note the same equivalence holds with the extra requirement \(j(A)=A\), where
\[
         k=d_\omega,\qquad M^0=Z_\omega^0,\qquad
         A=\mathcal P(k)^{M^0}.
\]
The positive maps in that case extend to the repaired proper class for a suitable choice of the higher measure. The unqualified equivalence for the set \(Y\) uses a separate one-measure choice of the initial host. No general obstruction to other diagrams or to countably closed proper classes is asserted.

## 1. The lifts and their composition

Use \(M=Z_\omega=M^0[h]\), \(Q^0=M^0[I]\), and \(Q=M[I]=Q^0[h]\). In this note it is enough that \(e\) be an inaccessible in the image of the stage-zero ground, above \(k\) and the size of the old Prikry forcing, and still inaccessible after the two small forcings. Let \(Y\) be the symmetric interpretation over \(V_e^{Q^0}\) at \(h\). The rank and closure arguments of X5 only need regularity and the strong limit bound at this step. Thus \(Y\in Q\), \(V_e^{Q^0}\subseteq Y\subseteq V_e^Q\), the full classifier conclusions hold there and \(Y\) is countably closed in the ambient universe. In particular the ground \(A\), the old normal measure \(U_\omega^0\) and \(I\) are elements of \(Y\).

Given any strictly increasing \(u:\omega\to\omega\), send each finite-support term of \(M\) on \(a\) to the same function on \(u[a]\). This defines an elementary \(s_u:M\to M\), by the order pattern comparison. It fixes every stage-zero image and takes \(d_n\) to \(d_{u(n)}\). On old terms it gives the analogous self-map of \(M^0\). Both maps fix the appropriate measure at \(k\), and the first fixes \(h\). In particular \(s_u(A)=A\).

Write \(I_u=(d_{u(n)}:n<\omega)\). The eventual-membership proof in the preceding note shows that \(I_u\) is Prikry generic over \(M\), hence also for the dense old order, and is generic over \(M^0\) for the latter. The image of every condition passed through by \(I\) is passed through by \(I_u\), because each point and the tail predicate are carried together. Thus evaluating the images of names at \(I_u\) gives an elementary map
\[
                        M[I]\longrightarrow M[I_u].
\]
Indeed satisfaction with any finite tuple of names is forced by a condition in the source generic, and its image forces the same formula. The same holds on \(M^0[I]\) using old names, compatibly by density.

If \(u\) omits finitely many indices, \(M[I_u]=M[I]\) and \(M^0[I_u]=M^0[I]\). The skipped finite list of ordinals and its positions are ground objects. The lift thus restricts to an elementary self-map \(j_u\) of \(Y\), since the rank of names, the classifier system and \(h\) are fixed. For two such maps the composite agrees with the lift for the composite injection on ground elements and on \(I\). The latter follows by evaluating the fixed real code of the first injection on the second image of \(I\). Every element is a name valuation, so these identities give composition, and the identity injection gives the identity. In particular one can use this one \(Y\) for all finite objects with marks the initial finite lists. To make the finite diagrams functorial one must specify the padding of finite maps, as done below.


For \(u:n\to m\) increasing, pad by \(n+t\mapsto m+t\) for \(t<\omega\). This gives cofinite maps respecting identities and composition. This assertion concerns the category of **finite** ordinals only. Compatibility of arrows from finite objects into a countable object with all its indicated self-maps is an additional requirement and is not asserted.

In the unrestricted repair choose a higher measurable \(e\) and a normal measure on it in \(M^0\) both in the image from stage zero, and use the generated measure in \(Q\). The lifts fix this measure by its definition. At any length \(\beta\) of the higher iteration apply the lifted map to a term's function and leave its finite support in \(\beta\) unchanged. This is elementary by the product comparison in \(Q\), and commutes with all transition maps. On the symmetric ranks these maps therefore extend one another. Their union is elementary on \(D'_e\) by elementarity of the increasing ranks. It restricts to the map just constructed on \(Y\).

## 2. Infinite omissions and the old power set

Suppose \(u\) misses infinitely many positions. Then
\[
                            I\notin M[I_u].
\]
All actual reals belong to \(M\), so \(u\in M\). Otherwise some name in \(M\) evaluated at the generic determined by \(I_u\) would give \(I\). By the truth lemma a condition \((s,B)\) passed through by \(I\) forces this asserted recovery from the indicated subsequence. This is a statement about the full Prikry generic. The derived filter for the subsequence is defined from its points by the condition test. Choose a sufficiently large omitted index \(n\) beyond the stem with \(d_{n+1}\) a limit point of \(B\). Such choices exist because the club of limit points is measure one. Indeed on the non-limit points above the first point of \(B\), the supremum of the earlier points of \(B\) is regressive and each fixed value occurs on a bounded set. Replace \(d_n\) by a point of \(B\) strictly between \(d_n\) and \(d_{n+1}\). This new sequence is still generic by eventual membership, still passes through the same condition, and gives precisely the same subsequence. The name cannot recover both versions.

Here is the obstruction for an arbitrary elementary self-map of \(Y\). First observe a covering statement true in \(Y\):
\[
 \text{Every } w:\omega\to k\text{ is covered in range by a word }
                  v:\omega\to k\text{ read from }A,\ U_\omega^0,\ I.
\]
For precision, “read” means the following first-order test. A subset of \(k\) in \(A\) codes a table of rows indexed by \(n<\omega\), each with at most \(k\) entries, tagged by ordinals below \(k\). An entry gives a finite stem, a tail in \(U_\omega^0\) and a proposed value below \(k\). Select a passing entry in each row using the least successful index, and require that the resulting word equal \(v\). The code can store the individual tail membership bits, the stem lists and the values by disjoint tags and finite tuples from \(k\). Use ordinal pairing by increasing maximum, breaking ties lexicographically, iterated with an arity tag. This is absolute and takes values below \(k\) since \(k\) is a cardinal in \(M^0\). The bounds on this particular coding function remain true in every extension.

To prove the assertion take \(w\) in the full \(Q=Q^0[h]\). By ccc of the classifier, below a condition forcing the word bound each coordinate has a countable maximal antichain deciding it. Thus some \(v\in Q^0\) enumerates a countable superset of its range. The word \(v\) belongs to \(Y\) by rank. In \(M^0\), below a condition forcing the name for \(v\) to be such a word, take for each coordinate a maximal antichain of Prikry conditions deciding it. An antichain has size at most \(k\) there because conditions with the same stem are compatible. The table is therefore coded as stated, and it passes the first-order test in \(Y\). This proves covering for every \(w\) of \(Y\).


If \(j(d_n)=d_{u(n)}\), then \(j(I)=I_u\) and \(j(k)=k\) by cofinality of these sequences. If also \(j(A)=A\), the parameter \(U_\omega^0\) is fixed. Indeed it is the family of elements of \(A\) eventually containing the points of \(I\), and the subsequence gives the very same family. Elementarity thus gives the covering assertion with \(I_u\) in place of \(I\). Apply it to the actual \(I\) in \(Y\). The covering word is in \(M^0[I_u]\), by the absolute table test with old parameters. A real specifies for each \(d_n\) an index in this word. All reals are in \(M[I_u]\), so this recovers \(I\) in \(M[I_u]\), a contradiction. Fixing \(U_\omega^0\) instead of \(A\) would give the same obstruction, since \(A\) consists of the measured sets and their complements in \(k\).

## 3. A choice of ground where preservation is automatic

We explain how to obtain the unqualified set-model assertion. It suffices to use a single normal measure in the choice ground. In this variant a higher inaccessible replaces the higher measurable in forming \(Y\).

Work first in the CH choice model \(L_0\) of X5, before the final random array \(H\). Code an enumeration of its reals by \(R\subseteq\Omega\). Take a measurable \(d^\ast\) with normal measure \(U^\ast\), with enough inaccessibles below it to allow the classifier construction, its name data and the rank required for the presentations. For example take \(d^\ast\) a measurable limit of inaccessibles as in §2 of the preceding note. Take an inaccessible \(\rho>d^\ast\) with at least three further inaccessibles strictly between them. Use the transitive model
\[
                         K=L_\rho[R,U^\ast].
\]
Here \(L_\alpha[R,U]\) is the ordinary definability hierarchy with the intersections of the two predicates with each preceding level, starting empty. The measure predicate tests membership of an individual subset in a family. It does not adjoin the transitive closure of the original measure.

We record the elementary hierarchy facts needed here. Each level below \(\rho\) has size below \(\rho\). Definable subsets with parameters and the predicate restrictions give Separation and Replacement in the union by reflection to levels: for the finite list of subformulas close a level under bounds on witness stages, iterating countably often. Power Set follows by bounding the first appearances of all subsets of an individual set that occur, using the strong limit and regularity in the surrounding model. The least-definition wellorder at each successor, using formula codes and the earlier wellorder on finite parameter tuples, gives Choice. The other ZF axioms follow from transitivity, definability of the elementary set operations and the unbounded ordinal heights. Thus \(K\models\mathrm{ZFC}\). Both \(R\) and \(U^\ast\cap K\) are sets there by predicate Separation, the second using the internal power set of \(d^\ast\). The latter is a normal measure there. Every old inaccessible below \(\rho\) remains inaccessible there by downward absoluteness in choice models. The predicate \(R\) gives all the reals, the right \(\Omega\), and CH. With the two actual internal predicates, the internal hierarchy reproduces every level by absoluteness of satisfaction for a set. Thus \(K\) satisfies its corresponding constructibility assertion.

We will use the following rank fact, also in a later model. In a choice model satisfying \(V=L[R,U]\), if \(\sigma\) is inaccessible above the ranks of both predicate sets, then
\[
                          V_\sigma=L_\sigma[R,U].
\]
Indeed for \(x\in V_\sigma\) take a sufficiently high rank containing a witnessing segment of the hierarchy, and an elementary submodel of size less than \(\sigma\) containing that segment and the witnessing index, fixing the transitive closures of \(x,R,U\) pointwise on collapse. This is possible by inaccessibility. The collapse computes the hierarchy through the collapsed index by absoluteness. Its index is below \(\sigma\), so \(x\) occurs there. The reverse inclusion follows by ranks.

In \(K\) take such an inaccessible \(\sigma\) above \(d^\ast\) with two others strictly between them. Use a countably closed elementary hull of \(V_\sigma^K\) of size \(\Omega\) in **\(K\)** as in X5. Include \(R\), the internal measure, \(d^\ast\), the two upper inaccessibles and all the classifier data. The low data can be taken below \(d^\ast\): carry out the fixed classifier construction in the inaccessible rank there, with its bounded name families, using a lower inaccessible. All its set calculations are preserved in the encompassing model by rank. In the collapsed model \(Z^0\), write \(d,U^0\) for the images. We have \(Z^0\models V=L[R,U^0]\), by the rank fact and elementarity.


The \(\Omega\)-bit algebra in \(K\) is the one in \(L_0\). Both have every list of countable ordinals in \(L_0\), coded by reals, and use the same countable metric computations. Thus \(H\) is generic over \(K\) as well. The two random extensions have the same reals, since real names can be given by countable deciding antichains with their bit data. In particular \(K[H]\) has all ambient reals. The collapsed physical array and the transfer of closure in X5 now work using \(K\) in place of \(L_0\). Specifically the array bijection is chosen in \(K\), and the enumeration of \(Z=Z^0[h]\) in \(K[H]\) lets any ambient list from \(Z\) be coded by one real there. This avoids any assumption that \(K\) is closed under arbitrary lists from \(L_0\).

Make the first repair of the preceding note up to \(Q=M[I]\). Those steps use only the measure on \(d\). By elementarity \(M^0\models V=L[R,U_\omega^0]\). For \(e\) take the image at \(\omega\) of the larger upper inaccessible carried by the hull. Both upper inaccessibles survive the two forcings by their size bounds. The small forcing bound at an inaccessible \(\tau\) uses an order of size below \(\tau\). Each coordinate of a name for a shorter cofinal sequence has fewer than \(\tau\) possible values, and the nice names for subsets of each smaller ordinal number fewer than \(\tau\) by the strong limit. This proves the required preservation directly.

There is a fixed cut \(\lambda\) between \(k\) and \(e\) for every proposed shift map of \(Y\). Define it in \(Y\) as the least uncountable regular cardinal above \(k\) with no injection into the power set of any smaller ordinal. Indeed \(Y\) lies between the ground and the full extension below \(e\). Any witness to failure in \(M^0\) at such an ordinal persists there, and every inaccessible in \(M^0\) above \(k\) survives in \(Q\) by the same size bounds. Thus \(\lambda\) is precisely the least inaccessible above \(k\) of \(M^0\), and is inaccessible in \(Q\). In particular it is fixed as soon as \(k\) is. Also \(R\) is fixed. All countable ordinals are fixed by their real wellorder codes and \(\Omega=\omega_1^Y\) is fixed, so the subset \(R\) of \(\Omega\) is fixed.

## 4. Comparing the two measures at a common stage

In the situation of §3 let \(j:Y\to Y\) be elementary and \(j(I)=I_u\). Put
\[
       U_1=U_\omega^0,\quad U_2=j(U_1),\qquad
       C_i=L_\lambda[R,U_i]\quad (i=1,2).
\]
We prove \(j(A)=A\) directly. The comparison involves just two linear iterations of set models of the same height. It requires neither an iteration strategy nor any assertion about an arbitrary constructible predicate in a Chang model.

By the rank fact \(C_1=V_\lambda^{M^0}\). It is a model of ZFC with normal measure \(U_1\) on \(k\) and \(V=L[R,U_1]\). The pair \((C_2,U_2)\) is its image in \(Y\) and has the same assertions, with the corresponding predicate. The models are transitive sets, so these satisfaction statements are absolute. In particular
\[
                 A=\mathcal P(k)^{C_1},\qquad
              j(A)=\mathcal P(k)^{C_2}.
\]

For every \(\alpha<\lambda\), the finite-product iterate \(C_1^\alpha\) exists, is transitive of height \(\lambda\), and the whole system through these indices is available in \(Y\). Here are the checks.

* Well-foundedness follows from the old iterations of the preceding note. The finite products on functions of \(C_1\) use exactly the corresponding functions of \(M^0\) with range bounded in rank below \(\lambda\). As in §4 there, this is the initial rank at the moved \(\lambda\) in the continued ground iteration.
* These are also calculations inside \(M^0\) because all lengths here are below \(\lambda\). For a fixed rank bound \(\eta<\lambda\), the terms with values in \(V_\eta^{M^0}\) form a set of size below \(\lambda\) there, by inaccessibility and \(\alpha,k<\lambda\). The downward closure of this collection is included in the same collection after defaults. Thus all its collapsed elements have rank below \(\lambda\) there. Each function in a term has such a rank bound, and the constant terms embed the ordinal height \(\lambda\). The resulting height is exactly \(\lambda\).
* The system of the collapsed ranks, transition maps and measures indexed below \(\lambda\) is a set of rank below \(e\) in \(M^0\), hence in \(Y\). This includes the description by the term quotients as needed. Applying \(j\) gives the corresponding system of length \(\lambda\) for \(C_2\). All assertions here can be expressed about sets with their satisfaction relations. The second system tests every ordinal below \(\lambda\), including indices outside the pointwise image of \(j\).


Work in the choice model \(Q\), which contains both systems, and let \(f_i(\alpha)\) be the critical point at stage \(\alpha\) of system \(i\). These are strictly increasing continuous functions from \(\lambda\) to itself. Take a common fixed point \(\delta<\lambda\) of uncountable cofinality in \(Q\). For example choose an increasing continuous sequence of length \(\omega_1^Q\) below \(\lambda\), at successors exceeding both images of the last point. By regularity its supremum is below \(\lambda\), and by continuity that supremum works. The two ranges \(f_i[\delta]\) are clubs in \(\delta\), with unbounded intersection by alternating choices and countable suprema in \(Q\).

At stage \(\delta\) each model is \(L_\lambda[R,W_i]\), with \(W_i\) its current normal measure on \(\delta\). This follows by elementarity of constructibility, the fixed height, fixation of \(R\), and absoluteness of the hierarchy. For any subset \(b\) of \(\delta\) common to the two models,
\[
 b\in W_i\quad\Longleftrightarrow\quad
     f_i(\alpha)\in b \text{ for all sufficiently large }\alpha<\delta .
\]
Indeed a term comes from an earlier stage, and subsequent seeds read membership in its successive images of the measure as in §3 of the preceding note. Failure gives eventual exclusion. The unbounded intersection proves that the two predicates agree on every common subset of \(\delta\). On all other common arguments they are both false. Induction on \(\gamma\le\lambda\) now gives
\[
                    L_\gamma[R,W_1]=L_\gamma[R,W_2].
\]
At a successor the preceding domains agree and have identical restricted predicates. The definable subsets are therefore identical. Limits are immediate.

In each iteration the power set of the **original** \(k\) is unchanged. At the first step no subset is lost by intersecting the image with \(k\), and no subset is gained by the internal set-quotient calculation of X5. All later steps fix this low power set. Thus equality at stage \(\delta\) implies
\[
                      \mathcal P(k)^{C_1}
                     =\mathcal P(k)^{C_2}.
\]
This proves \(j(A)=A\) without assuming it in advance, and §2 gives the unqualified equivalence.

## Checks and remaining scope

The singularity of \(k\) after the repair is used only with the actual forcing extension and its ground sets. The normal measures used in §4 are measures **in their indicated models**. The comparison never intersects two externally countably incomplete measures. Its unbounded-intersection calculation takes place at an ordinal of uncountable cofinality in the full extension. The comparison would require more justification if the initial heights differed or the two constructibility descriptions had additional moving predicates. Neither generalization enters.

The cofinite lifts alone do not solve `x:diagram`. In particular the padding of finite maps gives no extension to arbitrary countable maps. The negative direction rules out the proposed countable object with precisely these marks for the one-measure variant. No conclusion is drawn about different marks, different models, or a comparison for just the downward event tests. The proof uses only the earlier project arguments identified above and direct calculations in this note. It has not undergone independent review.
