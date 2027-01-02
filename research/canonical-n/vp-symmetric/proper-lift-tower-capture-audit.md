# Audit of the separate stationary towers and real capture

29 December 2026. I checked [Separate stationary towers and one final random array](separate-stationary-towers-and-one-random-array.md), §§1–5, and the hull variant in [Indiscernibles and the separate towers](indiscernibles-and-the-separate-towers.md), §§1–3. This audit addresses the tower and capture mechanism, independently of how the indiscernibles are supplied and of the classifier inputs.

**Verdict.** The capture mechanism works. Two details should be made explicit.

1. Use semiproperness on the club of **countable** traces on \(V_{\zeta+1}\). The unrestricted large-hull assertion for a predense family in the full tower is not the statement needed here. A proof for the countable tower is below.
2. The assertion in the indiscernibles note that the trace on \(V_{\zeta+1}\) contains the relevant club function should be changed. The **large hull** contains that function. Its trace is closed under it. A function on all finite tuples of \(V_{\zeta+1}\) generally has too high a rank to belong to the trace. Functions on \(V_\zeta\) with values in \(V_\zeta\) used for lifting are a different matter.

One can perform all proper-cut quotients inside \(P_*=V_\Omega^P\), a transitive ZFC model. This avoids any need for an intermediate model theorem over a proper fragment of set theory. No compatibility of generics for two different stationary towers is used.

## 1. The countable semiproperness fact

The reference is [Larson, Six lectures on the stationary tower](https://paulblarson.github.io/toronto_tower.pdf#page=7), especially Definition 3.1, Lemma 3.5, Theorem 3.10, Exercise 3.13 and the proof of Lemma 5.1. For clarity here is a direct proof of the single-family version using the strength characterization of Woodinness. It also specifies the ranks involved in the argument.

Let \(\gamma\) be Woodin, \(\beta<\gamma\), and \(D\) predense in the countable stationary tower \(Q_{<\gamma}\). Use countably infinite subsets of infinite supports, and freely enlarge a support to contain \(\omega\). Conditions are stationary sets, ordered by projection, and catching \(d\) means \(d\) belongs to the model and its support trace belongs to \(d\).

**Claim.** There is a measurable \(\beta<\zeta<\gamma\) such that club many countable \(A\prec V_{\zeta+1}\) containing \(D_0=D\cap V_\zeta\) have a countable elementary extension \(W\prec V_{\zeta+1}\) satisfying
\[
 A\subseteq W,\qquad W\cap V_\zeta
       \text{ rank-end-extends } A\cap V_\zeta,\qquad
 (\exists d\in W\cap D_0)\ W\cap\bigcup d\in d.                \tag{1}
\]
Here rank-end-extension means no new elements below the least rank segment containing \(A\cap V_\zeta\). The argument actually witnesses the required extension from every countable trace in a suitable club. Countability of the ground traces is essential to this formulation.

Choose \(\zeta<\gamma\) which is \(<\gamma\)-strong for a tagged predicate coding \(D\) and a singleton marker for \(\beta\), by [Dimopoulos, Proposition 3.2](https://arxiv.org/pdf/1711.02962#page=4). The marker ensures \(\zeta>\beta\). Otherwise strength past \(\beta+\omega\) with image of the critical point above that length would move the marker. Take the usual extender embeddings, so their restrictions to sets are sets. The critical point is measurable.

If the claim fails at \(\zeta\), the set \(a\) of bad elementary traces containing \(D_0\) is stationary on \(V_{\zeta+1}\), hence a condition in \(Q_{<\gamma}\). Choose \(b\in D\) compatible with \(a\) by predensity, **before** choosing the strength length. Pick \(\xi<\gamma\) beyond the ranks of \(a,b,V_{\zeta+1}\) with room for the tags and countable enumerations. Take
\[
 j:V\longrightarrow M,\qquad
 \operatorname{crit}(j)=\zeta,\quad j(\zeta)>\xi,\quad V_\xi\subseteq M,
 \quad j(D)\cap V_{\xi'}=D\cap V_{\xi'}
\]
for a slightly smaller \(\xi'\) still beyond \(b\). In particular \(b\in j(D_0)\). There is no need to assume \(j(\gamma)=\gamma\).

Choose a countable elementary \(Z\) of a sufficiently large \(H_\Theta\) containing all the parameters needed below, in particular the sets \(j\restriction V_{\zeta+1}\), \(j(V_{\zeta+1})\), \(a,b\), and a wellorder of \(j(V_{\zeta+1})\) chosen in \(M\). Require
\[
      A=Z\cap V_{\zeta+1}\in a,\qquad
      t=Z\cap\bigcup b\in b .
\]
These requirements are simultaneous by compatibility, projecting a common extension and intersecting with the club of traces of such elementary hulls. The use of the embedding restriction here is external; it need not be an element of \(M\).

In \(M\), close the pointwise seeds
\[
                            j(A)\cup\{b\}\cup t
\]
under the Skolem functions of \(j(V_{\zeta+1})\) using the chosen wellorder. This gives a countable elementary \(W'\). Indeed \(j(A)=j[A]\) by countability and \(t\) and a countable presentation of it belong to \(M\) by the strength length. All seeds belong pointwise to \(Z\), the images because \(j\restriction V_{\zeta+1}\in Z\). The finitary Skolem functions agree between \(M\) and the ambient calculation by absoluteness of satisfaction of the set structure. Thus \(W'\subseteq Z\) and \(W'\cap\bigcup b=t\).

Now \(j(A)\cap V_{j(\zeta)}^M=A\cap V_\zeta\). All members below \(\zeta\) are fixed, and members of rank \(\zeta\) move to rank \(j(\zeta)\). As \(W'\subseteq Z\), there are no new elements below \(\zeta\) in \(W'\). Thus \(W'\) witnesses (1) in \(M\) for \(j(A)\) and \(j(D_0)\), contrary to \(j(A)\in j(a)\). This proves the claim. In particular the countable variant does not require a simultaneous reflection theorem for a family as long as \(\gamma\).

## 2. Lifting in a structure with a wellorder predicate

Work in one of these ambient structures \(\mathcal A\).

* A sufficiently large \(H_\theta\), possibly expanded by a wellorder and auxiliary predicates.
* An inaccessible \(V_\kappa\) expanded by an arbitrary external wellorder and predicates, including the CH list.
* The transitive direct limit \(R\) of the indiscernibles note, with the expanded language and \(V_h^R=V_h\). In this case the tower height \(\gamma\) is strictly below \(h\).

Suppose \(X\prec\mathcal A\) contains \(\beta,\gamma,D\) as above and has countable trace on \(V_{\gamma+\omega}\). In the last case the actual low ranks give the correct stationary sets, club functions, and witnesses (1). Choose \(\zeta\) and a club function witnessing the conclusion of §1 **in \(X\)**. The existence statement here is the low-rank assertion about good traces already proved. It does not ask the hull to contain an embedding of \(V\). Then
\[
                         A=X\cap V_{\zeta+1}
\]
is elementary in \(V_{\zeta+1}\), countable, contains \(D_0\) and is closed under the club function. Apply (1). One can take a single club function, or take a countable list in \(X\) and use that every finite index belongs to \(X\).

For the wellordered expansion put
\[
                 X'=\operatorname{Hull}^{\mathcal A}
                              (X\cup(W\cap V_\zeta)).
\]
This means adjoining the members as individual parameters. Then
\[
                      X'\cap V_\zeta=W\cap V_\zeta.                \tag{2}
\]
For each Skolem term \(t\) with parameters \(\bar q\) in \(X\), take its function of finitely many inputs in \(V_\zeta\), defaulting to \(\varnothing\) if its output lies outside \(V_\zeta\). The graph belongs to \(V_{\zeta+1}\), since tuples of inputs and the defaulted outputs have rank below the limit \(\zeta\). It belongs to \(X\) by definability in the expansion and elementarity. Thus it is a member of \(A\subseteq W\), and its values on \(W\cap V_\zeta\) are in \(W\). This proves (2).

The external wellorder on \(V_\kappa\) need not be an element of \(V_\kappa\), and the small \(W\) need not be elementary for it. Only the graphs of the **restricted, defaulted functions** entered \(W\). Existence of these graphs follows by rank or expanded Separation and Replacement. The latter schemes hold for the expanded \(V_\kappa\) by inaccessibility, and pass through the elementary direct limit one formula at a time. For unexpanded \(H_\theta\) and an already specified \(X\), one can instead take all \(f(a)\) with \(f\in X\) of domain \(V_\zeta\) and \(a\in W\cap V_\zeta\). Tarski–Vaught follows by choosing a witness function on the finite tuples of inputs and using elementarity to choose one in \(X\). Such a function belongs to \(H_\theta\) by regularity and \(|V_\zeta|<\theta\). Defaulting these functions as above gives the same (2).

The condition \(d\) of (1) and its support have rank below \(\zeta\), so (2) ensures it is caught by \(X'\). Since \(\beta\in A\cap V_\zeta\), (2) and rank-end-extension preserve the entire trace on \(V_\beta\). Countable \(X\) remains countable. In the large-hull application only the new generators are countable, and they lie in \(V_\zeta\). Here the indiscernible trace calculation ensures countability of the next low trace.

## 3. Iteration, cuts and continuity

Schedule all the predense families in each successive low trace by a pairing enumeration of \(\omega^2\) whose first coordinate never exceeds the current stage. The protected ordinal is in the current hull and can be raised after a catch to exceed the support rank, still below \(\gamma\). A family occurring in the final union occurs at a finite step, so it has a persistent catch. The entire set of predense families is computed using low ranks; in particular each family is a subset of \(V_\gamma\).

In the measurable construction the hull by evaluation at \(\eta_i\) has the stated trace on \(V_{\eta_i}\). After the regressive-function calculation for ordinals, for an object of rank \(\xi<\eta_i\) in that hull use a surjection onto \(V_{\xi+1}\) in \(X_i\) with domain smaller than \(\eta_i\). Such a domain is available by inaccessibility and elementarity, taking the least possible length. An index for the object in the enlarged hull is then in \(X_i\) by the ordinal calculation. The successive traces on \(\lambda\) are proper end-extensions, so the collapsed cut ordinals are continuous at limits and cofinal in \(\Omega\).

In the indiscernibles construction the direct limit is well-founded since countably many representatives map into one common later stage. Its rank below the marked point is the actual \(V_h\), since lower elements are fixed thereafter and every element below that point is represented by such a lower element. Tail indiscernibility including \(h\) follows by computing finite comparisons at a common stage above all the ordinary indices. For \(X(A)\) generated by the individual points, \(h\) and countable \(A\subseteq V_{\eta_j}\), there are only countably many term templates with the lower parameters and lower indices fixed. A template with a tail tuple yielding \(x\in V_{\eta_j}\) has the same output on every comparable tail tuple by using \(x\) as a parameter. This proves countability of the trace used in §2.

At a limit \(i\), fixed \(x\) in the final trace on \(V_{\eta_i}\) is already given by finitely many earlier added parameters, earlier indices and a finite high tuple. Move the high tuple strictly above \(\eta_i\) preserving \(x\), using \(x\) in the first comparison. Choose \(j<i\) with all the low data in \(V_{\eta_j}\). Now compare the formula saying that the output lies below the indicated cut, with cut \(\eta_i\) and then \(\eta_j\), retaining the shifted high tuple.

This second comparison does **not** use \(x\) as a parameter. Thus \(x\in V_{\eta_j}\), proving continuity. The separation \(\eta_i+\omega<\gamma_i<\eta_{i+1}\) and later protection of \(V_{\gamma_i+\omega}\) ensure that no predense families or their support traces change after the \(i\)-th tower has been treated.

## 4. Generic filters and exact real capture

Let \(X\) be the final hull and \(\pi:X\to P\) the collapse. For a support \(B\in X\) of rank below \(\gamma_i\), \(X\cap B\) is countable and closed under every club function on \(B\) in \(X\). Thus it avoids each nonstationary exception in \(X\) on that support. For two caught conditions the set of simultaneous projections on the union support belongs to \(X\). It is stationary since otherwise a witnessing club function could be taken in \(X\). It is itself caught. This proves directedness; upward closure follows by projection. Collapsing the selected conditions gives the claimed \(P\)-generic \(G_i\), by catch of every predense family. One does not test membership of the collapsed full support in a collapsed stationary set.

Given \(r=e(\alpha)\), take \(\beta\in X\cap\lambda\) (respectively \(X\cap h\)) of collapsed index \(\alpha\), then \(i\) with \(\beta<\gamma_i\). For the countably infinite support convention take \(B=\beta\cup\omega\) and test
\[
                         e(\operatorname{otp}(x\cap\beta))(n)
\]
on \([B]^\omega\). This also covers finite or empty \(\beta\). The two pieces for each bit, with any nonstationary side discarded, and the sequence of their labels are definable in \(X\). The selected trace gives the bit \(r(n)\) because the order type is evaluated on \(X\cap\beta\) **before** collapse. Thus the collapsed labeled sequence and \(G_i\) recover \(r\).

Put \(P_*=V_\Omega^P\). As \(\Omega\) is inaccessible in \(P\), this is a transitive model of ZFC. Each of its elements is countable externally. The labeled sequence just used belongs to \(P_*\), since the support and partition data are bounded below \(\Omega\) in \(P\). Thus in fact \(r\in P_*[G_i]\). For a bounded \(P\)-level take an enumeration in \(P_*\) of length \(\nu<\Omega\); in the ambient universe code \(\nu\) by a countable wellorder, with membership bits for the proposed subset and any further real interleaved. A single tower capturing this real reconstructs all the data by absoluteness of wellorder collapse. No internal countability of \(\nu\) in \(P\) is used.

## 5. Proper-cut forcing and the final union

For an inaccessible cut \(\eta\le\Omega\) in \(P\), let \(R_\eta=C_\eta*\dot{\mathbb B}_\eta\) as in the main note. Use presentations by nice names for countable lists of labels and Borel codes, with defaults outside the appropriate collapse condition. The following points verify the bookkeeping.

* The initial segment collapse is complete in every larger collapse. In that larger extension a maximal old random antichain has a countable coded conull union, still conull on the larger array. Validity, equality modulo null sets and masses of the old Borel codes are absolute. Thus a larger iteration generic projects to the indicated smaller iteration generic. Nonzero conditions remain nonzero, giving a complete embedding. The maps commute on successive cuts.
* At an inaccessible supremum \(\nu\) the collapse has the \(\nu\)-chain condition, and so does the iteration since the second step is ccc. Names for countably many addresses and for the Borel code use a bounded set of collapse coordinates and a bounded set of possible addresses. Hence every condition in the nice presentation comes from an earlier cut under the embedding.
 Every internal maximal antichain comes from one earlier cut, by internal regularity applied to the bounds. The cuts themselves can be external. This reasoning also covers Boolean completions by taking refining antichains in the nice order.
* For \(\eta<\Omega\) all these orders, algebras and all internal dense subsets are in \(P_*\). Thus \(P\)-genericity and \(P_*\)-genericity agree at such cuts. At \(\Omega\) the bounded-antichain argument gives \(P\)-genericity.

For the successor step take the existing \(F\) on the nice presentation of \(R_\eta\) and the next real \(r\) in a single \(P_*[G_i]\) by §4. This is legitimate because \(F\) is a subset of one bounded \(P\)-level. Factor \(P_*[G_i]\) over \(P_*[F]\) by a quotient \(D\) in \(P_*[F]\). For an explicit factorization, take a tower name evaluating to \(F\) and a condition in \(G_i\) forcing genericity over the original ground, expressed by the ground set of maximal antichains. Sending a Boolean value of \(R_\eta\) to the value of membership in the named filter is a complete homomorphism to the tower completion below that condition. Restrict its domain to the complement of the join of its kernel; this complement belongs to the actual filter. The resulting complete embedding gives the quotient and the actual quotient generic. Thus full injectivity for all values of the original name is unnecessary. This is the local version of [Larson, Remark 4.1](https://paulblarson.github.io/toronto_tower.pdf#page=11).

Take a later inaccessible cut \(\nu\) large enough in \(P_*[F]\) for \(D\), its dense sets, and an uncountable regular cardinal larger than its size. These sizes are bounded below the height \(\Omega\). Smaller forcings preserve the inaccessibility of a sufficiently late selected \(\nu\).
 The quotient \(R_\nu/F\) forces every ordinal below \(\nu\) countable. It has an antichain of size at least \(|D|\), since otherwise its chain condition would preserve the chosen regular cardinal. Label a maximal extension of the antichain onto \(D\); in the quotient extension meet the now countably many dense sets starting at the selected label. A name for this \(D\)-generic gives a complete embedding into the completion of \(R_\nu/F\), injective since each condition is a possible starting label.

Use the actual \(D\)-generic and then force the remaining quotient over \(P_*[G_i]\) in the ambient universe. This last generic exists since every single set in \(P_*[G_i]\) is countable externally, by taking a name in \(P_*\). In particular this applies to the family of all internal dense sets of the remaining quotient. The new \(R_\nu\)-generic extends \(F\) by the natural maps, and its extension includes \(r\). At limits the induced filter meets all maximal antichains by the boundedness check above. At \(\Omega\) this yields a single \(P\)-generic with every ambient real in its extension.

## 6. Scope

For a fixed ground real parameter the \(\Sigma^2_1\) transfer uses only a correct forcing assertion at a sufficiently high initial structure, the collapsed witness, and agreement of all real quantifiers. The parameter is fixed under collapse. The bounded forcing argument supplies that agreement. It does not by itself supply a certificate or change the large cardinal hypothesis. In the indiscernible version, one still needs the indicated tails with the lower-rank parameters and enough Woodins between successive protected ranks.


## 7. Check of the new good-indiscernible formulation

I checked [Capturing the reals by towers between good indiscernibles](scfa-erdos-tower-capture.md), §§1–7, separately after it appeared. Its construction of the upper part after all the catches also works. The wording correction at the start of this audit concerns the earlier indiscernible note; the new §4 already uses the larger rank correctly.

**Partition hypothesis.** Use the displayed club-regressive hypothesis in the new §1 exactly as given. This is important. [Welch, Definition 2.2 and the following paragraph](https://people.maths.bris.ac.uk/~mapdw/paper4.2-elsarticle.pdf#page=6) use a good-indiscernible convention. [Definition 7 and Lemma 8 in the Chang conjecture paper](https://math.ucla.edu/~ineeman/ccsq.pdf/#page=3) use a least binary-arrow convention. A least cardinal for the unrestricted binary partition property cannot be a limit of Woodins. A single Woodin below it already gives smaller measurable cardinals, and a normal measure homogenizes each finite binary arity by the ordinary successive-measure and diagonal-intersection argument. The club-regressive property here has no such minimality clause. The proof from the displayed property does not use an equivalence between the conventions.

**Coloring and ranks.** Closure below \(\kappa\) under the fixed countable list of Skolem rank bounds and the two enumeration bounds is club, by regularity and strong limit. Intersect with the club of strong limit cardinals above all the named low parameters. The disagreement colors are regressive since each cut is a limit ordinal. Each arity can be padded arbitrarily far out in the homogeneous set. Three disjoint successive tuples then rule out a common positive color at that arity. To compare arbitrary tuples above a cut, compare each to a common later tuple at the prescribed parameter from below the cut. The coding of finite parameter tuples is available below the cut. No comparison with the cut itself as a *lower* parameter is needed.

A singular cut gives a contradiction by fixing the domain of the least cofinal map and transferring each individual value as a parameter; the whole map need not be a lower parameter. The strong limit cuts are therefore inaccessible. The next Woodin exists in the indicated interval by elementarity at the **upper** cut. The restriction to lower ranks computes Woodinness here correctly by the local extender characterization.

**Traces.** For the new proof of (2), the moved output lies below \(\eta_k\) by the formula comparing the output rank to the first tail variable. Only after this move is the value used as a lower parameter to see that the original output equals it. This also handles a term having \(\eta_i\) itself among its tail arguments. If there are no tail arguments, closure at the earlier cut suffices. The trace \(Y=X\cap V_{\eta_{i+1}}\) is elementary in the restricted expansion, hence also in the membership reduct. Apply the countable extension there, then the defaulted-function proof of §2 to lift back to the expanded whole. In fact one can replace this intermediate lift by adjoining \(W\cap V_\zeta\) from (1) immediately. Each countable list of additions stays inside \(V_{\eta_{i+1}}\). The countability used at the next step is that of the resulting trace, independently proved by the term calculation.

**End extension at the top.** Every \(x\in X\) belongs to some \(V_{\eta_i}\), since finitely many generators and ordinary parameters suffice and the restricted structures are elementary. Hence the eventual type for \(b\) is defined on every finite tuple in \(X\). Finite satisfiability already holds in \(X\), by using sufficiently late points of \(I\) and elementarity. A proposed descending countable sequence of terms uses countably many parameters in \(X\), all below a common cut by regularity of \(\Omega\) in the ambient universe. For every later indiscernible, the truth of every one of those formulas is already stable, so simultaneous evaluation contradicts well-foundedness.

If \(\tau(b,\bar a)\) belongs to \(V_b\), evaluate it at one sufficiently late point. The resulting \(z\) is in \(X\) by term closure and is strictly below this point in rank. Tail indiscernibility with \(z\) fixes the equality thereafter. This exhausts the elements below \(b\), not just the ordinals. Thus after collapse the starting \(P_0\) is exactly \(V_\Omega^P\), and all small forcing computations, support choices, and labeled partitions in §§4–5 remain available without any new low sets. Every decrease in height from the original universe to \(P\) occurs before forcing. Real agreement after forcing is given by explicit name capture, not by elementary extension of the forcing universes.

I found no additional proof gap in the capture conclusion under the new displayed hypothesis. The verification has not treated a converse to that hypothesis or supplied the separate classifier or countable-class comparison results.

