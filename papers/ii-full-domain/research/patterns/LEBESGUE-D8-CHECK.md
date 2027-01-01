# Part II D8. Chain continuity and Lebesgue measure

Focused mathematical review, 1 January 2027. The objects checked are the D8 TeX files listed in §4 and the two claims in the abstract. I traced all 18 references to the label `law:ordinal` in this source set. The displayed labels in the compiled manuscript are Lemma 4.1 and Proposition 5.6, the latter in §5.4.

**Verdict.** Both new arguments pass in ZF. One statement about the scope of Lemma 4.1 needs updating in the introduction to §15. No proof uses this restriction as a premise.

## 1. Continuity along chains

The full power set makes the sections and their arbitrary real-valued mass functions available. The finite partition used to integrate a simple function can be its level partition. Refinement proves linearity on simple functions, and dyadic rounding gives a specified approximating sequence for every bounded function. The uniform norm bound gives existence and independence of the limit, positivity and linearity. No choice of approximants or countable additivity is involved.

Write \(s=\sup_C\nu(C)\). For each \(\epsilon>0\) separately take one \(A\) with \(\nu(A)>s-\epsilon\). For \(B=\bigcup\mathcal C\setminus A\) and \(y\in B\), each single witness \(C\ni y\) has \(A\subseteq C\), so the lower section at \(y\) has mass at most \(\nu(C)-\nu(A)\le\epsilon\). This estimate needs no function assigning witnesses to all \(y\). Extend the relation by false off \(B^2\). Opposite strict failures yield two incomparable members of the chain. The indicators of the relation and of its transpose therefore sum to at least the indicator of \(B^2\). In one fixed order the latter integrates to \(\nu(B)^2\). Self-commutation of indicators allows the lower-section order for both terms on the left, giving \(\nu(B)^2\le2\epsilon\nu(B)\). This proves continuity even when \(\nu(B)=0\) or the chain has a greatest member.

The finite partial sums for a disjoint sequence form an increasing chain of events. Their continuity proves countable additivity. The transfinite induction on initial unions of null events uses finite additivity at successors and the chain statement at nonzero limits. For an ordinal-valued variable, the fibers of mass at least \(1/n\) are listed in ordinal order and number at most \(n\). The pairs consisting of a threshold and list position give an explicit countable enumeration of the positive fibers, with the other fibers null in aggregate by the preceding induction. There is no inference that every countable union of arbitrary finite sets is countable in ZF.

## 2. Proposition 5.6

* The input LM is the stated interval-cover identity on the unit interval. A clopen of Cantor space has a finite prefix presentation by the indicated first-child compactness argument. The shortest-prefix decomposition of any open set uses a subset of a fixed enumeration of finite binary words. Its sum equals its clopen supremum by compactness. Thus no choice of decompositions is needed.
* The image of each prefix under the binary map is its closed dyadic interval. A finite disjoint union of prefixes maps to intervals with disjoint interiors. Arbitrary open supersets therefore supply interval covers of the correct cost, with a prescribed geometric enlargement when open intervals are required. Conversely a given open interval cover of the image pulls back to an open superset. The image of every clopen inside it has length bounded by the covering sum, since a finite subcover suffices. Hence \(m(A)=\lambda^*(b[A])\), including \(A=\varnothing\). In particular the infimum construction agrees with the initial open weights by monotonicity. The overlap of the complementary images lies in a fixed enumerable set of dyadics, with nullity witnessed explicitly by a geometric cover. Finite subadditivity of interval-cover cost suffices to discard this overlap.
* LM now gives complementarity of \(m\). Compact inner approximation follows by complementing open outer approximations to the complement, using compactness and Hausdorff separation. For subadditivity, inside two open covers of \(A,B\) subdivide each clopen of their union finitely to put every piece in one of the two opens. For the reverse inequality on disjoint sets, take two inner compact approximants and separate them by disjoint clopens inside an arbitrary open superset of their union. Explicitly, at each point of one compact set take the first prefix cylinder contained in the open superset and disjoint from the other compact set. Finite subcover gives a clopen enclosure, and the second enclosure can avoid the first. This proves finite additivity and normalization. The relevant homeomorphisms preserve clopen weights by finite coordinate counting, so preserve open weights and all outer approximations.
* For open \(U\subseteq T^2\) the interleaved clopens \(U_k\) are canonical. For every \(y\), their sections increase to \(U_y\), and for every real \(t\) the clopens \(\{f_k>t\}\) increase to \(\{f>t\}\). Each limit of weights is valid by compact containment at a finite stage, including the limit of the joint clopens. No continuity theorem for arbitrary increasing sets has yet been used. The strict thresholds in \(d_q\) give error at most \(1/q\) also at all grid endpoints. At fixed \(q\) its integral uses finitely many clopen limits. The errors at the two ends have sum at most \(2/q\), proving the limit of integrals. Counting finite rectangles gives the identity on each \(U_k\). This proves it on opens.
* Complementation gives the compact identity. For each arbitrary joint event and each individual error tolerance use just one inner and one outer approximation under the interleaved law. Their section integrals bound the desired integral by positivity. The second section order follows by symmetry of the interleaving law. We now have self-commutation in precisely the finitely additive sense used by 4.1. Countable additivity is deduced only here. The resulting integrals agree with ordinary integrals by the same uniform simple approximation.
* Any competing Fubini measure has the prescribed clopen weights by translation and finite subdivision. Its own countable additivity fixes opens and thus compacts. The same bounds give equality on all events. Theorem 1.4 supplies the interior-bias correspondence independently of this construction. At either endpoint the union of the countably many wrong-bit events is null, giving the claimed constant board.

## 3. Cross-references and scope

| D8 source lines | Check |
| --- | --- |
| statements.tex 186–190 | Continuity and the LM consequence are stated with the relevant hypotheses. The abstract in main.tex 56–61 asserts the weaker null-chain consequence and fair uniqueness under LM. The order of inputs at lines 90–93 puts 4.1 before the stream development and 5.6 after the bias proof. |
| reflection.tex 86, 102 | The first family has a well-ordered index \(I\times\omega\). The second uses the array law, a pushforward of the self-commuting board law. The same applies to the further exceptions at 111 and the joint sequence in the corollary at 136. |
| lebesgue.tex 50, 83 | Line 50 invokes the definition of bounded integrals. The hypotheses of 4.1 are used for countable additivity only at 83. |
| applications.tex 101, 113 | Well-ordered singletons and coded null tests have null unions. A fixed target's well-orderable guess list suffices at the corresponding frozen history. The team and target indices together are well-orderable. |
| applications.tex 159 | Restricting to a positive set preserves self-commutation by applying it to a test cut down to the square and dividing by the squared mass. One well-order suffices for the fixed section. |
| applications.tex 468, 535 | The one-vector tests run over the explicitly countable cylinders under the Fubini law on real positions. The obstruction uses well-ordered unions of point-null singletons under a law assumed to commute with itself. |
| volume.tex 57, 288 | The indices are pairs of ordinals and a fixed well-orderable set, respectively. The latter law commutes with itself by pushforward. |
| subsets.tex 66, 93 | The collision indices are ordinal pairs. The splitting exceptions are indexed by the given well-orderable family with one extra set. |
| patterns.tex 96, 150, 160 | The masks use finite lists from an ordinal, hence a well-orderable family. Ordinal concentration gives a fixed bound using the already proved regularity of \(\Theta\). The last application is over the given well-orderable family. |
| patterns.tex 7–8 | **Wording issue.** “Only allows well-ordered unions” omits the new inclusion-chain conclusion. A precise replacement is “Lemma 4.1 does not give closure of the null ideal under arbitrary real-indexed unions.” The subsequent proof does not require that closure. |

## 4. SHA-256 of reviewed inputs

All 15 TeX files matched the D8 source manifest on comparison. The numbered references were checked against the author's existing build labels and the PDF text. This was a mathematical reading, with no independent rebuild.

```
d9906874fc5a7b792a0cef4a349001c2b0f1a6a04218193064e94f7911fe8132  history/D8/SOURCES.sha256
7f7042afc6da3e37b73a54d43ff160824e6af50c53601e5984b136ed0abdbfa9  main.pdf
a8e6f9361bf8c56175b75e7ab7851ce111f227813a1165cab39e343547d5ae1d  applications.tex
7100b424f405f3b01015e59f2f58f2da3d0eafe5c0d75423c427ffa888641f40  columns.tex
d0aa4671498c6ed9c683190e97ccab3dc706a0a5f517d1d24dc3f706957f53fa  lebesgue.tex
9988cfd550f7519baa40610338aef1fb76ab2ee186f4f7f8c4b3a76db4c84318  main.tex
77f466235327fc7d6f7e22b7c41d2ee2507b6a933fc52c549a3d27d27551533f  matching.tex
5e56d0dba89cd1f677e49baa41245570d5e7de325fb4eebf892355dfe225dbf4  noise.tex
039e6281d435e7ca4a79453f18f0cf0949229e57f9bcc854bd506fc4b46fae5e  observations.tex
829398812511477daf8f864355e1aa2d61de054a6d8e1f085c15bf032d78ed2c  patterns.tex
43b393a4e47a1d8b650d47b86fc46c30e166b1a2affa7c1ea50f036aa1f231d8  reflection.tex
f13ec146f549d2fc64c2de101e27100017516045452713d664e72e3c5b3c9dd8  statements.tex
fc62f678086420b6b7c33efb75d60e76a847840fdce38b8cbec3bc4f874e0fdd  streams.tex
eac1c7d9b2815a50f4df8b17569ca690a8a062a9458baa49acb250585f983424  subsets.tex
cc445e7e4ea2875cfd3dbdab2ef05fc7909d479cba0cda0ef5a9b8b9d467687a  totality.tex
898ca8f6311bc4f4310d454deacd0516e9a8d893e97f7a45d8beb62a7e805f43  trials.tex
c77428f26cec97a9cddf385200208240a76d0a5b0c6b064255e179440a5d333a  volume.tex
```
