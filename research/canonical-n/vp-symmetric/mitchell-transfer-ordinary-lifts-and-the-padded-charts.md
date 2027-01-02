# Lifting an ordinary Chang sharp and retaining the necessary parameters

29 December 2026. This note uses the [local choice ground](mitchell-transfer-a-local-choice-ground.md), [Mitchell's ordinary comparison](https://arxiv.org/pdf/1705.00208#page=15) and the partial agreement lemma (earlier study outside this selection). The ordinary lifting and the combinatorial amalgamation are independent of the extra hypothesis in §5. The [subsequent comparison for new maps](mitchell-transfer-new-maps-by-bounded-comparison.md) proves that hypothesis and gives a simpler direct certificate using just §§1–2 here.

## 1. Ordinary charts

Work in a choice ground, optionally at an inaccessible set height \(\Theta\), with Mitchell's ordinary term system. Specifically use his Definitions 3.2, 3.9, 3.11 and 3.12, Proposition 3.10 and Lemma 3.13. Only supports containing the zeroth index are needed. We use his upper-bound hypothesis or the indicated term conclusions as an input. The extender \(E\) for finite products belongs to the generating mouse \(M\), as in §3 of the paper. Write \(\kappa_i\) for the increasing continuous critical sequence. All indices below are indices in this sequence.

Reserve a common initial interval \([0,k)\) of uncountable cofinality, with \(k\) large enough for the fixed forcing data below. For any countable ordinal \(\beta\) put
\[
       d_\beta=k+\omega_1\cdot(\beta+1),\qquad
       J_\beta=[0,d_\beta).
\]
After the common interval there is one block of length \(\omega_1\) at each \(i\leq\beta\). The first point of each block is at \(k+\omega_1\cdot i\). This is an uncountable-cofinality point at zero and at successor block indices. It is a countable limit of preceding blocks at nonzero limit block indices.

Given an increasing injection \(f:\beta\to\beta'\), define
\[
 h_f(0)=0,\qquad h_f(i+1)=f(i)+1,\qquad
 h_f(j)=\sup_{i<j}h_f(i)\quad(j\text{ a nonzero limit}).
\]
Keep the common interval fixed and carry \((i,\eta)\) to \((h_f(i),\eta)\) for \(\eta<\omega_1\). These maps compose. They preserve successor steps, limit points of the critical sequence and suprema of increasing countable sequences. In particular a countable suitable subset has suitable image of the same marked shape.

Here is why we may use these uncountable supports in the ordinary sharp. Every countable subset of \(J_\beta\) lies in a countable closed suitable subset \(s\subset J_\beta\) containing zero. Close under predecessors and add countable cofinal sequences where appropriate, iterating and then taking closure. This stays below \(d_\beta\) by its cofinality. The corresponding
\[
                    \widehat s=\bigcup_{i\in s}[i,i+\omega)
\]
stays in \(J_\beta\) and is limit suitable. Use the elementary images of the fragments on \(\widehat s\) from Lemma 3.13. They form a directed family by the common term evaluation and enlargement of countable supports. An increasing union here may equivalently be replaced by the union over the directed family. A formula and its finite tuple can be tested at one such fragment. Every ordinal term with generators in \(J_\beta\), and every countable list of such terms, is admitted at some fragment. Terms from any two given fragments can be read together. Under the map above their supports and the appended tails are carried to the corresponding supports and tails. The ordinal calculation in the iteration and the word clause of Definition 3.12 identify the two fragment presentations. Consequently the maps between the unions are elementary and functorial.

In fact the union \(X_\beta\) is the transitive initial hierarchy \(C_{\kappa_{d_\beta}}\). For ordinals the initial generator segment gives exactly \([0,\kappa_{d_\beta})\). This follows by taking the stage-\(d_\beta\) iterate before the next top step. Every ordinal below its image critical point is represented by a finite-generator term with function into the original critical point, and later steps fix those ordinals. Conversely every such term gives an ordinal in that initial interval. Now use all ordinal words on the interval and the ordinary definability clauses, by induction on levels. Any single finite definition tree and the words in it use only countably many generators. Admitting all such supports gives every member of every earlier level and reads each definition at its actual level. A countable word on the interval is bounded there by cofinality. In particular initial block inclusions are literal inclusions of transitive elementary submodels of \(C\). Arbitrary block maps need not be inclusions.

## 2. Lifting through the two forcings

Use the preparation \(P\) and the restricted probability algebra \(Q\) in the [local choice argument](mitchell-transfer-a-local-choice-ground.md). The points needed are as follows.

* The countably closed preparation is an actual order of the ordinary \(C\) with the same conditions in the ambient ground. With the generic \(g\), every ambient countable ordinal word is in \(C[g]\).
* In \(C[g]\) the probability order \(Q\), its names for board labels, and their common range name have fixed ordinal indexings of the order and the label list, of length at most \(\lambda\). It is ccc in the ambient extension. With \(G\) generic, all ambient countable ordinal words are in \(C[g][G]\).
* If \(B\) is the range of the board labels in this extension then \(C(B)\) has exactly board family \(B\) and satisfies the universal sentence \(\Phi\), by the cited argument and its stated classifier inputs.

The common \(k\) can be chosen after fixing the data. Choose \(C\)-names for the particular objects in \(C[g]\), including \(Q\), the relevant indexings and names, and take \(k\) high enough that they and \(P\) are in the common initial hierarchy. There is no demand for a simultaneous selection of names for arbitrary sets in a choiceless ground. All maps in §1 are the identity on this common hierarchy. In particular all conditions of \(P\) are fixed. The common generic lifts every map by the ordinary forcing theorem. After the first lift the order \(Q\), each of its conditions and every indexed board name are fixed, using the indexings and fixed ordinals. Apply the same argument to \(G\). The orders in the charts have all the conditions of the original orders. The total generics are generic for the charts, and on names the lifted maps act by the old maps. Truth for individual formulas follows by the forcing theorem in both models and elementarity for the forcing relation, applying the argument also to negations. No elementarity under adding a fixed external predicate is invoked.

The resulting transitive charts have **all** countable ambient ordinal words on their respective ordinal heights. After \(g\) no words were added. After \(G\), for a list of ordinals below the height, take countable deciding antichains of \(Q\) with their ordinal answers below a condition forcing the right bound. Record every condition by its index. The arrays of answers and indices are old countable words below the chart height and can be interpreted there. All reals and all board labels with their actual interpretations are in every chart. The lifted maps fix each such label value and \(B\). They preserve sequences pointwise in the sense that the image sequence consists of the images of its entries.

Relativize each lifted chart to its internally computed \(C(B)\), using the convention including the transitive closures of the bases. Write \(Y_\beta\) for this reduct. These are transitive elementary substructures of the actual \(C(B)\), by relativization of each fixed formula. They satisfy \(\mathsf{ZF}+\Phi\). Every countable ordinal word below their height belongs to them, and \(B\) is their common full family of boards. In particular every ambient countable list of boards is available by tagging. All lifted arrows on these reducts are elementary. The ordinal actions are unchanged from §1. An inclusion of initial blocks is still a literal inclusion. A later collapse adding no countable ordinal sequences changes none of these assertions.

This construction provides the objects and the **old** arrows. It does not assert the elementarity of a newly added map of countable shapes.

## 3. Finite supports and a useful agreement test

Each ordinal of a chart has a finite support of critical-sequence positions in its finite-generator term. The following precise reduction is useful. Suppose two images of a term agree as ordinals, and a segment of its support has been placed by the two maps into two disjoint intervals in the same gap of the remaining support, the first before the second. Then the ordinal has a presentation with that segment omitted.

Indeed finite tuples of generators at the successive positions have the iterated product test on the corresponding finite components of \(E\). This follows by peeling off the last position by Łoś and using the images of the ground functions and measures at the preceding positions. Write the common earlier variables as \(u\), the two copies of the moved variables as \(v,v'\), and the common later variables as \(w\). Let \(F\) be the ground function evaluating the ordinal. The assumed equality says
\[
          F(u,v,w)=F(u,v',w)
\]
on a product-large set in this order. For almost every \(u\) there is a choice \(v_0(u)\) such that for almost every \(v'\) the equality holds for almost every \(w\), with \(v=v_0(u)\). Choose the least such finite tuple in a fixed wellorder of the corresponding finite powers of the critical point, defaulting off the large set. This is a ground function in the mouse by the finite product test there. Thus \(F(u,v_0(u),w)\) represents the same ordinal without the moved support. No interchange of factors at equal critical point was made.

In particular one obtains a least finite support. For two given presentations of the same ordinal, move an unwanted position of the first which is absent from the second, leaving the second fixed. Here the finite-generator calculation alone permits arbitrary increasing placements of the finitely many positions. Use two copies of the position in the gap and apply the calculation just given. Repeat. This gives intersection of finite supports, hence the least one by finiteness. Under each chart arrow the least support goes to its pointwise image. For the reverse containment use two disjoint copies of any supposedly dispensable image position in the same finite order calculation, and pull the reduced presentation back. Positions in the common initial interval can be left in every allowed support.

For \(A\subseteq\beta\), possibly new, put
\[
      S(A)=\operatorname{cl}_{\beta+1}
                   (\{0\}\cup\{a+1:a\in A\}).
\]
Call an ordinal retained if its least finite support after the common initial interval lies on the blocks with numbers in \(S(A)\). Write \(O_\beta(A)\) for their set. It contains the critical points at the indicated jump labels. Every old arrow taking \(A\) into \(A'\) takes retained ordinals to retained ordinals. Two old arrows agreeing on \(A\) agree on all retained ordinals by continuity and the term calculation. They also agree on any countable lists of them.

Conversely if an ordinal is fixed in the comparison of **every** such pair of old arrows out of the chart, it is retained. To check this for a missing successor block, double its jump while leaving all other jump labels identified. For a missing limit block \(j\), a final interval below \(j\) is free of \(A\)-jumps by closure. Double that entire nonempty tail interval of jump indices, so that the two suprema at \(j\) separate. Use a tail with no other block of the ordinal's finite support, or move the finite group inside the doubled interval together. The two old maps agree on \(A\), and their moved finite supports are disjoint in the gap. All the intervals used are old, because they are specified by ordinal endpoints. The finite-support test proves the claim.

It follows in particular that **unique ordinal outputs** definable in \(Y_\beta\) from \(B\), its individual boards, reals, retained ordinals and arbitrary countable words of retained ordinals are retained. The two arrows have identical images on the parameters, so uniqueness in the common target applies. A uniquely defined word is retained entry by entry as well. This is substantial even for new sequences of parameters.

## 4. What partial agreement gives

Let \(H_\beta(A)\) consist of the elements of \(Y_\beta\) uniquely definable there from finite lists of the parameters in the preceding paragraph. The parameters themselves belong to this set. The ordinal part is precisely \(O_\beta(A)\), and every ambient countable list of that ordinal part is in \(H_\beta(A)\). Two old arrows agreeing on \(A\) agree on the entire \(H_\beta(A)\). An old arrow sending \(A\) into \(A'\) sends this set into \(H_{\beta'}(A')\), preserving the values of definitions in the large charts.

Here is the exact additional statement one would like to use.
\[
 \tag{W}
 \begin{gathered}
   \text{For parameters as in §3 and a formula }\psi,\text{ if}\\
   Y_\beta\models \exists w\in{}^\omega\mathrm{Ord}\ \psi(w),\\
   \text{then a witness with entries in }O_\beta(A)\text{ exists.}
 \end{gathered}
\]
This is a restricted witness requirement. The formula may of course contain other bound variables. It suffices to treat the sets \(A\) which occur in the cones below.

Under (W), \(H_\beta(A)\prec Y_\beta\). Indeed each witness in a relative Chang level is definable from a finite formula and a finite tuple of boards, reals, ordinals and countable ordinal words. This follows by unwinding the finite definition trees, with the level and the word bounds included as ordinal parameters. For an existential assertion over \(H_\beta(A)\) fix one such formula for a potential witness, and fix the real and board parameters of that particular presentation. The ordinal data can all be put into one word. The condition that these data define a witness is now a first-order assertion on that word with the allowed parameters. This is an individual fixed formula, so there is no truth predicate for the whole model in use. Apply (W) and unpack the word. This is Tarski–Vaught. Conversely elementarity implies (W), since all entries of a word in the elementary submodel belong to it.

## 5. Conditional composition

In the probability extension, after a countably distributive collapse of a sufficiently large ground set of names to \(\omega_1\), the charts and arrows can be labelled by reals. One may use the product rearrangement of the random reduction (earlier study outside this selection). The ground bound can include the ordinal heights of all charts, their old codes, names for elements of their generic extensions, and the label list. In a set universe use a larger inaccessible height above the data in forming the collapse. Equivalently fix a single sufficiently large \(k\) and work above all the indicated chart heights. Only countably many digits of an ordinal label are ever tested together by the certificate.

Require the old order-map relation on countable ordinals, closed under composition and including the maps inserting any one jump anywhere and the initial inclusions. Also require the partial cone conclusion of §2 of the measured gaps note (earlier study outside this selection) for arbitrary countable chains of these arrows with wellordered distinguished limit. Its proof applies in this extension. The preparation adds no real or order code. Probability forcing is pointwise bounding after a ground finite adjustment, and the last collapse adds no countable sequences. This also verifies the detailed budget calculation of that lemma. In the ordered amalgams the older unmatched interval goes first. A descent must therefore be separated at each sufficiently late cut by a point in the overlap. Scheduling the least distinguished upper point of the descent, including the terminal case, deletes every such separator at one cut. No assertion that the distinguished subsets are old occurs here.

For the model data record the \(Y_\beta\), their full satisfaction tables and their maps, all actual real and board labels, and the relation of retention of ordinal labels. For the latter it suffices to record the finite block supports. All the requirements of §§3–4, **including (W) if it can be proved**, have checks with real and integer quantifiers only. A new \(A\) has a real code. Membership in \(H_\beta(A)\) uses the formula codes and satisfaction tables. If preferred one can require its Tarski–Vaught condition directly. There is no need for an enumeration by sets of reals of all possible substructures of size continuum. Thus the combined assertion is of class \(\Sigma^2_1\).

In a CH universe decoding such a certificate, force temporarily by countable conditions to enumerate \(\omega_2\) of the ground in length \(\omega_1\), as in the local arrows argument (earlier study outside this selection). There are no new countable sequences. Build a chain of countable distinguished subsets of this ground ordinal, including the next requested position at each step. Give each a chart by representing it in order as \(A\subseteq\beta\). At successors insert one jump before the appropriate next greater distinguished jump or at the end. At countable limits use the partial cone on a cofinal subsequence and distinguish just the images of the previous distinguished points. The intervening maps are obtained by composition and agree on the distinguished points. Every old arrow used in this construction is part of the certificate.

Pass to the \(H_\beta(A)\)'s. Their maps now commute exactly by §4 and are elementary by (W). The direct limit is well founded by countable directedness, has height at least the ground \(\omega_2\) by the distinguished labels, has the same actual reals and boards, and contains all countable ordinal words after transitive collapse. Each list of ordinals can be represented at one stage, where its sequence is present. The preserved external board labels identify the same \(B\) in the ground. The [bounded-test argument](strong-coin-flipping-and-the-relative-chang-model.md) gives the desired \(C(B)\) in that ground. The temporary collapse has changed no word space in question.

## 6. Why a further comparison is needed

The proved ordinal conclusion in §3 selects **unique** outputs. It does not prove (W). Taking the least possible next coordinate of a word recursively is insufficient even for subsets of \(2^\omega\), since the set of possible witnesses need not be closed. If there were uniformly definable wellorders of the required word spaces in the charts from the allowed parameters, the least witness would suffice. The initial collapse in the local choice ground only wellorders small data. The word spaces at moving chart heights are a separate matter. Also, a subset of jump labels which is new need not itself be the range of an old order map. Restricting to old subcharts containing it and intersecting those subcharts does not by itself give Tarski–Vaught. No generic absoluteness for a new predicate has been used.
