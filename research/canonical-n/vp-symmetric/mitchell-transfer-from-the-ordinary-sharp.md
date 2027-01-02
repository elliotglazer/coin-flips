# Obtaining the old charts from the ordinary sharp itself

29 December 2026. Here is another proof of the old-chart facts used in [the bounded comparison](mitchell-transfer-new-maps-by-bounded-comparison.md). It uses ordinary indiscernibility and generation, with no reliance on the particular analysis of finite ordinal generators in the extender iteration. The finite-support step now uses the order argument in §§9–10 (earlier study outside this selection). The proof also explains how to reduce comparison of a new **total** arrow to the elementary old arrows without assigning an ordinal action to partial correspondences.

## 1. The exact sharp input

Work in \(V_\Theta\) for a strongly inaccessible \(\Theta\) in a choice ground. Write \(C\) for its ordinary Chang model. Use [Mitchell, Definition 1.3(1–2)](https://arxiv.org/pdf/1705.00208#page=3) with the usual convention on tuples of terms. Here is that convention explicitly.

Write \((\kappa_i:i<\Theta)\) for a continuous increasing enumeration of the club of indiscernibles. Every member of \(C\) is given by a term at a suitable countable support of indices. The truth of a first-order formula on a finite tuple of such values is invariant under reindexing the combined support by an isomorphism of suitable supports preserving the marks. Include individual indiscernibles among the permitted parameters. In applying the restricted-formula clause all variables used as arguments of terms are free. Terms on separate sublists are read at their indicated positions in the combined list. This is the joint evaluation convention also used to induce embeddings in Proposition 1.4. For Mitchell's particular terms one can equivalently reindex the individual ordinal arguments and their lists in Definition 3.9. The combined support of finitely many suitable sets is suitable. We include the initial index in the combined support throughout. Only this simultaneous form of the *ordinary* sharp is used. No absoluteness between different universes in item (3) is needed.

## 2. Identifying the elementary rank cuts

Use blocks of length
\[
                    b=\omega_1\cdot\omega_1
\]
in place of the shorter blocks in the [lifting note](mitchell-transfer-ordinary-lifts-and-the-padded-charts.md). Fix a large initial interval of length \(k\), a nonzero multiple of \(b\). For \(\beta<\omega_1\) set
\[
                 d_\beta=k+b\cdot(\beta+1),\qquad
                 m_\beta=\kappa_{d_\beta}.
\]
A countable support below any of these block endpoints is bounded there, since the endpoint has cofinality \(\omega_1\). Moreover after any given position one can still realize any countable suitable tail starting with a jump before reaching the endpoint. Choose a new point of cofinality \(\omega_1\) for each jump by adding \(\omega_1\), use actual successors, and take suprema at nonzero limit positions. Countably many such steps fit in the final block above any bounded initial portion.

Fix \(d=d_\beta\). Let \(X_d\) consist of term values with support below \(d\). We show
\[
                  X_d=C\cap V_{\kappa_d}\prec C.
                  \tag{1}
\]
For the forward inclusion a term with support below \(d\) has rank less than \(\kappa_d\). Indeed use \(d\) as one additional jump after that support. The rank inequality holds at some arbitrarily high such jump and hence at \(d\). Rank is computed correctly in the transitive \(C\).

Conversely take a term of rank less than \(\kappa_d\) whose support \(s\) has a tail outside \(d\). Choose \(\theta<d\) of cofinality \(\omega_1\) above \(s\cap d\) with \(\kappa_\theta\) above the rank. This is possible by continuity and the spare room. Keep \(s\cap d\) and \(\theta\) fixed. The first point of the tail is a jump, since \(s\) is suitable and the earlier portion is bounded below \(d\). Realize one copy of the tail above \(\theta\) but below \(d\). Also place more than \(|V_{\kappa_\theta}|\) successively disjoint copies beyond the original tail. This fits below \(\Theta\) by inaccessibility. All the new values still have rank below \(\kappa_\theta\), by the restricted rank test. Two of the disjoint high copies therefore give the same value. By indiscernibility on ordered pairs of copies with this fixed prefix, the original value and the value on the compressed tail both agree with a later copy. This proves the reverse inclusion.

For Tarski–Vaught take term presentations below \(d\) for the finitely many parameters and any term presentation of a witness in \(C\). Keep the combined part below \(d\) fixed and compress the remaining countable tail below \(d\), starting with a jump. The restricted test for the formula with that witness transfers. This proves (1). The same proof applies at \(k\).

## 3. The functor of old arrows

Use the block maps \(h_f\) of §1 of the bounded comparison for all old increasing injections between the countable jump orders, fixing the interval below \(k\) and retaining offsets in the longer blocks. The resulting maps on index supports preserve successor steps, jump points and suprema of countable increasing sequences. At nonzero limit block indices use the continuity of \(h_f\), and inside a block use the unchanged offset. Block starts at zero and at successor block indices have uncountable cofinality.

Apply the maps to term presentations. The joint restricted tests for equality and for each individual formula show that the induced maps on (1) are well-defined and elementary. They compose on presentations, act by literal inclusion on initial intervals, fix the common \(X_k\) pointwise, and send the critical labels at jump positions to the corresponding labels. In particular \(m_\beta\), represented at jump \(\beta\) in a longer chart, is sent to the indicated critical label. All countable ordinal words below each height are present by (1) and the cofinality of the height.

Choose \(k\) large enough for the common forcing names and data. Lift these old arrows through the preparation and the single probability generic, and relativize to the \(C(B)\)'s exactly as in [§2 of ordinary lifting](mitchell-transfer-ordinary-lifts-and-the-padded-charts.md). Every map and its lift have the same ordinal action. In the old choice universe these actions form a functor \(F\) from countable ordinals and increasing injections to wellorders and increasing injections. We do not require the lifted models to have been in that universe.

## 4. New total arrows on ordinals

By the finite-support theorem in §10 (earlier study outside this selection), each \(\xi\in F(\beta)\) has a finite supporting set \(S\subseteq\beta+1\) of block numbers. Two old maps agreeing in their block maps on \(S\) have the same value on \(\xi\), and \(h_a[S]\) is such a support of \(F(a)(\xi)\) for an old \(a\).

For a new total increasing injection \(f:\beta\to\gamma\), find an old injection \(g\) whose \(h_g\) agrees with \(h_f\) on \(S\). The argument of §9 is worth emphasizing. Only finitely many cut values are prescribed in this countable order, so they are old data. A required supremum at a limit cut can be imposed by bounding all the earlier values and adjoining an integer witness to cofinality at each point below the desired supremum, using old enumerations. This is a countable system of finite tests with auxiliary variables. It has a branch in the extension, hence the old tree of attempts has a branch in the ground by absoluteness of wellfoundedness.

Put \(F^+(f)(\xi)=F(g)(\xi)\). Independence follows by common approximation on finite unions. The same argument checks order on finite tuples, the named jump images by including the corresponding successor cut, and fixation of low ordinals. The transported-support clause gives composition by successive approximations. This gives a functor on **all** total increasing injections of countable orders in the outer universe. It has not yet been shown to lift to elementary maps of the relative models.

## 5. Comparing without a partial ordinal action

For a new total injection \(f:\beta\to\gamma\), compare \(Y_\beta\) and \(Y_\gamma\) on ordinals paired by \(F^+(f)\), words paired entrywise, and the fixed real and board data. Append two final jump labels to each chart, extending \(f\) to a total injection \(f^+:\beta+2\to\gamma+2\) on these longer orders matching the respective two final jumps. By functoriality with initial inclusions the protected lower terms are still paired, and the two pairs of heights are
\[
                 m_\beta\leftrightarrow m_\gamma,\qquad
                 m_{\beta+1}\leftrightarrow m_{\gamma+1}.
\]
Use the reduction in [§4 of the bounded comparison](mitchell-transfer-new-maps-by-bounded-comparison.md) on the two sides separately. This gives the bounded comparison problem with paired stages and bases of the form (2) there.

Start the two-sided interval construction with the total \(f^+\). Keep the last paired total map until the next demand to match a witness. During an intervening sequence of old chart enlargements merely transport each already paired recipe by the two old elementary arrows. On a demand for a witness, extend the pairing to a total map on the side providing the witness by the interval construction. The previous parameter matches agree with the new ordinal action by ordinary functoriality. Explicitly, if the last total map was \(v\) from left to right and the old transitions since were \(a,b\) on the left and right, then the new total map \(w\) satisfies either
\[
                      wa=bv\qquad\text{or}\qquad wbv=a
\]
according to its direction. Apply \(F^+\) and use pointwise images of words. If the last map had the other direction, interchange left and right. Thus every new witness can be paired without losing the old matches.

The bounded syntax descent of §3 there now applies. In an infinite play both jump limits are wellordered by the same freezing rule. Their canonical maps, possibly new, carry the decreasing ordinal bounds into one fixed wellorder by \(F^+\), a contradiction. Therefore truth transfers. As in §5 there, the prescriptions extend to elementary maps on all elements by their individual finite definitions over the parameters. They compose, providing the full real-coded diagram after the [size reduction](mitchell-transfer-combining-the-ordinary-comparison.md).

This variant uses the ordinary sharp only through the two stated properties, with simultaneous evaluation of terms. In particular it has no requirement of a comparison theorem for a named additional predicate, and no need to reconstruct the extender forcing underlying the ordinary sharp.
