# Overlapping uncountable blocks and countable edits on the prescribed board

Research note BC, 1 January 2027. As in UB, work in the packed class of CC. Write \(T=2^\omega,\ \Omega=\omega_1,\ U=2^\Omega,\ B=2^T\) and let \(v,q\) be the prescribed board and word probabilities on \(B,U\). Small means admitting an injection into \(T\). Let \(X\) bear a full fair Fubini law of Part II. Use \(F:X\to T\) for the sampled stream array. Assume the marginal at \(T\) positions is the prescribed law \(v\), whenever \(T\) embeds in \(X\). This additional assumption applies to §§1, 3–5. Section 2 concerns \(v\) itself.

## 1. A cover bound

Let \((D_i:i\in I)\) be **any** family of individually small uncountable subsets of \(X\) with \(I^2\not\twoheadrightarrow U\). For each \(i\) suppose there is a subset \(E\subseteq D_i\) of size \(\Omega\) such that
\[
            \{j\in I: E\cap D_j\text{ is uncountable}\}
                    \text{ is small}.                                  \tag{1}
\]
Then \(\bigcup_{i\in I}D_i\) is small. No simultaneous choices of the sets \(E\) or of any enumerations, points or wellorders are hypotheses.

This includes pairwise almost-disjoint sets with countable intersections, and also arbitrary covers for which each point is in only a small set of blocks. In the latter case every \(E\) as above meets only a small set of blocks by CS. The condition on \(I\) follows if \(I\not\twoheadrightarrow\omega_2\), by OS, or if \(I\) is a partial image as in OC. In particular this **completes** the disjoint-block bound left open at the end of UB §3 for individually small uncountable blocks without distinguished subsets. For disjoint blocks it gives the equivalence
\[
       \bigcup_i D_i\text{ small}\quad\Longleftrightarrow\quad
                    I^2\not\twoheadrightarrow U .
\]
From left to right use CPP on the map to the unique index, then \(\Theta_T=\omega_2\) and \(U\twoheadrightarrow\omega_2\).

## 2. Simultaneous countable-edit avoidance on the entire board

Let \(S\) be small, and let \(v_S\) be the marginal of \(v\) on \(2^S\) using any injection. Suppose \((N_i:i\in J)\) is a small-indexed family of subsets of \(2^S\), and
\[
      v_S\{x:x[p]\in N_i\}=0
             \qquad\text{for each fixed }i
                   \text{ and each fixed countable partial assignment }p .
\]
Here \(x[p]\) overwrites \(x\) by \(p\). Then
\[
             v_S\{x:\exists i\in J\ \exists p
                    \text{ countable }\ x[p]\in N_i\}=0.               \tag{2}
\]
This extends WORD-AVOIDANCE §1 from \(U\) to the whole board. It uses real indices and countable edits. IV's oriented family theorem allows more indices but asks for nullity at all wellorderable overwrites.

By pullback to the entire board and indexing by reals, with empty events off the chosen index codes, take \(J=S=T\). We give the proof in the auxiliary classifier of IV. On the displayed event choose a witnessing real index and a countable overwrite, using a real for the pair and its enumeration data. Off the event allow a fixed distinguished failure code. This defines a total relation on boards with real outputs. The construction in P0 §§2,4 gives an almost-everywhere selector \(a(x)\) computed by a **single inspection with countably many queries**. Here the form of the selector matters. We recall the argument.

For a fresh sample graph choose a real witness name, mixing over a countable antichain. In the free presentation retaining that graph and the closed supporting diagram of the relation, each output bit is a countable well-founded term. Carry all extra raw positions of those terms to unused original raw slots by a permutation over the support. The real-output membership table is preserved by the lifted permutation by IV strong table support. Substitute the variable graph for the sample in the moved terms. Only the other retained graphs, original raw data and fixed syntax remain as parameters. Thus the failure event of this proposed selector is supported away from the sample, and failure at the sample has Boolean value zero. The fresh-sample identity gives almost-sure selection as in P0. For an internal existence claim at arbitrary parameters the relation and witnesses are defaulted off a condition forcing the hypotheses.

The countably many terms together have countably many nodes. Evaluate the nodes in well-founded order, using the ground enumeration to order equal ranks. All actual lookups of the variable graph use addresses computed from preceding results. Repeated queries use the previous answer. This is an inspection as in IV, adaptive.tex, Theorem ad:replacement, with countably many distinct sites opened on every board. All other operations, including application of the fixed graphs, are computations from the record and fixed data. The output \(a(x)\) is determined by the final record.

Consider the event that the output is a valid pair \((i,p)\) and \(x[p]\in N_i\). For fixed \(x\) replace all unqueried sites by a fresh \(z\). The output is unchanged. If it is a pair, the modified test is \(z[p']\in N_i\), where \(p'\) combines the countably many fixed queried answers with \(p\) taking priority. This has probability zero by hypothesis. The replacement theorem therefore makes the original event null. It agrees with the hit event in (2) almost surely.

For descent of (2), use it in the top packed model for its own family. This model and the classifier have exactly the same boards, streams, real codes of countable assignments, and prescribed values on its events. The hit event is formed in the packed model with the same members. Thus (2) holds there, without needing the selector to descend. As usual apply first-order descent of CC. This also gives (2) for stream arrays at small sets of sites, by taking the bit sites with the extra natural-number coordinate.

## 3. A sparse label for a block

If \(T\) does not embed in \(X\), CS and FS already give smallness of \(X\). Assume it does. Choose \(h\in T\setminus\{0\}\). For a given sample write
\[
                 V_j=F[D_j],\qquad
                 j\text{ good if } V_j\cap(V_j+h)=\varnothing .
\]
For every fixed small \(A\subseteq I\), almost surely all its members are good. Indeed their combined sites form a small set by CS. On this set almost surely the projected streams obtained by deleting one bit at a position where \(h\) is nonzero are injective by spreadability and the injective-stream property of III for \(v\).

Call \(i\) marked if there is a nonempty range \(L\) of an \(\Omega\)-list of streams with
\[
             L\subseteq V_i,\qquad
             \{j\in I:j\text{ good and }L\subseteq V_j\}
                      \text{ small}.                                  \tag{3}
\]
There is no goodness requirement on \(i\) in this definition. At every sample the union \(W_F\) of the blocks of **good and marked** indices is small. For each code of an \(\Omega\)-list take the union of its good matching blocks when the matching index set is small and the empty set otherwise. These unions are small by CS. There are \(U\)-many list codes. Apply CW0 §1 case 2 to their union, using the almost sure stream injectivity on each fixed small subset.

## 4. Nullity after fixed overwrites

Fix any small \(A\subseteq I\) and freeze arbitrary streams outside \(D_A=\bigcup_{i\in A}D_i\). For each \(i\in A\), failure of marking is an event on the remaining small stream array. We claim it is null after **every** fixed countable bit overwrite. Fix this overwrite and this single \(i\), take \(E\) as in (1), remove every site touched by the overwrite, and enumerate the still \(\Omega\)-sized set as \((e_\alpha:\alpha<\Omega)\). Continue to call it \(E\). The exception set \(J=\{j:E\cap D_j\text{ uncountable}\}\) remains small. Freeze also the remaining streams off \(E\), with the overwrite applied. On \(E\) we have the \(q\)-law on the list \(s=(F(e_\alpha):\alpha<\Omega)\).

For a word \(z\in U\) use the shifted list
\[
                         s^z_\alpha=s_\alpha+z(\alpha)h .
\]
For each fixed \(z\) the law in \(s\) is unchanged. For almost every \(s\) its entries are pairwise distinct modulo \(\{0,h\}\), by the wellordered list of pair tests. For each such \(s\) the shifted list is injective for every \(z\).

Fix such \(s\). For each \(j\notin J\) the set
\[
                         B_j=F[D_j\setminus E]
\]
is frozen. If \(j\) is good after the shift, \(B_j\) must be disjoint from \(B_j+h\). Define a word \(d_j\) whose \(\alpha\)-th bit is the unique \(b\in2\) with \(s_\alpha+bh\in B_j\) whenever there is precisely one such bit, and zero otherwise. If \(j\) is good after the shift and contains the entire shifted range in its label, then \(z\) agrees with \(d_j\) except at countably many positions. Indeed the part supplied by \(D_j\cap E\) accounts for at most countably many distinct values and the list \(s^z\) is injective.

Let \(H_0\subseteq U\) be the group of countably supported words. It is small by CPP and real coding of countable lists of countable ordinals. Thus
\[
                    \bigcup_{j\in I\setminus J}(d_j+H_0)
\]
is \(q\)-null by FD §13.2 (25), as a partial image of \(H_0\times I\) with \(I^2\not\twoheadrightarrow U\). To recall the estimate, every partial \(I\)-image in \(U\) is null on every tail projection. Otherwise a positive projected image agrees almost surely with a countable-prefix event by FS. A conull suffix section of that image adds to itself to give the whole suffix, yielding a surjection from \(I^2\) onto \(U\). Thus each image is null after each fixed prefix overwrite, and CW0 §2 applied to the possible small-factor witnesses gives nullity of their union.

Consequently for almost every \(z\) all good blocks whose labels contain the shifted range belong to \(J\). This range witnesses (3) for \(i\). Interchange \(q\) in \(z\) and in \(s\), use invariance at each fixed \(z\), then unfreeze the streams of \(D_A\setminus E\). Failure of marking for \(i\) has probability zero after the fixed overwrite, as claimed.

## 5. Completing the proof

Apply (2) to these failure events for all \(i\in A\) with the exterior still fixed. No joint choice of the local lists \(E\) is needed in that application. Unfreeze the exterior and combine with the goodness assertion of §3. The resulting \(W_F\) almost surely contains \(D_A\). For any fixed small \(C\subseteq\bigcup_i D_i\), use the witness-set theorem CS on the relation \(x\in D_i\), \(x\in C\). There is a small \(A\subseteq I\) meeting all these requests, so \(C\subseteq W_F\) almost surely.

Now take two independent samples. Fixing the first and using its small \(W_F\) as \(C\) gives inclusion into the other small set almost surely. Reverse orders to get equality almost surely. One fixed small set occurs with probability one, and every singleton in the union belongs to it. This proves the bound.

The argument requires the prescribed real-position marginal at the simultaneous test in §2 and the small-union applications of III and CW0. Neither the absence of surjections on \(I^2\) nor the local uncountable sets in (1) follows from the countable absorption of an arbitrary fair domain by this argument.

## 6. Inputs and provenance

The disjoint-block argument with \(h\), good labels and private \(\Omega\)-subsets was supplied by the author of FD. The proof here adds small multiplicities, overlapping blocks, the countable-edit avoidance lemma for the full board, and the use of shifts modulo countable changes. For prior definitions and input statements see UB (UNORDERED-BLOCKS, SHA-256 58c2c4cb1169832630bc9049929d1a74c2fa06780b58c447d9a4bbcc0c591ba9), its §5 references including FD and CW0, and P0 (MODEL-SELECTION, SHA-256 6313b5f00612e7c2fd1acdfe2e19f3f07cf1c3bb80190e99551416fcde2df35f), §§2,4. The adaptive theorem used is IV, adaptive.tex, lines 12–35. WORD-AVOIDANCE is SHA-256 66dff6ff16be86951a50d0b8d5681b148246ae8ebeefa2db96796e86cfa8ffc8.
