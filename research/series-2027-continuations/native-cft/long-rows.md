# Rigidity without autonomous completeness in the interpreted model

2 January 2027. This strengthens [the first argument](rigidity.md). The decisive change is to compare the whole old and new rows. There is no need for an operation choosing a bit of disagreement.

## 1. Statement

Let \(M,N\models\mathrm{CFT}+\text{“the reals form a set”}\). Assume every set of \(M\) injects into its reals. This follows if \(M\) satisfies AuC, by [Size](size.md). No additional size or autonomous completeness hypothesis is needed in \(N\).

Assume \(M\) defines a set-like interpretation of \(N\), allowing parameters. The elements of each interpreted set are covered by an \(M\)-set of representatives modulo interpreted equality. In particular its real sort is indexed without repetitions by an \(M\)-set \(I\) (quotient the covering set). Write \(S\) for the class of traces on \(I\) of subsets of the reals in \(N\).

Let \(A(z)\subseteq I\) report membership in one definable autonomous family in \(M\). Require
\[
 \Pr_M(A\in S)>0,\qquad
 \Pr_N(E)=0\ \Longrightarrow\ \Pr_M(A\in [E])=0
\]
for every definable \(N\)-event on real sites, with parameters. Here \([E]\subseteq S\) is the class of interpreted traces. As usual these assumptions are made for individual formulas, without a truth predicate. Then \(M\) defines an isomorphism with \(N\) preserving the entire coin-flipping language.

## 2. Long rows

In \(N\) fix a pairing of reals with reals and use it to regard each board as a square. For any fixed board \(b\), the event
\[
                    \exists i\quad b'_i=b_i
\]
has probability zero in a fresh board \(b'\). To see this translate every row of \(b'\) by the same independent board \(v\) on the reals. At fixed \(v\) this preserves the probability. At fixed \(b'\) the forbidden values \(b_i+b'_i\) of \(v\) comprise a set by Replacement, hence are null by [Size](size.md) §§1–2. Apply Fubini. Addition denotes symmetric difference.

Take two independent copies of the simulator. With probability \(\gamma=\Pr_M(A\in S)^2>0\) both outputs are represented in \(N\) and they disagree in every row. Indeed for each fixed represented first output the exceptional second event is \(N\)-null by the preceding paragraph, so its simulation is null by hypothesis. Apply \(M\)-Fubini. Call the joint success event \(G\).

For \(x\subseteq I\) in \(M\) exchange the two input copies on all the supporting packets for the rows in \(x\), using the interpreted pairing. Denote the corresponding permutation by \(\sigma_x\). If both the old pair and the exchanged pair are in \(G\), the original and the exchanged **first** boards are in \(N\). The set of rows where these two boards differ is an \(N\)-set by Separation. Its trace is exactly \(x\). This uses equality of rows, which is a universal test over their positions. It requires no well-order of the real sites.

If \(x\notin S\), the event \(G\) is therefore disjoint from \(\sigma_xG\). For each \(i\in I\) put \(x_i=\{\langle i,t\rangle:t\in x\}\). For different \(i,j\), the trace \(x_i+x_j\) cannot belong to \(S\), since taking its \(i\)-section in \(N\) would recover \(x\). As the permutations compose by symmetric difference, the \(\sigma_{x_i}G\) are pairwise disjoint and have common probability \(\gamma\). The interpreted real sort contains an \(M\)-copy of \(\omega^M\), by recursion through the interpreted numerals followed by the interpreted coding of integers as reals. Thus arbitrarily large internally finite subfamilies are available, contradicting finite additivity. We conclude
\[
                   S=\{x\in M:x\subseteq I\}
\]
in the sense of classes. No maximum-cardinality assumption on \(M\) has been used so far.

## 3. Nullity by a single translation

For every fixed \(x\subseteq I\) in \(M\), fullness now supplies an \(N\)-parameter for this mask. If \(E\) is \(N\)-null, its translate by the mask is \(N\)-null, so
\[
                       \Pr_M(A(z)+x\in[E])=0 .
\]
Take \(x\) itself to be an independent fair \(M\)-board on \(I\). At each fixed \(z\) the probability in \(x\) is the fair \(M\)-probability of \([E]\) by translation invariance. Consequently \([E]\) is \(M\)-null. This argument avoids constructing an unbiased extractor.

## 4. Recovering the size bound in the interpretation

There is an injection \(\mathbb R^M\to I\) in \(M\). Fix in \(N\) an injection \(e:\omega^N\to I\). For each \(M\)-real \(r\) form the subset \(\{e(\bar n):n\in r\}\) of \(I\), using the interpreted numerals from §2. It is represented by fullness. Its inverse image under \(e\) in \(N\) is an interpreted real, hence has a unique label in \(I\). The labels distinguish different \(r\), giving the injection by Replacement. No initial correctness of the interpreted integers has been assumed.

Now any \(N\)-set \(a\) has an \(M\)-set \(D_a\) of labels for its elements by set-likeness. Choose an \(M\)-injection \(l:D_a\to I\) by the size assumption on \(M\) and the preceding paragraph. Inside \(N\) take an injection \(q\) from \(a\) to sets of reals, by [Size](size.md) §2. Use \(M\)-Separation to form
\[
          L=l[D_a],\qquad
          B=\{(l(d),t): d\in D_a,\ t\in[q(d)]\}.
\]
Fullness and the interpreted pairing supply both \(L\) and \(B\) in \(N\). In \(N\), send each element of \(a\) to the unique \(i\in L\) whose \(B\)-section is its \(q\)-code. The range restriction avoids ambiguity for an empty section. This gives an injection of \(a\) into the reals **inside** \(N\).

## 5. Conclusion and weaker uniformity

Apply [Rigidity](rigidity.md) §4. All transitive closures now admit real codes on each side, all \(M\)-subsets of each interpreted code domain are represented by §2, and the collapse is definable and onto. Section 3 supplies inclusion of null events. The frequency comparison and formula induction in that note give the null-preserving isomorphism, including arbitrary nesting.

The proof even allows **one simulator per formula, uniform in all parameters**. For §2 take just the formula expressing equality of at least one row with a board parameter, and its simulator. Use the same simulator at both independent inputs. For §3 take the formula expressing membership in an arbitrary given event after translation by a *variable* mask and use its simulator for all masks. After fullness every output is represented, and disjoint supports are no longer needed for this latter step. If the assumption gives equivalence of nullity but does not require positive landing probability separately, include a flag parameter that makes the tested event the whole space on one setting. This forces positive landing probability for the simulator in §2.

In particular an interpreted **set** model cannot satisfy the simulation hypotheses under the stated assumptions. Its board traces would form a set by Replacement, contradicting fullness and the absence of a power set of the reals. In the absence of a set of all reals in \(M\), the fullness argument alone is already impossible. The first paragraph of §4 would give a definable injection of the entire class of reals into \(I\), and its inverse on the image would collect all reals by Replacement.
