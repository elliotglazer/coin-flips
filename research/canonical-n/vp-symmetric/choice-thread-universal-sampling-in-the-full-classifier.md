# Universal sampling of probabilities on short words in the full classifier

30 December 2026. Use [the classifier construction](../../consistency-parts/construction.tex), denoted C, and intersection of two classifier supports (earlier study outside this selection), §§1–3, denoted I. This extends the filtered pure sample theorem (earlier study outside this selection) to arbitrary auxiliary tags, including their label graphs and memories.

## 1. The result

Let \(M\) be the symmetric model of C, \(T=2^\omega\), \(m\) its total probability on \(2^T\), and \(\kappa\) the ground continuum. For an infinite ground cardinal \(\eta<\kappa\) fix an old list of \(\eta\) distinct real addresses and write \(\tau_\eta\) for the marginal on \(2^\eta\). Write W for closure of the null ideal under wellordered unions.

**Theorem.** In \(M\), for every surjection \(q:2^\eta\to Y\) and every countably additive probability \(\nu\) on all subsets of \(Y\), the following are equivalent.

1. \(\nu\) has W.
2. \(\nu\) is the distribution of \(q\circ F\) for some \(F:2^\eta\to 2^\eta\) under \(\tau_\eta\).
3. \(\nu\) has self-Fubini on every subset of \(Y^2\).

In particular every such real-image probability with W can be sampled by a **single ordinary stream**, with a real representative supplied by the sampler. In the ground CH case this holds for every total probability on a real image. Indeed \(\Theta^M=\omega_2\) by C §7. If a wellordered family of null events has positive union, the first-hit map there has a wellordered range surjected onto from the reals, hence injectable into \(\omega_1\) by an old map on its order type. Its distribution on the normalized union is a point-null probability. The Ulam matrix built from the old injections of each countable ordinal into \(\omega\) rules this out. For each fixed column \(n\), only countably many ordinals \(\xi\) have positive probability of being sent to \(n\) by the injection at the sampled countable ordinal. Choose \(\xi\) outside their countable union. The sampled ordinal is almost surely above \(\xi\), an impossibility.

A self-commuting probability has W by the first-hit argument. Otherwise restrict to a least positive initial union and compare the two orders for strict inequality of the first-hit indices there. Thus the third condition implies the first. C's Fubini assertion gives the second-to-third implication and gives W for the marginals. For sampling with countably many independent copies of \(\tau_\eta\), split the word according to an old bijection between \(\eta\) and \(\omega\times\eta\). On any finite tuple of resulting words the law is the required independent law on all tests. To see this, compare the corresponding address sets with those of finite independent boards obtained by iterated prefix splitting. A bijection of the indicated old addresses extends to a permutation of \(T\), since at most \(\eta<\kappa\) old addresses on either side were prescribed.

We prove the first-to-second implication. Work with names and the Boolean probability of C. Let \(D,P\) be a small closed support for \(q,Y,\nu\), including any condition needed to default elsewhere. A name **supported on this base** is fixed up to forced equality by \(\Gamma\cap A(D,P)\). By C §7 the word names are exactly the canonical lists of \(\eta\) Booleans up to forced equality. A table on words with a small support is fixed by the corresponding full stabilizer. C's strong support proof applies to the at most \(\kappa\) coefficients of a given input and the output Boolean, as in I §1.

## 2. Domination on all tests supported on the base

List in a ground wellorder all extensional Boolean tables of subsets of \(2^\eta\) fixed by \(\Gamma\cap A(D,P)\). They form a set because canonical word names do. Use these names and take their images by \(q\). This gives a wellordered list \(\mathcal E\) in \(M\), supported on the base. Every subset of \(Y\) with name supported there occurs up to forced equality, by using the table of the preimage.

Similarly list all
\[
                            \sigma_j=(q L_j)_*\tau_\eta ,
\]
where \(L_j:2^\eta\to 2^\eta\) is given bitwise by ground terms in the \(D\)-functions, the bits of \(P\), and an extra word. Use a ground list and include the samplers. Here every output bit has a countable well-founded expression as in C §1. These lists too are supported on the base.

For each listed \(E\), with Boolean value one,
\[
                E\ne\varnothing\quad\Longrightarrow\quad
                           (\exists j)\ \sigma_j(E)>0.               \tag{1}
\]
To see this, choose a distinguished sample \(g\) fresh for the base. Forget all tags except \(D\), treating the other physical response tapes as extra raw positions. In this presentation the values of \(g\) on the old list of addresses may be taken to be fixed distinct raw positions. Assign those addresses to fixed slots at the first service of \(g\) before forgetting it. The remaining first bank has ample room, since in the full raw experiment already \(\lambda\) reals are available and only \(\eta\) positions were prescribed.

Use strong support of the predicate on \(t\in 2^\eta\) asserting \(q(t)\in E\) and \(\forall j\,\sigma_j(E)=0\). If a name for \(t\) has positive success, permute the enlarged raw positions fixing \(P\), moving the at most \(\eta\) other positions used across all its terms into the designated slots. This is an automorphism in \(A(D,P)\) by the raw renaming in C. Hence some \(L_j\) of the indicated stream of \(g\) has positive success. But the board test of this very success is supported on the base and has zero mass. The fresh-sample identity in C §9 excludes it. This uses strong support only on the word predicate.

Put
\[
                      C_j=Y\setminus\bigcup\{E\in\mathcal E:
                                                   \sigma_j(E)=0\}.
\]
By W for the sampled laws each \(C_j\) has full \(\sigma_j\)-mass. Their union covers \(Y\), since its complement is supported on the base and null for every \(\sigma_j\), so (1) applies. Partition by the first \(j\) covering a point. By W for \(\nu\) countably many positive pieces have conull union. Take their indices canonically by reciprocal mass thresholds and the given wellorder, repeating as needed. Let \(\sigma\) be a countable mixture with strictly positive weights of these selected \(\sigma_j\). It has a sampler with word representative, using separate words for index selection and evaluation. The mixture and sampler are supported on the base. For every \(E\in\mathcal E\),
\[
                          \sigma(E)=0\Longrightarrow\nu(E)=0,       \tag{2}
\]
because such an \(E\) misses the selected \(C_j\)'s.

## 3. Copies of a further support

Now take an arbitrary \(E\subseteq Y\) with name supported by \(D^+,P^+\) extending \(D,P\). Set \(\theta=\eta^+\le\kappa\) in the ground. It stays regular in the full probability extension and in \(M\). Make \(\theta\) separate copies of this support over the base. Outside \(D,P\), both the tags and the raw positions of the copies are pairwise disjoint. Use fresh auxiliary tags and fresh original raw positions. We may require them to avoid any prescribed small family outside the base, including \(D^+,P^+\) there.

Here are the matching details. Copy the extra raw positions by bijections to disjoint sets, each extended to a permutation fixing \(P\). Copy the extra declarations in predecessor order with the given renaming of earlier graphs and raw positions. The exact supply of C §5 realizes the transported types on the copied memories. Declared parameters and deletion lists can always be taken to be the transported witnesses. They only witness admissibility of the given Boolean tables. Equivalently one can list the exact supply with all witness choices repeated at construction. Renaming paired graphs and raw positions gives the isomorphism of the small nodes by the term and service comparisons of C §§3–5. Extend by matching, pairing all distinguished samples outside the small union identically. If needed include the old branch and its copy on both sides of the small matching and interchange them. This gives a member of \(\Gamma\cap A(D,P)\) with the required images.

Write \(E_i\) for the transported event, \(i<\theta\). Its name is fixed by the stabilizer of the copied support, by conjugation. It depends only on the specified images of the original support, since any two motions with those images differ on the source by a member of its stabilizer. Any finite permutation of copies acts accordingly on the events. Indeed the joint diagram is closed with no cross-dependencies outside \(D\). Use the same matching on the union with the corresponding raw permutation, leaving all branches outside the finite permutation fixed within this union. The assertion holds jointly for two arrays of copies disjoint off the base. The arrays themselves are supported by their respective unions, each still small.

Define in \(M\)
\[
                         Z=\bigcap_{\xi<\theta}
                                \bigcup_{\xi\le i<\theta} E_i .     \tag{3}
\]
We claim that this set is independent of the array up to forced equality and is supported on \(D,P\).

## 4. Why every short word sees the same unbounded-hit set

Compare two arrays disjoint off the base, giving \(Z_0,Z_1\). If the comparison fails, the predicate
\[
                            q(t)\in Z_0\mathbin\triangle Z_1
\]
has a word witness with positive Boolean success. By strong support of this predicate on the union of the two arrays, forget all other tags and move all extra positions of a term presentation of the witness into the original raw array. This is the word version of C §10. The witness now uses only tags from the joint diagram and at most \(\eta\) raw positions of the original array. Across all its syntax, including arguments of graph applications, it uses at most \(\eta\) tags. Thus in each array only boundedly many copies are touched. Copies outside those bounds can be permuted together while fixing the witness, by induction on its terms. A declaration in a touched branch involves no graph or raw parameter of another branch outside the common base.

For this witness the hit indicators on the two remaining tails are jointly exchangeable in the Boolean probability. For any one index of the first tail and any further tail of the second, the Boolean probability of a hit at that index and no hit on the further tail is zero. Compare that index with any \(n\) indices of the further tail. Uniqueness among them has probability at most \(1/(n+1)\) for this specified index. This proves the assertion on letting \(n\) grow. Joining the zero Booleans over all indices and all further tails still gives zero. Interchange the arrays to contradict positive success.

Any two arrays can be compared via a third disjoint from both off the base. Therefore (3) is the same name up to forced equality for all choices. This comparison only required moving a purported counterexample word using strong support of a predicate. The outside automorphisms used in forgetting need not preserve the names of the original events separately.

## 5. Removing the extra support

Let \(s(t)=\|q(t)\in Z\|\). To prove equivariance choose any \(\alpha\in A(D,P)\), a word \(x\), and put \(b=s(x)\). Use the invariant small hull of C §7 including the coefficients of \(x,b\), the base and all its parameters. Write \(S\) for its raw positions. The extension proof of C §6 applied to the restriction of \(\alpha\) gives a group member \(\gamma\) preserving the \(D\)-graphs, fixing \(P\) and agreeing with \(\alpha\) on \(x,b\). Moreover it **fixes the original raw positions outside \(S\)**. Indeed on the new raw presentation it acts by the restricted automorphism on the physical hull and by the identity on \(A\setminus S\), and the subsequent matching extends that action.

Choose two disjoint arrays as in §3 with both extra raw sets outside \(S\). Enlarge their raw supports to the same set \(P'\) consisting of \(P\) and both extra sets. By §4 the table \(s\) has both supports. Their tag intersection is precisely \(D\). Hence I §§1–3 gives equivariance under \(A(D,P')\), which contains \(\gamma\). Therefore
\[
                       s(\alpha x)=s(\gamma x)=\gamma b=\alpha b .
\]
This proves the required support. The canonical preimage name and then its \(q\)-image put \(Z\) in the list \(\mathcal E\) up to forced equality. The use of two arrays **after** taking the hull avoids any assumption that a general classifier automorphism takes an array of actual tags to another such array.

## 6. All tests and the actual sampler

If \(\nu\ll\sigma\) fails with positive Boolean probability, take a name \(E\) with \(\sigma(E)=0\) everywhere and \(\nu(E)>0\) on a positive piece. Use the empty set off that piece. Its enlargements of the support, including the piece, are allowed in §3. All its copies \(E_i\) are \(\sigma\)-null, and each has positive Boolean success for \(\nu(E_i)>0\), since the motions preserve the base. By W for \(\sigma\) we have \(\sigma(Z)=0\). By (2) and §5 we obtain \(\nu(Z)=0\), with value one.

For \(y\notin Z\) assign the first cutoff \(\xi<\theta\) after which it is in none of the \(E_i\). Under \(\nu\) this is bounded almost surely. Indeed its pushforward to \(\theta\) has W and is concentrated on countably many atoms, hence bounded by regularity. In particular there is a cutoff after which every \(E_i\) is \(\nu\)-null. The latter assertion has Boolean value one. The ccc bounds a name for such a cutoff by a **ground** bound below \(\theta\). This contradicts the positive Boolean success for every copy. Thus \(\nu\ll\sigma\) on all events.

Use a nonnegative finite density of \(\nu\) against \(\sigma\), changing it on a null set. The finite-measure proof with dependent choice and the rejection sampler are given in the pure theorem, §6 (earlier study outside this selection). Explicitly choose the band \(n\le h<n+1\) according to its \(\nu\)-mass. Repeatedly propose a \(\sigma\)-point and accept it within the chosen band with probability \(h/(n+1)\), using independent words for each proposal and coin. On success return the word representative of the proposal, and use a fixed default on the null failure event. The elementary independence in §1 gives the claimed distribution for every subset. This proves the theorem.

Only the construction of separate copies in §3 and the bound in §4 require care about the domain size. When the input length is exactly \(\kappa\), the present proof does not supply a small array long enough to outnumber the branches touched by a single word. It does not prove universal sampling on that domain or on all boards.
