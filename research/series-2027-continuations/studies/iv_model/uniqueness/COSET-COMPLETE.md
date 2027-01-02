# Which old power sets change, and which old sites stay fair?

2 January 2027. Use the old and enlarged classifiers $M\subseteq M^+$ of IV. The equivalence on $K$ is equality up to a well-orderable set of sites. Set $Z=K/{\sim}$, $p:K\to Z$ and $\chi=p_*\mu$ in $M$. Unless indicated all cardinal arithmetic assumptions refer to the choice ground.

## 1. No new subsets

For any old set $X$, call $\chi$ **$X$-complete** in $M$ if each union of an $X$-indexed family of $\chi$-null sets is $\chi$-null. Then
$$
 \mathcal P(X)^{M^+}=\mathcal P(X)^M
          \quad\Longleftrightarrow\quad
          \chi\text{ is }X\text{-complete in }M.                  \tag{1}
$$
There is no restriction on the rank of $X$. No selection principle for families of subsets of $X$ is assumed.

**Sufficiency.** Use the proof of IV `cs:extendible` through the null-error argument, with $Y=X$ and an arbitrary enlarged subset $E$. For small $J\subseteq L$ that proof constructs an old map $H_J:Z^J\to\mathcal P(X)^M$ with
$$
   H_J(q_J)=B_J(E)\mathbin{\triangle}B_\varnothing(E)
$$
at the designated tuple of cosets. For each $x\in X$ the section $\{z:x\in H_J(z)\}$ is $\chi_J$-null. No probability on $X$ is used in this part of its proof.

Since $\chi_J$ is the image of $\chi$ by fixed row restrictions, it inherits $X$-completeness. Thus $H_J$ is empty-valued almost surely. Its support avoids the designated labels, so `cs:blockfreq` gives $H_J(q_J)=\varnothing$ with Boolean value one. Apply the covering inclusion `cs:cover`. All $B_J(E)$ agree with the old test $B_\varnothing(E)$, hence $E=B_\varnothing(E)$.

**Necessity.** Otherwise choose in $M$ an old family $A(z)\subseteq X$ with $A(z)\ne\varnothing$ on a $\chi$-positive set and $\chi\{z:x\in A(z)\}=0$ for every $x$. The positive set has measure one by IV `c:th:resample` applied to its saturated inverse image. Work locally with a name for this family, including the Boolean condition in its ordinary support and preserving the assertions on the condition. Take $\delta$ distinct fresh distinguished labels forming a ground list $L$, and put
$$
                    E=\bigcup_{i\in L}A(p(g_i)).
$$
The coset list belongs to $M^+$, so $E$ does too. Suppose it has an old name on a positive subpiece and include that subpiece and the old name in an enlarged ordinary support $d$ together with the original data. Choose a distinguished $j$ outside $L$ and $d$. Swap $j$ with one of the labels of $L$ outside $d$, preserving $d$. Since $A(p(g_i))$ for that label lies inside the old name on the subpiece, we get $A(p(g_j))\subseteq E$ there as well.

However $A(p(g_j))$ is nonempty in Boolean value on the **original** condition by freshness. Choose a single old witness name $x$ there, mixing on a countable maximal antichain. Apply the spare-label matching of `cs:extendible` to its support over only the original data and $j$, moving that support off all of $L$. This preserves the original condition and the witness assertion on that condition. We do not need the matching to fix the later subpiece, whose support could meet $L$. Now each $i\in L$ is fresh for the section at $x$ and that section is null, so $x\notin A(p(g_i))$ in Boolean value on the original condition. The Boolean meet gives $x\notin E$, contradicting the inclusion on the positive subpiece.

Both proofs apply at all larger widths $\theta<\lambda$ since the necessity argument requires only a $\delta$-list and the sufficiency argument uses the old-test construction with the same width. The criterion compares **individual subsets**, without assuming from the start that their names have a common ordinary support.

## 2. A rank-independent test by ordinal images

For old $X\ne\varnothing$ the following are equivalent:
$$
\begin{split}
 &X\text{ does not map onto }\delta\text{ in }M^+,\\
 &X\text{ does not map onto }\delta\text{ in }M
             \ \text{and }\chi\text{ is }X\text{-complete in }M.
\end{split}                                                       \tag{2}
$$

For the forward direction take the increasing family $C_J$ of IV `cs:stabilization` for a single event $E\subseteq X$ with support $H(d,L)$, where $d$ also supports $X$. Explicitly, $C_J$ consists of the $x$ for which $E$ and all old tests $B_{J'}(E)$, $J'\supseteq J$, agree at $x$. These sets, indexed by $\mathcal J=[L]^{\le\kappa}\cap V$, cover $X$ by `cs:oldagree`. Assign each $x$ to its first such index in the ground order. The used indices have order type less than $\delta$, or else $X$ would map onto $\delta$. In $W$ their union has size at most $\kappa$, so it is contained in a ground member $J_*$ of $\mathcal J$ by the countable chain condition. Thus $C_{J_*}=X$ and $E=B_{J_*}(E)$ is old. Apply (1).

Conversely, if all subsets of $X$ are old, any proposed new function $X\to\delta$ is old. Fix a ground injection $\delta\hookrightarrow 2^\kappa$. The function is coded by the $\kappa$ subsets of $X$ specifying the respective bits, and this sequence of old members belongs to $M$ by closure in $W$. This also shows, without any additional cardinal assumption, that every old $X$ having the ordinal bound in the new model retains *all* its subsets there. The proof works at the larger widths too.

## 3. Transfer of old fair laws

Assume first that the old nonempty set of sites $X$ satisfies (1) on its equivalent conditions. Then an old fair law $m$ on $2^X$ extends to a fair law in $M^+$ **if and only if** it commutes with $\chi$. The extension is unique as an extension of this specified $m$.

Indeed $X$-completeness iterates to $X^2$-completeness by taking the inner unions first. Countable additivity gives completeness on $X^2\times\omega$ as well. Hence all binary relations on sites, and even graphs of maps $X\times\omega\to X$, agree by (1). All translations, permutations and splittings are old, and the board space $Y=2^X$ is unchanged. The old and new site hypotheses of Part II agree.

Use `cs:extendible` and `cs:products`. The translated and permuted laws are the unique extensions of the corresponding old images. Both iterated product laws are likewise unique extensions and give the split image on the entire enlarged domain. Every fair extension has the required null closure by self-commutation.

If (1) fails then no extension of the specified old law assigning its original domain mass one can be translation invariant on the enlarged board space. A new subset of $X$ gives a translate of the old subgroup $2^X\cap M$ disjoint from it. Consequently the **two necessary and sufficient conditions** for extension of a specified old fair law are $X$-completeness of $\chi$ and commutation of the law with $\chi$.

When $T$ embeds into $X$, the latter commutation condition is equivalent to the old law having the original frequency marginal on that copy of $T$. In one direction the old fair marginal also commutes with $\chi$. Apply the indicated criterion on $T$, whose subsets do not change, and use uniqueness in $M^+$. In the other direction the fair law commutes with each of its own images by the split identities, hence with $\chi$.

For $M^+$ under the additional ground hypothesis $2^{\kappa^+}>2^\kappa$, $X$-completeness of $\chi$ is necessary even for the existence of **any** new fair law on the old sites. Indeed `FAIR-SUPPORT.md` §2 gives the first line of (2). This argument does not assume that the new law restricts to a probability in $M$.

## 4. Approximation when the new law need not have an old restriction

Assume (1) on its equivalent conditions, and let $\beta$ be any new fair law on $Y=2^X$. The retracts $\nu_J$ of IV `cs:stabilization` are old translation- and permutation-invariant probabilities, invariant under balanced injections and commuting with $\chi$. Their null ideals are closed under well-ordered unions. On any prescribed ordinal list of new events one extension of such a law agrees simultaneously with $\beta$. Indeed, for any witness to failure of one of the invariances at $\nu_J$, move the old witness, including the event and its translation, permutation or injection, off $L\setminus J$ over $d_J$. Formula `cs:stab-prob` on both the test and its preimage transfers the failure to $\beta$.

Each $\nu_J$ has the prescribed full marginal on every $C\subseteq X$ embedding into $T$, independent of the entire complement in both orders. Here are details to specify the scope of this assertion. The marginal of $\beta$ on $C$ is prescribed by IV `cs:allsmall` for infinite $C$, and by translation for finite $C$. The section identities for $C$ versus the complement follow from those of $\beta$ by taking disjoint copies in the split blocks and using spreadability on their union, as in Part II. These assertions need no pairing of $X$ with $T$.

Assume failure in $M$ and move the entire old witness, including $C$ and an embedding into $T$, away from $L\setminus J$ as before. The prescribed law $\xi$ on $2^C$ is the old image of $\mu$ by restriction along this embedding. Its extension $\xi^+$ is the corresponding image of $\mu^+$ by `cs:products`. Thus $\beta_C=\xi^+$, and testing moved cylinders proves $(\nu_J)_C=\xi$. Write $\lambda=(\nu_J)_{X\setminus C}$.

For the moved event, identify $Y$ with $2^C\times 2^{X\setminus C}$ and write $D$ for the event in these coordinates. If the small block is integrated first, at every exterior board $b$ the inner value $\xi^+(D^b)$ is the old value $\xi(D^b)$, since the whole carrier is unchanged. This old function is supported away from $L\setminus J$. Formula `cs:stab-prob` on its rational cuts pulled back to $Y$ gives equality of its integrals against $\beta_{X\setminus C}$ and $\lambda$.

If the small block is integrated last, then for any $a$ with support avoiding $L\setminus J$ the values $\beta_{X\setminus C}(D_a)$ and $\lambda(D_a)$ agree by `cs:stab-prob` on the corresponding cylinder. Thus for the enlarged discrepancy set in $2^C$ the empty-index old test is empty, taking $d_J$ enlarged by the moved witness data and retaining only $L\setminus J$. Since $\xi$ has a closed extension, `cs:extendible` proves that this discrepancy is $\xi^+$-null. Integrating the old function against the old law gives the required equality in this order too. The outer probability of the event itself transfers by `cs:stab-prob`, ruling out the moved failure.

There is also a restricted statement for the **full** board split. For any ordinal list $D_i$ of joint events, for all sufficiently large $J$ the split image of $\nu_J^+$ and the two ordered products of $\nu_J^+$ agree on all $D_i$. Here "sufficiently large" refers to inclusion in $\mathcal J$.

To check this, the family of retracts is internal by `cs:oldfix` on the cut relation and uniqueness of extension. The fixed system of retracts agrees eventually with $\beta$ on any given ordinal list. Indeed add its support to the original one, putting the extra ordinary data $e$ in the ordinary part and allowing any further long labels. Use `cs:stabilization` there. For all $J$ containing the ordinary labels of $e$ which lie in the original $L$, the original cut test $B_J$ is still the cut test after enlargement at all indices whose combined ordinary support intersects the original $L$ in $J$. It has the required ordinary support and agrees on the now smaller collection of named arguments, by `cs:oldagree`. This proves the assertion by uniqueness, since the additional index entries required by stabilization can be included without changing the intersection with $L$ once $J$ is large enough.

Thus for every fixed section argument $y$ the agreement holds eventually for its entire list of sections. The increasing sets of points with agreement for both section lists at every larger index therefore cover $Y$. The first-index argument makes one such set $\beta$-conull. Integrate against $\beta$ and apply eventual agreement to the common ordinal list of all rational cuts of all these section functions for the various $i,J$. This proves the stated restricted split identities just as in IV `cs:newlaw`.

This last argument does not produce **one** old retract satisfying the full identities on all joint events. In particular the assertion about extensions of a specified law in §3 does not amount to descent of an arbitrary new fair law.

## Inputs and verification

The support choices, old-test identities, and products were checked against the following research files. The real classifier and resampling inputs are indexed in `COSET-WITNESSES.md` and `FAIR-SUPPORT.md`. SHA-256 versions:

* IV `coset-law-extension.tex` — `553d944951284eee97a910d4216f4403a6376b2f7fac82bcceff7815d45ec96f`.
* IV `coset-stabilization.tex` — `d8312915c25986a17007a4d53813db96672fd01e37ca702899210d448b8da067`.
* IV `coset-joining.tex` — `e526b0bbaad456274742e4a9c3ffd24034193b8a1dcc96bfa3cb1a56dbb64652`.
* II `statements.tex` — `1b226b57afe37b2547d47c1975c5628a29a36a5ce7ef493c07b54adcb7e67f36`.
* `FAIR-SUPPORT.md` — `e7050394fd19a72d98a533e906fc3bc85ab5a65d072232c6f075c27c618799ec`.
