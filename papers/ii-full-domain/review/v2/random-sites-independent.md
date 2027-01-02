# Independent audit of the classification of sites in the small random extension

2 January 2027. This is a separate check of the proof added after [the random-extension review](random-independent.md). I retained that earlier review. The proof here uses the same models, the same published inputs, and the local representation, tail and uniqueness arguments checked in REI1–REI8. There is no computational assumption.

## RSI1. Scope and quantifiers

Take $L$, an infinite cardinal $\kappa$ of $L$, $\lambda=(\kappa^+)^L$, $W=L[G]$ for the fair $\lambda$-bit measure algebra, $A=\mathcal P(\kappa)^W$, and $M=L(A)$. The target is internal to $M$. For every infinite $S$, consider the following three conditions.

1. $S$ injects into $\kappa$.
2. $S$ absorbs countably many copies and carries a Fubini measure in the sense of def:fubini.
3. There is a self-commuting total probability $m$ on $2^S$ with fair finite patterns.

The target is their equivalence and uniqueness even under the third condition, which makes no assumption that $S$ absorbs countably many copies. If (1) holds, $S$ has an infinite well-ordered cardinality and therefore absorbs countably many copies. Transport the law of re:model to obtain (2). Interleaving gives self-commutation for (2), and translation invariance gives every finite pattern the right mass.

For (3), law:ordinal gives countable additivity and closure of the null ideal under well-ordered unions. For any injection $i\colon Y\to S$ the coordinate marginal $m_i$ has the same properties by inverse images, and its finite pattern probabilities are preserved. If $Y$ is well-orderable the marginal agrees with fair Baire probability, by induction on codes or uniqueness of a probability extending the cylinder algebra. In particular (1) gives uniqueness in (3) by reindexing and the stronger assertion of re:model. Also $m$ commutes with $m_i$, by applying self-commutation of $m$ to the pullback of any integrand through the coordinate map on one of the two boards. Bounded functions follow from indicators by dyadic approximation. This argument takes place in $M$ and requires no interleaving for (3).

## RSI2. Why the successor cardinal cannot be a site set

The following check works even if $2^\omega$ in $M$ contains a well-orderable family of size $\lambda$. Such a family alone is not the relevant obstruction.

For any $b\subseteq\lambda$ in $M$, choose a finite definition record over $A$ and put its point parameters in one $U=L[g]$ as in REI4. Then $b\in U$. Indeed $W$ is obtained from $U$ by its own forcing on $\lambda$ bits. The tail decides each assertion $\xi\in b$ by weak homogeneity, using the expression for the record with the extension power set of $\kappa$. Separation in $U$ collects exactly the ordinals for which the top forces membership. No sequence of extra parameters for the different $\xi$ is necessary.

An injection $\lambda\to S$ under (3) gives a marginal on $\lambda$ which would admit a point $b$ random over $L$. The set of all ground Baire null codes on $\lambda$ has a well-order in $L$. Its interpretations in $M$ are null for the law by finite-dimensional fairness, countable additivity and absoluteness of coded probabilities. The union is null by law:ordinal. Avoidance in $M$ is still avoidance in $W$ on the same point and ground codes, even though $M$ and $W$ need not have the same $\lambda$-bit points.

Suppose such a point were in $U=L[g]$. In $L$ use a name for $b$ and a positive condition in the generic producing $g$ which forces avoidance of the whole ground set of null codes. The first part of re:tail with the two cardinals exchanged gives a map from $\kappa$ bits to $\lambda$ bits with Baire digits. There is no small-support requirement on the full list of output digits here. Under normalized restriction to the condition, the pushforward is absolutely continuous with respect to the fair law on the $\lambda$-cube. The reweighting in REI3 embeds the fair measure algebra restricted and normalized on a positive Baire $r\subseteq 2^\lambda$ into a reweighted algebra on $\kappa$ bits.

The coordinate events outside the countable support of $r$ form a family of size $\lambda$ at pairwise measure distance $1/2$, even relative to $r$. The target has a dense set of size at most $\kappa$ by approximation with finite unions of cylinders. Reweighting preserves this density, since arbitrarily small old probability gives arbitrarily small new probability by integrability of the weight. Pairing elements with the first dense approximant within $1/5$ would inject $\lambda$ into $\kappa$ in $L$.

Here is the direct check used in the revised text. In $L$ let $B_\alpha\subseteq 2^\kappa$ read the $\alpha$th bit of $b$ from $g$. For each $n\ge1$, after removing previously used indices, approximate each remaining $B_\alpha$ within $2^{-n-2}$ by a finite union of cylinders. There are $\kappa$ such unions for $\lambda$ remaining indices. Choose two distinct indices $\alpha_n,\beta_n$ with the same approximation. The probability of $B_{\alpha_n}\triangle B_{\beta_n}$ is below $2^{-n}$. Hence the limsup of these coded sets is null by the summable tail bound. Since $g$ is random over $L$, the bit pairs of $b$ agree eventually. The chosen pairs are disjoint. Under the fair law on $\lambda$ bits the probability of agreement on $k$ specified pairs is $2^{-k}$. Eventual agreement is therefore an $L$-coded null event, impossible for $b$. Both arguments use the density of the cylinder algebra. Neither requires $\kappa^{\aleph_0}=\kappa$ or a regularity hypothesis on $\kappa$.

## RSI3. Orthogonality for partial maps

Now suppose $S$ is not well-orderable and (3) holds. The sequence closure from REI1 supplies $\mathsf{DC}_\kappa$ in $M$. Inductively choose a new member of $S$ at each step below $\kappa$, since the range of any prior sequence is well-orderable by first occurrence. Thus $\kappa$ embeds in $S$. By RSI1 the marginal on $K=2^\kappa$ is the definable law $\nu=\nu_\kappa$, independent of both $m$ and the injection, and commutes with $m$.

Fix a partial function $\Phi\colon K\to S$ in $M$. Write $D$ for the subset of its domain consisting of those points whose fiber is $\nu$-null. The pushforward of the restriction to $D$ is point-null. No assumption about arbitrary atoms in its measure algebra is needed. For $b\in 2^S$ let $h_b(u)=(-1)^{b(\Phi(u))}$ on $D$ and zero elsewhere. For every cylinder $C$ specified on finitely many sites,

$$
\begin{aligned}
 \int\left(\int_C h_b(u)\,d\nu(u)\right)^2dm(b)
 &=\int_C\int_C\int h_b(u)h_b(v)\,dm(b)\,d\nu(v)\,d\nu(u)\\
 &=\int_{C\cap D}\nu\big(C\cap D\cap\Phi^{-1}\{\Phi(u)\}\big)\,d\nu(u)=0.
\end{aligned}
$$

The square first expands for fixed $b$. Commute $m$ with the outer $\nu$ integral and then with the inner one for fixed $u$. Each integrand is bounded. When the two labels differ, the two bits under $m$ have the uniform pair distribution. Coinciding labels contribute one on $D^2$. Thus this calculation needs only the finite marginals and the commutation proved in RSI1. No change in the order of three arbitrary measures is implicit.

The finite cylinders form a well-orderable family. Closure under well-ordered unions of $m$-null sets gives one $b$ for which every cylinder integral vanishes. For that $b$, finite unions can be made disjoint by refinement on the union of their specified sites. For any event $E$ and finite cylinder union $C'$, the integral over $E$ consequently has absolute value at most $\nu(E\triangle C')$. Every event has a Baire representative modulo a $\nu$-null set by REI4–REI5. Cylinder approximation therefore makes this bound arbitrarily small. Taking the positive and negative sign regions separately shows that $\nu(D)=0$. This works for each fixed map with no need to choose $b$ simultaneously for different maps.

## RSI4. One local model and a bounded family of maps

Choose a record for $S$ as in REI1 and one local $U=L[g]$ containing all its point parameters. Then $U\subseteq M$. The assertion needed is that $S$ can be defined in $W$ from $A$ and parameters in $U$. It is unnecessary that $S$ itself belong to $U$.

In $M$ fix a stage $L_\theta(A)$ containing $S$. Transitivity places every $s\in S$ there too. Induction on the stages gives finite records for all such $s$, with stage indices bounded by $\theta$. At stage zero the transitive closure of $\{A\}$ consists of $A$, its members and their hereditary ordinal elements. Leaves therefore require only $A$, slots for members of $A$ and ordinals at most $\kappa$. These records are finite trees with natural number formula labels and bounded ordinal data. The record forms with empty slots constitute a set in $U$ containing all forms needed in $M$, since the models agree on ordinals and finite sequences of their elements.

For each slot allow an array of $\kappa$ Baire digit codes on $K$ with the whole array in $U$. The collection of such arrays, interpreted as a collection of codes, is a set belonging to $U$ by Power Set and Separation there. Hence the combined indices form a set $I$ with a well-order in $U$, which remains a well-order in $M$ by the old isomorphism with an ordinal. The functions indexed by $I$ are formed in $M$ by evaluating the old codes on all current points, substituting the resulting points of $A$ in the records and retaining valid outputs in $S$. On invalid inputs the maps are partial. These evaluations use satisfaction on named set levels only. Separation and Replacement in $M$ suffice. A uniform truth predicate for the whole universe is unnecessary.

For each $s\in S$, choose one record in $W$. In the presentation $W=U[H]$ supplied by REI3 the name for its finite tuple of parameters has at most $\kappa$ digit positions. In $U$, choose representatives for their Boolean values. The union of the supports of these representatives has size at most $\kappa$. Pad to $\kappa$ and reindex in $U$. The restricted generic is then a point $t\in R_U$ by projection, and $t\in M$ since $t\subseteq\kappa$. The reindexed representatives are an array in $U$. Consequently $s=\Phi_i(t)$ for some $i\in I$. This proves coverage pointwise, with no need for a selection of records or generics indexed by $S$.

## RSI5. Simultaneous extraction of identifying pairs

For fixed $i\in I$, RSI3 proves $\nu(D_i)=0$. To deduce $D_i\cap R_U=\varnothing$ one needs the representation over the original $U$. A representation over an unspecified larger local model would only give a conclusion on a potentially smaller set of randoms. The fixed model works for three reasons.

* The record form and digit arrays of $\Phi_i$ are in $U$. Its output test uses the already fixed definition of $S$.
* In the definition of $D_i$, the law on $K$ is the particular $\nu$ given internally by re:model from $\kappa$. Express its definition in $W$ by relativizing to $M=L(A)$. Neither $m$ nor the injection $\kappa\to S$ enters this definition.
* Thus membership in $D_i$ has a formula in $W$ with parameters from $U$ and the extension power set $A$. The proof of re:rep applies over this very $U$ with those fixed parameters, just as in REI4. This gives a Baire code in $U$ agreeing with membership in $D_i$ on $R_U$. Its probability is zero by the definition of $\nu$. Every point of $R_U$ therefore avoids $D_i$.

The last conclusion is universal in both $t\in R_U$ and $i\in I$. It needs neither choice of a sequence of the representing codes nor intersections of conull events depending on $i$. RSI4 now shows that each $s\in S$ has a positive fiber $H=\Phi_i^{-1}\{s\}$ for some index. Let $a=\nu(H)>0$, and choose a finite cylinder union $B$ with $\nu(B\triangle H)<a/3$. Then $\nu(H\cap B)>2a/3$ and $\nu(B\setminus H)<a/3$. Refining to a finite disjoint union gives a cylinder on which this fiber occupies strictly more than half. Two different values of the same partial map have disjoint fibers and cannot use the same such cylinder. In $M$ take the first identifying pair in a well-order of $I$ times the finite cylinders. This defines an injection of $S$ into a well-ordered set and contradicts non-well-orderability. RSI2 rules out well-ordered size above $\kappa$, which finishes (3) implying (1).

## RSI6. Findings and version history

The baseline section has SHA-256 9fc1d7d57e203f584891ee77714f7e95112a6b1e48682192b569fef9a2422438. The version adding Theorem re:spectrum has SHA-256 42e870bed87019692c415f1258674584db2e7319eea697f764341565ab158379. Its Radon–Nikodym proof of the ordinal bound is valid as detailed in RSI2. I requested that condition (2) explicitly include absorption of countably many copies because def:fubini is introduced only on such sets.

The revised random-extension.tex has SHA-256 64af7195271afb21a3a476dd0f6b52ef499fa0bcb7e92226ee04f743a6ddb12e. It states the absorption assumption within (2), makes the record bounds explicit and uses the direct summable-pair proof in RSI2. The earlier re:model argument is unchanged. I suggested the summable-pair argument in the course of this review. Its check here is therefore a check of a contributed proof, not a separate independent reconstruction of that paragraph. The original ordinal proof and the partial-map and parameter arguments were reviewed independently. I found no unresolved mathematical gap in the stated equivalence or uniqueness.
