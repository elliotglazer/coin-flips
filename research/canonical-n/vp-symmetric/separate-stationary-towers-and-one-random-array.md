# Separate stationary towers and one final random array

29 December 2026. The upper cardinal in this argument need not be Woodin. It is a **measurable limit** of Woodin cardinals. This still differs from a measurable cardinal strictly above the supremum of a sequence of $\omega$ Woodin cardinals.

Write $C_\eta=\operatorname{Col}(\omega,{<}\eta)$ for the finite-support Lévy collapse. Write $\mathbb B_\eta$ for the product probability algebra on $\eta$ independent binary sequences. In $C_\eta*\dot{\mathbb B}_\eta$ the algebra is computed after the collapse.

**Theorem.** Assume ZFC, CH, and that $\lambda$ is measurable with Woodins unbounded below it. Let $\theta$ be sufficiently large regular. There is a transitive collapse $P$ of an elementary substructure of $H_\theta$ such that

1. the collapse sends $\lambda$ to $\Omega=\omega_1^V$, and for each $\xi<\Omega$, $(V_\xi)^P$ is countable in $V$,
2. $P$ has a club of inaccessibles below $\Omega$ in the external sense, that is, some actual club consists of ordinals which are inaccessible in $P$,
3. in $V$ there is a $P$-generic $(A,H)$ for $(C_\Omega*\dot{\mathbb B}_\Omega)^P$ such that
$$
                     \mathbb R^{P[A][H]}=\mathbb R^V.
$$

A prescribed finite list of parameters may be included in the elementary substructure. In particular a specified real parameter is fixed. Forcing over $H_\theta$ and its collapse only requires sets of names and Boolean algebras of hereditary size far below their heights. Equivalently one can work over a large limit rank with sufficiently many of the fixed reflection instances.

## 1. The small elementary extensions

Use the countable stationary tower $Q_{<\gamma}$ of stationary sets of countable subsets with supports of rank below $\gamma$. Say a countable $X\prec H_\theta$ catches $D$ if
$$
                 (\exists d\in X\cap D)\quad X\cap\bigcup d\in d.
$$
In taking tower conditions one may keep their specified supports, using the support in place of $\bigcup d$.

We use the following form of [Larson, Lemma 3.5, Theorem 3.10, Exercise 3.13 and the proof of Lemma 5.1](https://paulblarson.github.io/toronto_tower.pdf#page=13). If $\gamma$ is Woodin and $\gamma,\beta\in X$ with $\beta<\gamma$, one can extend $X$ to a countable $Z\prec H_\theta$ without changing its trace on $V_\beta$, so that $Z$ catches every predense subset of $Q_{<\gamma}$ belonging to $Z$.

Here is the use of the cited facts. To catch a single $D$ choose in $X$ a measurable $\zeta\in(\beta,\gamma)$ such that $D\cap V_\zeta$ is semiproper. One can require the lower bound by including a predense family of conditions with sufficiently large supports in the simultaneous reflection. The countable tower version of semiproperness gives an elementary extension catching this restriction and end-extending the trace below $\zeta$. In particular the trace on $V_\beta$ does not change. This is the small extension used by Larson. It works with $H_\theta$ as the surrounding structure since the witness model on $V_{\zeta+1}$ is lifted by taking values of functions with domain $V_\zeta$ belonging to the starting hull. Restriction to countable size is harmless, keeping the caught condition and its countable trace.

Iterate this step for $\omega$ stages. Enumerate the predense families in each new hull and schedule every entry at a finite later time, increasing the protected rank to exceed the support of each newly caught condition. The union works, as any predense family in it occurred at an earlier stage.

Fix a normal measure $U$ on $\lambda$ and a surjection $e:\omega_1\to 2^\omega$. Start with $X_0\prec H_\theta$ countable containing these data, the specified parameters and $\lambda$. Construct a continuous chain of countable elementary submodels $X_i$ for $i<\omega_1$.

Given $X_i$, take an inaccessible $\eta_i<\lambda$ above $\sup(X_i\cap\lambda)$ belonging to every member of $X_i\cap U$. This is possible by countable completeness and concentration on inaccessibles. Put
$$
                   Y_i=\{f(\eta_i): f\in X_i,\
                                        \operatorname{dom}f=\lambda\}.
$$
It is elementary and contains $X_i$ as a subset by the ordinary hull argument. By normality
$$
                   Y_i\cap\eta_i=X_i\cap\lambda.
$$
Indeed whenever $f(\eta_i)<\eta_i$, the set where $f$ is regressive belongs to $U$, since otherwise its complement belongs to $X_i\cap U$. The constant value on a measure-one subset can be taken in $X_i$ and its fiber contains $\eta_i$. Hence also $Y_i\cap V_{\eta_i}=X_i\cap V_\lambda$, by taking ranks and using enumerations of lower levels of length below $\eta_i$.

Pick a Woodin $\gamma_i$ of $Y_i$ strictly between $\eta_i+\omega$ and $\lambda$. Using the preceding countable extension take $X_{i+1}$ extending $Y_i$, preserving its trace on $V_{\eta_i+\omega}$, and catching every predense family at $\gamma_i$ in $X_{i+1}$. This completes the recursion.

Let $X=\bigcup_iX_i$ and let $\pi:X\to P$ collapse it transitively. Later stages preserve $X_{i+1}\cap V_{\gamma_i+\omega}$, since $\gamma_i\in X_{i+1}\cap\lambda$ and the next cut lies above it. Thus $X$ still catches **all** its predense families at each $\gamma_i$. Each such family has rank less than $\gamma_i+\omega$. Also
$$
          X\cap\eta_i=X_i\cap\lambda,\qquad
          \pi(\eta_i)=\operatorname{otp}(X_i\cap\lambda).
$$
The right sides are countable, strictly increasing and continuous. Every ordinal of $X\cap\lambda$ is below a later cut. Consequently $\pi(\lambda)=\Omega$ and the images of the $\eta_i$ form the desired club. The levels below $\Omega$ in $P$ are countable by the corresponding calculation with $V_{\eta_i}$.

## 2. Each real is present in a small generic extension

For each $i$ the filter
$$
 G_i=\{\pi(d): d\in Q_{<\gamma_i}\cap X,\ X\cap\bigcup d\in d\}
$$
is generic over $P$ for its countable tower up to $\pi(\gamma_i)$. To check the filter assertion, the trace on any support in $X$ below $\gamma_i$ is countable and belongs to every club on that support in $X$. Indeed a function generating a subclub can be chosen in $X$. Thus the trace avoids all nonstationary exceptions in $X$.

Intersect two projected conditions on the union of their supports. If both are selected, the intersection is stationary by that observation, and is selected. Upward closure follows as well. Genericity follows from catching the predense families. The selection is made **before** collapse. It is not the assertion that the entire collapsed support is an element of the collapsed stationary set.

Given $r=e(\alpha)$ choose $\beta\in X\cap\lambda$ with $\operatorname{otp}(X\cap\beta)=\alpha$ and $\gamma_i>\beta$. Each bit of $r$ is read by the two pieces of the partition
$$
 \{x\in[\beta]^{\le\omega}:
           e(\operatorname{otp}(x))(n)=b\},\qquad b=0,1.
$$
Use the specified support $\beta$ and discard any nonstationary piece. The whole sequence of these partitions belongs to $X$ and its collapse belongs to $P$. At each bit the selected side is precisely the one containing $X\cap\beta$. Thus $r\in P[G_i]$. Equivalently one may use infinite supports containing $\beta$ and read $\operatorname{otp}(x\cap\beta)$.

More generally, for **any** $z\in V$ with $z\subseteq (V_\xi)^P$, $\xi<\Omega$, there is an $i$ with $z\in P[G_i]$. Use a wellordered enumeration in $P$ of the level of length $\nu<\Omega$. Pick a real coding an order of type $\nu$ and the membership bits along this order. Capture that real and use absoluteness of the order isomorphism. The same applies to finitely many such sets and another real at once.

## 3. Forcing at successive cuts

In $P$, for each inaccessible $\eta\le\Omega$, set
$$
                        R_\eta=C_\eta*\dot{\mathbb B}_\eta.
$$
Use a presentation of the second algebra by Borel codes on countable lists of labels and nice names for the codes and lists. Each name can be assigned an arbitrary default off a condition under which it is needed. Then $R_\eta$ has size $\eta$, is $\eta$-cc and forces $\eta=\omega_1$. Indeed $C_\eta$ is $\eta$-cc by the delta system argument, collapses the smaller ordinals and yields CH by counting names. The second step is ccc. The following facts concern the dense presentations or their Boolean completions.

* For inaccessibles $\eta<\nu$, the natural map from $R_\eta$ into $R_\nu$ is complete. In a $C_\nu$ extension the first $\eta$ collapse coordinates are generic. Every old maximal antichain of the probability algebra is countable with conull union, and this remains true under reinterpretation on the larger product. These are precisely the two conditions needed for the complete embedding of the iterations.
* If $\nu$ is the supremum of a sequence of these cuts, then each condition in $R_\nu$ is equivalent to one from a smaller cut. Indeed each nice name for a countable list under $C_\nu$ uses boundedly many coordinates and the list of possible labels is bounded too, by regularity and the chain condition in $P$. Each maximal antichain in $P$ can be represented at a single earlier cut, again by regularity. There it is maximal by completeness. This applies also if the particular cofinal sequence of cuts is external.

* Given a generic $F$ at the smaller cut, $R_\nu/F$ forces every ordinal below $\nu$ countable over $P[F]$. It therefore absorbs any forcing $D$ whose set of dense sets, size, and an uncountable cardinal larger than that size are all below $\nu$ in $P[F]$. For clarity, in the completion of $R_\nu/F$ take a maximal antichain of size at least $|D|$, which exists since otherwise the collapse of a larger regular cardinal would be impossible. Label the antichain onto $D$. In the quotient extension construct a $P[F]$-generic for $D$ starting with the selected label, using the countability of the dense sets. The Boolean values of membership in this generic give a complete embedding of the completion of $D$, with nonzero images by the labels.

## 4. Construction inside the original universe

Enumerate the actual reals by $\Omega$. Recursively choose strictly increasing continuous cuts from the club of §1 and compatible generics over $P$ for $R_\eta$ at these cuts. Start anywhere on the club. Each bounded forcing and its family of dense sets are countable in $V$. At a limit use §3 to take the induced filter at the supremum.

At a successor let $F$ be the current generic. The filter on the dense presentation is a subset of a bounded $P$-level and hence belongs, together with the next real $r$, to one $P[G_i]$ by §2. Thus
$$
                         P\subseteq P[F]\subseteq P[G_i].
$$
By the intermediate model theorem the latter model is obtained over $P[F]$ by a quotient with a presentation of size below $\Omega$. Use a small presentation of the countable tower of height $\pi(\gamma_i)$ and its Boolean completion. Both have hereditary size below $\Omega$ in $P$, since $\Omega$ is inaccessible there. This application to the collapse of $H_\theta$ can be made entirely in its bounded rank containing the posets, their algebras and the names for the two filters and the real.

Choose a later cut $\nu$ sufficiently large to absorb the quotient. The actual quotient filter is already to hand from $G_i$. Complete it in $V$ to an $R_\nu/F$-generic using the final quotient of §3. This is possible since that forcing and its dense sets in $P[G_i]$ have hereditary size below $\Omega$ there and are externally countable. For example names for them can be taken in a bounded rank of $P$ as all forcing so far is small in $P$. The resulting $P$-generic at $\nu$ extends $F$ under the natural complete embedding and its extension contains $r$.

At the final union §3 applies with $\nu=\Omega$. The extension contains all actual reals by construction. This proves the theorem.

## 5. Application to a real-coded certificate

For any particular $\Sigma^2_1$ assertion $\varphi(r)$ with a ground real parameter, if
$$
                  \Vdash_{C_\lambda*\dot{\mathbb B}_\lambda}
                               \varphi(\check r),
$$
then $\varphi(r)$ holds in $V$. Take $\theta$ high enough that the forcing statement is computed correctly, including the nice names for the witness set and for reals. Use elementarity, apply the theorem and transfer the matrix over the common reals. The same proof works with the collapse alone. The hypothesis here specifies **one experiment**, with the collapse first. It does not give general forcing absoluteness at $\lambda$.

In particular, suppose the $\Sigma^2_1$ [closed-inner certificate](a-countable-diagram-for-closed-inners.md) can be forced by the classifier and countably closed enumeration over $V^{C_\lambda}$. That model satisfies CH. By the reduction to a random array (earlier study outside this selection), it suffices there to use $\mathbb B_\lambda$. The theorem therefore gives the certificate already in $V$. Availability of the certificate is a separate input.
