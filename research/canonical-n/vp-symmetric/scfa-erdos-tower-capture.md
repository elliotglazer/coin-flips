# Capturing the reals by towers between good indiscernibles

29 December 2026. This note gives a different source of the continuous cuts in [the separate towers argument](separate-stationary-towers-and-one-random-array.md). It replaces the use of a Ramsey limit of Woodins (earlier study outside this selection) by the indicated good indiscernible hypothesis. The model with all the required upper Woodins is obtained by extending the indiscernibles **after** the small tower extensions. No elementarity between the final forcing extension and the actual universe is asserted.

## 1. Hypothesis and conclusion

Work in ZFC with CH and write $\Omega=\omega_1$. Suppose $\kappa$ is inaccessible with Woodins unbounded in $\kappa$. Use the following form of the $\omega_1$-Erdős hypothesis at $\kappa$.

> For any club $C\subseteq\kappa$ of nonzero ordinals and regressive $f:[C]^{<\omega}\setminus\{\varnothing\}\to\kappa$, some increasing sequence in $C$ of order type $\omega_1$ is homogeneous separately in each arity. Regressive means $f(s)<\min s$.

We give the exact assumption to avoid any ambiguity about partition notation or the least cardinal with a given arrow. Compare [Welch, §2](https://people.maths.bris.ac.uk/~mapdw/rhoda33.pdf#page=7) on good indiscernibles. Throughout, parameters allowed at a cut have codes **strictly below** that cut.

**Theorem.** There is a transitive set $P\models\mathsf{ZFC}+$ “there is a proper class of Woodin cardinals”, with $\Omega$ inaccessible in $P$, such that

1. some club in the actual $\Omega$ consists of inaccessibles of $P$,
2. every actual subset of $(V_\xi)^P$, $\xi<\Omega$, belongs to a forcing extension of $P$ in $V$ by a forcing in $(V_\Omega)^P$,
3. there is a $P$-generic in $V$ for
   $$
        \operatorname{Col}(\omega,{<}\Omega)*\dot{\mathbb B}_\Omega
   $$
   giving exactly the actual reals. The second algebra is the product probability algebra on $\Omega$ real coordinates as computed **after** the collapse. A collapse-only version holds with an independently chosen generic.

A fixed finite list of real parameters may be included. Neither a choice of external normal measure nor any assumption on Woodins above $\kappa$ is needed.

## 2. The indiscernibles

Let $\mathcal A$ be $V_\kappa$ with membership, a wellordering, the real parameters, and a surjection $e:\Omega\to 2^\omega$. Use Skolem functions definable by the wellordering. Separation and replacement are available in the expanded structure since $\kappa$ is inaccessible. Fix a bijection $h:\kappa\to V_\kappa$, and take a club $C$ of uncountable strong limit cardinals $\eta$ with $h''\eta=V_\eta$ and $V_\eta\prec\mathcal A$ in the restricted expanded language. The club is obtained by closure under the rank bounds of all Skolem functions and the two rank bounds for $h$ and its inverse.

Choose $I=(\eta_i:i<\Omega)$ in $C$ so that for each $\eta\in I$, $I\setminus\eta$ is indiscernible over all of $V_\eta$. Here is the direct coloring. For each formula with an extra parameter (finite tuples may be coded together) and $n$ increasing ordinal variables, use a distinct finite arity at least $2n$, ignoring the padding at the end. For successive disjoint $n$-tuples $s<t$, color by zero if they agree on the formula at every $h(\xi)$ with $\xi<\min s$. Otherwise use one plus the least disagreeing $\xi$. These are regressive. A nonzero constant color is impossible on three successive disjoint tuples, since the same truth value at the same parameter cannot differ pairwise. Comparing two overlapping tuples to a common later one proves the desired assertion. In particular, if a term on parameters below a cut and a tuple from the tail takes a value in $V_\eta$, the value is the same on every other such tuple. Apply the formula of equality with this value as an extra parameter.

All $\eta\in I$ are inaccessible. Otherwise a singular one has a definable least cofinal map in the wellorder of $\mathcal A$. Its cofinality, and each of the values of this map, are parameters below $\eta$. Indiscernibility forces exactly the same domain and all the same values for the corresponding map at a later indiscernible, which is impossible. Also $\mathcal A$ sees a proper class of Woodins. The hypothesis and elementarity yield a Woodin $\gamma_i$ strictly between $\eta_i+\omega$ and $\eta_{i+1}$, which may be taken as the least one above $\eta_i+\omega$. The Woodin assertion at these ranks is absolute by the local extender definition.

## 3. Small traces of large hulls

For a countable set $A\subset V_{\eta_j}$ let $X(A)$ be the Skolem hull of $A\cup I$ in $\mathcal A$. Each member of $I$ is included individually. The entire sequence is not a constant. Then
$$
                  X(A)\cap V_{\eta_j}
            \text{ is countable and elementary in } V_{\eta_j}.       \tag{1}
$$
Indeed there are countably many terms, countably many finite parameter lists from $A$ and from $I\cap\eta_j$, and only the length of the remaining list matters for any output below the cut, by §2. Elementarity follows from closure under the same Skolem functions. The full hull has size $\Omega$.

If $i>0$ is a limit and $A=\bigcup_{k<i}A_k$ for increasing countable $A_k\subset V_{\eta_k}$, then
$$
             X(A)\cap V_{\eta_i}
              =\bigcup_{k<i}\big(X(A_k)\cap V_{\eta_k}\big).          \tag{2}
$$
To see this, take a term for an element on the left. Choose $k<i$ with all its small parameters in $A_k$ and all its indiscernible arguments below $\eta_i$ strictly below $\eta_k$. If no later indiscernibles occur, use Skolem closure. Otherwise denote the tail variables by $\vec u$. The formula saying that the output belongs to $V_{\min\vec u}$ holds for the chosen arguments, hence also with $\vec u$ starting at $\eta_k$. The new value is below $\eta_k$. By indiscernibility using that value as parameter, the original value is exactly this one. This proves the required inclusion.

## 4. Catching the predense families

We construct an increasing continuous sequence of countable $A_i\subset V_{\eta_i}$, $A_0=\varnothing$. Set $X_i=X(A_i)$. Our successor requirement is
$$
 \begin{split}
 &X_{i+1}\cap V_{\eta_i+\omega}=X_i\cap V_{\eta_i+\omega},\\
 &\text{for each predense }D\in X_{i+1}\text{ of }Q_{<\gamma_i},
    \text{ some }d\in X_{i+1}\cap D\text{ satisfies }
                X_{i+1}\cap\bigcup d\in d .                         \tag{3}
 \end{split}
$$
Here $Q$ is the stationary tower on countable sets. The bounded ranks in the first line include the cut itself. We also use towers with specified supports, replacing $\bigcup d$ by the specified support.

Here is one extension step inside this successor construction. The current hull is $X=X(A)$ with $A\subset V_{\eta_{i+1}}$ countable. By (1),
$Y=X\cap V_{\eta_{i+1}}\prec V_{\eta_{i+1}}$ is countable. Choose $D\in X$ as in (3), and $\beta\in X\cap\gamma_i$ at least $\eta_i+\omega$ above all finitely many previously protected supports. Both belong to $Y$. By [Larson, Theorem 3.10 and Exercise 3.13](https://paulblarson.github.io/toronto_tower.pdf#page=9), there is a measurable $\zeta$ in $Y$, $\beta+\omega<\zeta<\gamma_i$, such that $D\cap V_\zeta$ is semiproper. To enforce the lower bound also reflect a dense set requiring supports reaching above it. All these assertions are local to $V_{\eta_{i+1}}$.

Apply [Larson, Lemma 3.5](https://paulblarson.github.io/toronto_tower.pdf#page=8) to the **countable** $Y$ in the ordinary membership language. Obtain a countable $Z\prec V_{\eta_{i+1}}$ extending $Y$, catching $D\cap V_\zeta$ and with $Z\cap V_\zeta$ end-extending $Y\cap V_\zeta$. To reduce the witness to countable size, take a countable elementary substructure of it containing every member of $Y$ and the caught condition, and every element of its countable trace on the support of that condition.

Put $A^+=A\cup (Z\cap V_\zeta)$, $X^+=X(A^+)$. Then
$$
                         X^+\cap V_\zeta=Z\cap V_\zeta .              \tag{4}
$$
For the nontrivial inclusion take a Skolem term from $X$ with an additional finite argument from $Z\cap V_\zeta$ and output below $\zeta$. Restrict its argument to tuples in $V_\zeta$ and give it a default value there whenever the output would be outside $V_\zeta$. This function is an element of $X$, by the expanded separation and replacement and the definability of the term. Its rank is below $\eta_{i+1}$, so it belongs to $Y\subset Z$. Evaluation at the indicated tuple lies in $Z$. This proves (4). Thus the witness to catching persists, and the trace below $\beta$ has not changed. In particular no form of the semiproperness lemma for uncountable starting sets is used.

Repeat the extension countably many times, scheduling all predense families of every intermediate trace on $V_{\eta_{i+1}}$. Every relevant predense family has rank below $\gamma_i+\omega$. Protect each new support by increasing the bound $\beta$ before the next step. The countable union of the parameter sets gives $A_{i+1}$, by finiteness of Skolem terms. This proves (3).

Let $X=\bigcup_{i<\Omega}X_i$. All the catches in (3) persist to $X$, because from the next successor onwards even $V_{\gamma_i+\omega}$ is protected. The values
$$
                         \theta_i=\operatorname{otp}(X\cap\eta_i)
$$
are countable by (1) and protection, strictly increasing since the cuts are in $X$, and continuous by (2) and protection. Moreover $X\subseteq\bigcup_i V_{\eta_i}$ by the finiteness of terms and Skolem closure. Hence the transitive collapse $P_0$ of $X$ has height $\Omega$, the $\theta_i$ form an actual club, and each of these ordinals is inaccessible in $P_0$.

## 5. Adding an upper part by indiscernibles

The height of $P_0$ prevents the desired forcing from being a set there. Add one new constant $b$ to the diagram of $X$. Give a formula $\varphi(b,\vec a)$ with $\vec a$ from $X$ its eventual truth value in $\mathcal A$ at $(\eta_i,\vec a)$. This stabilizes by §2 since any finite list of such parameters lies below a cut. Take the corresponding Skolem term model. This is an elementary extension of $X$. It is wellfounded, since the parameters in any countable descending sequence of terms all lie below a **single** cut, so the whole sequence would evaluate at one sufficiently late $\eta_i$ to a descending sequence of sets in $V$.

All elements of $X$ lie below $b$ in rank. Conversely suppose $\tau(b,\vec a)\in V_b$ in this model. Then for some sufficiently late $i$, $\tau(\eta_i,\vec a)\in V_{\eta_i}$. Call this value $z$. It is in $X$. Using $z$ itself as parameter below $\eta_i$ gives $\tau(\eta_j,\vec a)=z$ for every $j\ge i$, and so $\tau(b,\vec a)=z$. Consequently the transitive collapse $P$ of this model has
$$
                        b^P=\Omega,\qquad (V_\Omega)^P=P_0 .
$$
The new point is inaccessible in $P$ by its type. And $P$ satisfies ZFC with a proper class of Woodins by elementarity. In particular its upper part is already supplied by the one new point, without any upper Woodins assumed in the original hypothesis.

## 6. Recovering every real and assembling the generic

Write $\pi:X\to P_0$ for the collapse. For each $i$, (3) gives a $P$-generic $G_i$ for the countable stationary tower to $\pi(\gamma_i)$, by selecting $\pi(d)$ whenever $d\in Q_{<\gamma_i}\cap X$ and $X\cap\bigcup d\in d$. For any support in the hull the trace is countable and closed under every club-generating function in the hull on that support. Hence it belongs to every club in the hull. This implies upward closure, and intersections on joint supports of two selected conditions must be stationary since a disjoint club could otherwise be taken in the hull. All the relevant dense subsets in $P$ are in $P_0$ by rank. This verifies genericity.

For $r=e(\alpha)$ in $V$ take $\beta\in X$ with $\pi(\beta)=\alpha$ and $i$ large with $\beta<\gamma_i$. Use the two pieces of the partition on countable sets $z$ given by the $n$-th bit of
$$
                             e(\operatorname{otp}(z\cap\beta)).
$$
Take a common infinite support containing $\beta$ as a subset. The sequence of partitions lies in $X$, and the generic reads exactly $r$ from its collapse, since $\operatorname{otp}(X\cap\beta)=\alpha$. Discard nonstationary pieces. All actual reals therefore occur in these small extensions. A set $(V_\xi)^P$ for $\xi<\Omega$ has a wellordered enumeration in $P$ of length below $\Omega$. An actual subset is recovered from a real coding that ordinal and the membership bits, by wellfoundedness of the code. This proves clause 2, also for a prescribed finite tuple of bounded objects at once.

Apply [the generic assembly, §§3–4](separate-stationary-towers-and-one-random-array.md) in this transitive $P$. Briefly, the two-step orders $R_\theta$ at the inaccessible cuts embed completely in the later orders by preservation of countably coded maximal antichains of random forcing. At a limit cut any condition and any maximal antichain have bounded support, by regularity and the chain condition in $P$. Thus a coherent increasing sequence of generics induces a generic at the limit. To extend a bounded generic $F$ and include the next prescribed real, take a single $P[G_i]$ containing both. The quotient over $P[F]$ is small by the intermediate model theorem. At a later cut $R_\theta/F$ collapses all the relevant sizes to countable and absorbs that quotient by a complete embedding. One can label a maximal antichain in the collapse by all conditions of the small forcing and use the selected label as the starting condition of a generic meeting its countably many dense sets. This ensures completeness and injectivity. The actual quotient filter from $G_i$ extends to the required generic since the remaining dense families are externally countable. Iterate along the club to enumerate all actual reals. The same argument omits the random factor throughout. This proves the theorem.

## 7. Scope

This gives the exact real capture premise of the application to the classifier, §3 (earlier study outside this selection), with the same separate inputs there for the target closed class model. In particular it transfers any real-coded certificate of the indicated complexity obtained in $P[A][H]$, since the matrix uses just the common reals. The change of hypothesis concerns capture. It does not identify an arbitrary countable diagram with an inner class, and it does not obtain a sequence of this kind from a measurable strictly above the supremum of just $\omega$ Woodins.
