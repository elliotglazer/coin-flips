# Agreement of orbit averages on the real sites

Working proof for Paper II, 2 January 2027. Theorem `rig:main` (a) identifies the membership structures and gives agreement for every interpreted event on the real sites. Corollary `rig:smallpower` uses simultaneous integration to handle every event on sites admitting a set of all boards. Here the site set $Y$ can be any set. The conclusion for an arbitrary $Y$ concerns the action of the masks on an agreed probability space.

## Orbit averages

Identify $M$ and $N$ as set universes. For a formula of $N$ use its interpretation on the $M$ side. Every fixed parameter is shared. Assume agreement on events on $T=2^\omega$, including interpreted events using other binders. Write $v$ for the real-site law and $\tau$ for the law on $T$ from the sites $\omega$. Agreement on all stream tests follows by placement. Bounded interpreted integrals against these laws agree by dyadic approximation. For an event definable only in $M$, the notation $v^M$ specifies which law is used.

Let $H$ be the class of boards on $Y$ under symmetric difference. Suppose it acts on the class of boards on $T$ by an $N$-definable action $(b,x)\mapsto b\cdot x$. For each fixed $x$ assume that this transformation preserves $v^M$ on all tests of $M$. For example if $q:T\to Y$ is onto, take $b\cdot x=b+q^{-1}[x]$. No representative of a given $y\in Y$ is selected.

**Proposition.** Let $(f_i:i\in I)$ be a uniformly $N$-definable family of bounded real functions on the real-site boards, with $I$ a set. Define

$$
 A_i^K(b)=\int f_i(b\cdot x)\,dP_Y^K(x),\qquad K=M,N.
$$

Then for $v^M$-almost every $b$ simultaneously for all $i\in I$, one has $A_i^M(b)=A_i^N(b)$.

**Proof.** At each fixed $b$ apply Theorem `rig:integrate` in $M$ to $\phi_i(t,x)=f_i(b\cdot x)$. For almost every array $Z$ on $T\times Y$ we have simultaneously for all $i$

$$
 \int_T f_i(b\cdot Z_t)\,d\tau(t)=A_i^M(b).
$$

Apply $M$-Fubini to this statement on $b,Z$, and fix one $Z$ for which it holds for $v^M$-almost every $b$. Although its selection used the $M$-law on $T\times Y$, the resulting array is a set and so is an available parameter in $N$. For this one $Z$ put

$$
 g_i(b)=\int_T f_i(b\cdot Z_t)\,d\tau(t).
$$

These are common interpreted functions. The left side defining the integral is a test on streams for each fixed $b$, and every dyadic comparison has the same probability in the two models.

For each fixed $x$, translation of the $Y$-board in the inner integral gives $A_i^M(b\cdot x)=A_i^M(b)$ pointwise. Since the action of $x$ preserves $v^M$, we have

$$
             \forall i\in I\quad g_i(b\cdot x)=g_i(b)
$$

for $v^M$-almost every $b$. This displayed assertion is now the interpretation of an $N$-test with parameters $x,Z$. Thus in $N$ it holds for each fixed $x$ for $v^N$-almost every $b$. Apply $N$-Fubini. For $v^N$-almost every $b$, for $P_Y^N$-almost all $x$, it holds simultaneously for all $i$.

For such $b$ and all $i$,

$$
\begin{aligned}
g_i(b)
 &=\int g_i(b\cdot x)\,dP_Y^N(x)\\
 &=\int_T\int f_i(b\cdot(x+Z_t))\,dP_Y^N(x)\,d\tau(t)\\
 &=A_i^N(b).
\end{aligned}
$$

The second equality is $N$-Fubini and the last is translation invariance. The event $\forall i\in I\ (g_i(b)=A_i^N(b))$ is an $N$-test. Transfer its probability one back to $M$ and use $g_i=A_i^M$ on the first common conull class. $\square$

## Consequences

For an $N$-definable event $F$ on the real sites consider

$$
                F_b=\{x\subseteq Y:b+q^{-1}[x]\in F\}.
$$

The two probabilities of $F_b$ agree for almost every real board $b$. This holds simultaneously for each member of a uniformly given set-indexed family of such events. In particular, for any bounded $N$-definable functions $u,f$ on real-site boards, the two laws on $Y$ give the same integral to the common function

$$
                  x\longmapsto\int u(b)f(b+q^{-1}[x])\,dv(b).
$$

Indeed, in each model integrate in the reverse order. The integrand on $b$ is $u$ times the corresponding orbit average of $f$. The proposition identifies these integrands almost everywhere in $M$, and the integral of the $N$-defined one is shared.

If $F$ is the test that $b$ belongs to the invariant domain of an equivariant decoder and that its decoded board belongs to a given event $E$ on $Y$, the orbit average on that domain is the native probability of $E$. Thus a positive domain recovers preservation on $Y$.

More generally, it suffices for the two native probabilities of $E$ to be the respective orbit averages of one fixed interpreted test on a common positive domain. No simultaneous decoding of all tests is needed.

## Why this does not yet remove the quotient hypothesis

The proposition gives equality for almost every coset in the stated sense, with an exceptional set that can depend on the family of tests. It does not give equality at $b=0$. If $Y$ does not inject into $T$, the coset of $0$ is itself null under $v$. In fact if $F$ consists only of direct codes of boards in $E$, the two orbit averages are automatically zero off this null class, regardless of their values on it.

Similarly the integral identity on products of two tests gives agreement on rectangles for the joint experiment $(b,b+q^{-1}[x])$ with an independent $Y$-mask $x$. It supplies no extension from rectangles to arbitrary interpreted joint tests. The joint test reading $E$ from the difference of the two arguments would already give the desired conclusion on $Y$. Neither such an extension nor a counterexample is claimed here.
