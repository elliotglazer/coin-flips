# The threshold for simultaneous integration over a class of masks

Working proof for Paper II, 2 January 2027. This strengthens the simultaneous integration argument. It yields an obstruction to disagreement of quotient laws even when the quotient does not have a power set. All class functions below are given by one formula with set parameters in the relevant expanded language.

Work in $\mathsf{CFP}$ with the set $T=2^\omega$ of all streams. Use $\tau$ for the stream law and $v$ for the law on boards on $T$. For a set $A$, the notation $2^A$ is the class of boards on $A$. Write $A^+=A\sqcup A\sqcup\omega$.

**Proposition.** If there is no definable surjection from $2^{A^+}$ onto $2^T$, the following two schemes hold.

1. For every uniformly definable family $(h_x:x\subseteq A)$ of bounded real functions on $T$, almost every real-site board $b$ satisfies, simultaneously for all $x\subseteq A$,

   $$
                 \int_T(-1)^{b(t)}h_x(t)\,d\tau(t)=0 .
   $$

2. For every set $Y$ and uniformly definable family of bounded functions $\phi_x(t,u)$ with $x\subseteq A$, $t\in T$ and $u\subseteq Y$, almost every board $Z$ on $T\times Y$ satisfies, simultaneously for all $x\subseteq A$,

   $$
     \int_T\phi_x(t,Z_t)\,d\tau(t)
       =\int_T\int\phi_x(t,u)\,dP_Y(u)\,d\tau(t).
   $$

Here a bound for a function can depend on $x$. If $A^+$ injects into $A$, these two schemes and the absence of a definable surjection from $2^A$ onto $2^T$ are equivalent. It is enough for the equivalence that $A^+$ be a surjective image of $A$, since preimages then also code $A^+$-boards by $A$-boards.

## Proof

Use the uniformly definable classes $D_w$ of signs constructed in Paper II, Lemma `rig:orth`, indexed by all $w\subseteq T$. Only two properties are needed. Each class is nonempty. A sign in one class is orthogonal in the $\tau$ inner product to every sign in each different class. These are proved there by the finite-support quotient of the group of binary triples, with no selection for all $w$.

Suppose (1) fails. Rescale the individual $h_x$ by dividing by the least positive integer bounding their absolute value. This preserves the event of nonzero correlation. Write $\sigma_b(t)=(-1)^{b(t)}$. There is an integer $k\ge1$ such that

$$
        p=v\{b:\exists x\subseteq A\
               |\langle\sigma_b,h_x\rangle|>1/k\}>0.
$$

Indeed these are a given increasing sequence of tests whose union is the failure event. For each fixed $w$ the following event in $b$ has probability at least $p$,

$$
      \exists x\subseteq A\ \exists f\in D_w\quad
              |\langle\sigma_b h_x,f\rangle|>1/k .
$$

To see this fix one $f\in D_w$ and translate the board by the set where $f$ is negative. By Fubini in $b,w$ there is a fixed $b$ for which the class $D$ of $w$ satisfying this display has positive $v$-measure.

For this $b$ define

$$
          F_x=\{w\subseteq T:\exists f\in D_w\
                       |\langle\sigma_b h_x,f\rangle|>1/k\}.
$$

Each $F_x$ is a finite set of size at most $k^2$. Indeed a longer finite list of distinct indices admits witnesses by finite induction. Their orthonormality contradicts the finite Bessel inequality since $\|\sigma_bh_x\|_2\le1$. Take a list of maximum length to obtain the set. Its range is uniquely determined even though the witnessing list may not be. We do not form a set of all $F_x$.

The positive class $D$ is the union of these finite sets. Take a longest finite list $r_0,\ldots,r_{m-1}$ for which the translates $r_j+D$ are disjoint. Such a list exists since $m\,v(D)\le1$. For any $w\subseteq T$, the translate $w+D$ intersects one of them, so

$$
              w\in L_{x,x'}=\bigcup_{j<m}(r_j+F_x+F_{x'})
$$

for some $x,x'\subseteq A$. Each $L_{x,x'}$ is a finite set. Each of its members is distinguished from the other members by finitely many bits at positions of $T$. For a given member take one differing position for each of finitely many rivals. A finite list of streams with their prescribed bit values can be coded by one stream, using a length prefix and interleaving. No order of the entire class of boards is used.

A board on $A^+$ codes $x,x'$ and this stream. Send it to the unique member of $L_{x,x'}$ matching the coded tests, or to the empty board if there is no unique match or the code is invalid. This is one definable class function onto $2^T$. Its parameters include the one board $b$, the integer $k$, the finite list of translates and the defining parameters of the functions. This proves (1) under the stated hypothesis.

To obtain (2), take independent arrays $Z,Z'$ and exchange their rows on a fresh real-site mask. At fixed arrays apply (1) to

$$
                      h_x(t)=\phi_x(t,Z_t)-\phi_x(t,Z'_t).
$$

For almost every mask the two exchanged integrals agree for every $x$. At fixed mask the exchange is a site permutation. Hence almost every original pair of arrays has this simultaneous agreement. Take one good section $Z'$. For each $x$ the left side of (2) is almost surely equal to its value at $Z'$, and integration in $Z$ identifies that value with the right side of (2). All $x$ share the same conull section. This argument uses a universal quantifier over the masks $x$, never a set of all their integrals.

Conversely, suppose some definable $F:2^A\to 2^T$ is onto. With $h_x=\sigma_{F(x)}$ every $b$ has correlation one with an indexed sign. For (2) take $Y=\{\ast\}$ and

$$
            \phi_x(t,u)=\mathbf 1_{\{u(\ast)=F(x)(t)\}} .
$$

At every array $Z$ there is $x$ coding its unique column. The left side is then one, the right side $1/2$. Thus both schemes fail, already on uniformly bounded tests. Finally an injection $A^+\to A$ gives a surjection of the corresponding board classes in the opposite direction by restriction. If instead $A\to A^+$ is onto, read boards on $A$ that are constant on the fibers, using the empty board as default. Either way the equivalence follows. $\square$

## Consequence for quasi-categoricity

Assume the hypotheses of Paper II, Theorem `rig:main` (a), and identify the two membership universes. Suppose an interpreted event $E$ on $Y$ has different probabilities. Then there is an $M$-definable class surjection

$$
                  2^{Y\sqcup Y\sqcup\omega}\longrightarrow 2^T .
$$

Indeed, otherwise no such map is available in $N$ either. An $N$-definition would translate to an $M$-definition using the membership isomorphism, since being a total surjection of the board classes is expressed with ordinary quantifiers once the graph formula is given. Apply (2) in both universes with $A=Y$ and the translated tests $\phi_x(t,u)=\mathbf 1_E(u+x)$. There are arrays $Z,Z'$ such that for every mask $x$ the $\tau$-average over $t$ of $\mathbf 1_E(Z_t+x)$ equals the $N$-probability, and the $\tau$-average of $\mathbf 1_{[E]}(Z'_t+x)$ equals the $M$-probability. The matrix

$$
                     (t,s)\longmapsto\mathbf 1_{[E]}(Z_t+Z'_s)
$$

is a set by Separation. Its two iterated stream integrals in $M$ give the respective probabilities because stream laws and all masks are shared. Fubini contradicts their inequality.

When $2^Y$ is a set, the domain $2^{Y\sqcup Y\sqcup\omega}$ is a set as well. Replacement and the missing power set of $T$ prohibit the surjection, recovering `rig:smallpower`. More generally one can use an $A$-board-indexed family covering all the translates of $E$ if the obstruction is known for $A^+$.

## Boundary

This gives an exact threshold for the two simultaneous schemes on padded sites. It is only a necessary condition for failure of probability agreement. A surjection does not give a counterexample to quasi-categoricity. In particular if $T$ injects into $Y$, restriction already gives such a surjection. This leaves open the case of a quotient strictly larger by injections than $T$. The result does not assume any classification of the elements of $Y$ by individual reals.
