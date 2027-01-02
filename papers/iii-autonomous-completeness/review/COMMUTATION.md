# Commutation on positive pieces and repeated covers

These are new arguments continuing [the check of A2](REVIEW-A2.md), A18–A19. References to III are to the [D2 assembly](REVIEW-D2.md), in particular applications lines 103–205 and 815–1019. The starting point is the union-of-hits construction of III, Theorem 21.3. The stabilization argument below also uses the expected increment idea of II, applications lines 117–164, SHA-256 fa25a9af2059aac709afd7081fbda9a19027790d273b32f3df230c900cc3d845. These refinements are separate from the scope of D2.

Use the notation of III. Write $T=2^\omega$, $X=2^T$, let $\mu$ be a Fubini measure on $X$ and let $\tau$ be its countable marginal. Take any countably additive probability $\nu$ on the full power set of a set $S$. For $C\subseteq S$ of positive mass write $\nu_C$ for normalized restriction. All integrations are on full domains.

## 1. An obstruction on every positive part of one set

No autonomous completeness is needed for this step.

**Claim.** If $\mu$ and $\nu$ fail to commute, there are a fixed $C\subseteq S$ of positive $\nu$-mass and a relation $R\subseteq X\times C$ such that
\[
 \mu\{x:(x,s)\in R\}=0\quad(s\in C),\qquad
 \nu_C\{s:(x,s)\in R\}=1\quad(x\in X).
\]
Thus the two iterated integrals are identically separated after restricting only the second law. The same statements hold with the same $R$ restricted to any positive $D\subseteq C$.

**Proof.** There must be $\mu$-null sets $N_s$ for $s\in S$ such that $H(x)=\{s:x\in N_s\}$ has positive $\nu$-measure with positive $\mu$-probability. To see the contrapositive for a bounded function $0\le f\le1$, pack a sequence of independent fields $x_n$ into one $x$. At fixed $s$ the empirical means of $f(x_n,s)$ at lengths $2^k$ converge to $\int f(y,s)\,d\mu(y)$ outside a $\mu$-null set of $x$, by the summable variance bound. If all such families of null sets give almost surely null parameter sets, fix one sequence giving this convergence for $\nu$-almost every $s$ and the correct averages of $y\mapsto\int f(y,s)\,d\nu(s)$. Integrate the first convergence by bounded convergence and interchange only the finite sums. This proves commutation.

For a packed sequence $y=(y_n)$ put
\[
  B(y)=\bigcup_{n<\omega} H(y_n),\qquad
  a_m=\int\nu\left(\bigcup_{k<m}H(y_k)\right)d\mu(y).
\]
The numbers $a_m$ increase and are bounded by one. At any fixed $n$, for independent $y,z$ the expected value of
\[
  \nu\left(H(y_n)\setminus\bigcup_{k<m} H(z_k)\right)
\]
equals $a_{m+1}-a_m$. This uses only a fixed coordinate injection of $m+1$ disjoint identically distributed raw fields. In particular $\nu(H(y_n)\setminus B(z))$ has expectation zero. Take the countable union over $n$, then exchange $y$ and $z$, to obtain
\[
             \nu(B(y)\triangle B(z))=0
                          \quad\text{almost surely in }(y,z).
\]
No interchange with $\nu$ is used. The variable $\nu(B(y))$ is positive with positive probability since $H(y_0)\subseteq B(y)$. By the section identity for $\mu$ fix $y^*$ with $C=B(y^*)$ positive and $\nu(C\setminus B(z))=0$ for almost every $z$. On those $z$ take $R_z=C\cap B(z)$ and elsewhere take $R_z=C$. For any fixed $s\in C$ the section in $z$ is contained in the common exceptional null set together with the countable union of the events $z_n\in N_s$. This proves the claim. Restriction to any positive subset of $C$ preserves both conclusions. $\square$

Consequently, if every positive $C$ contains a positive part $D$ on which $\nu_D$ commutes with $\mu$, the original laws commute. It is unnecessary to choose a covering sequence of such parts.

## 2. A stronger cover criterion

Assume autonomous completeness. A set is small when it does not map onto $T$. Suppose every $\nu$-positive subset of $S$ contains a $\nu$-positive subset $D$ which is a union $\bigcup_{i\in T}D_i$ of small sets. Only one such presentation at a time will be used.

* If the two orders of integrating $\nu$ against itself have the same null sets, then $\nu$ commutes with $\mu$.
* For arbitrary $\nu$ satisfying the positive-piece hypothesis, commutation with $\mu$ is equivalent to commutation with $\tau$, and also to commutation with some diffuse sampled law on $T$.

Both conclusions include the corresponding assertions of III, Theorem 21.3. In the first, equality of the two $\nu,\nu$ integrals suffices for equality of null sets. No separating example between these hypotheses is claimed.

To prove the first, take $R,C$ from §1 and fix one such $D\subseteq C$ with its cover. Restrict $R$ to $D$. Equality of the null sets of the two orders for $\nu,\nu$ passes to $\nu_D,\nu_D$ by testing subsets of $D^2$ and normalizing.

Take independent raw fields $(g_t)_{t\in T}$. For each $i$ the test
\[
                    R_{g_t}\cap D_i\ne\varnothing
\]
is null in a fresh field, by III's small union theorem applied to $D_i$. The corollary on cycles of null tests gives one array with no loops and no directed two-cycles for the arrows $t\to i$ defined by these tests. Define on $D$
\[
                 U_s=\bigcup_{t:\,s\in D_t}R_{g_t}.
\]
For each $s$ this is $\nu_D$-conull by §1. If $u\in U_s$ and $s\in U_u$, take witnesses $t,i$ respectively. Then $t\to i$ and $i\to t$, impossible even if $t=i$. Thus the relation $u\in U_s$ has one iterated integral one and the other zero. This contradicts equality of null sets. No higher products of the second law are needed.

For the second assertion take a diffuse sampled law $\lambda$ commuting with $\nu$. It still commutes with $\nu_D$. For each $i$ the event that the displayed test above succeeds for some $t$ is null by autonomous completeness. A successful $t$ is a singleton certificate. Applying III's certificate theorem to the singleton of a $\lambda$-sample gives one array for which
\[
                \lambda\{t:s\in R_{g_t}\}=0
                             \quad\text{for every }s\in D.
\]
Every row over $t$ has $\nu_D$-mass one, again contradicting commutation. Conversely commutation with $\mu$ passes to its images, including $\tau$.

For the first assertion there is another immediate extension. Suppose $S$ is a well-ordered union of sets each individually admitting such a cover, without any supplied choice of their presentations. Equal null sets for the two orders imply well-ordered null completeness of $\nu$ by the first-index comparison in III, Lemma on well-ordered unions. Thus every positive subset must meet one piece in a positive set. Restrict that single cover and apply the first assertion. The argument does not require a simultaneous family of presentations.

## 3. Repeated real-indexed unions without a choice of inner covers

Still assume autonomous completeness. For a diffuse sampled law $\lambda$ on $T$, let $P_\lambda$ be the following assertion about $S$. For every family of $\mu$-null tests $N_s$ we have almost surely
\[
   \lambda\{t:g_t\in N_s\}=0 \quad\text{for all }s\in S.
\]
Here $(g_t)_{t\in T}$ is a raw array of whole fields. If $P_\lambda$ holds on $S$, then for any probability $\nu$ on $S$, commutation with $\lambda$ implies commutation with $\mu$. Indeed apply $P_\lambda$ to the null sections in §1, using empty sections off $C$. On one fixed good array the relation $(t,s)\mapsto\mathbf 1_R(g_t,s)$ contradicts commutation with $\nu_C$. More generally it suffices that every positive subset contain a positive piece with $P_\lambda$.

Singletons satisfy $P_\lambda$ by autonomous completeness. The property is inherited by subsets and images by extending tests or pulling them back. It is closed under unions indexed by a small set by the small union theorem on the raw array.

For $\lambda=\tau$ it is also closed under **unions indexed by $T$**. Let $S=\bigcup_{i\in T}S_i$ and assume $P_\tau$ separately on each $S_i$. For a given family $N_s$, let
\[
 K_i=\{h=(h_v)_{v\in T}:\exists s\in S_i\quad
                         \tau\{v:h_v\in N_s\}>0\}.
\]
Each $K_i$ is null by the hypothesis on $S_i$. Pack a raw array $g_{u,v}$ by interleaving $u,v\in T$. At fixed $i$ the event that some row $(g_{u,v})_v$ belongs to $K_i$ is null by autonomy, with a singleton certificate at each successful $u$. Use the certificate theorem for the singleton of a $\tau$-sample to get almost surely
\[
      \tau\{u:(g_{u,v})_v\in K_i\}=0
                              \quad\text{for every }i .
\]
For such an array and each $s$, take any one $i$ with $s\in S_i$. For almost all $u$ the $\tau$-measure of the bad $v$ is zero. The split identity of $\tau$ under interleaving is precisely $P_\tau$ on $S$. This argument uses only the specified outer family $(S_i)$ and its hypotheses separately. In particular one can take a real-indexed family of individually real images without specifying simultaneous parametrizations of those images. Any well-founded iteration of the two union operations also preserves $P_\tau$, by induction.

For arbitrary diffuse sampled $\lambda$ one may instead use successive finite products. If $P_\lambda$ holds on every $S_i$, the same two-level argument gives $P_{\lambda\otimes\lambda}$ on the union, with the two arguments coded by one real. More generally one may use a single $\lambda$ on the outer labels and the same fixed power $\lambda^{\otimes d}$ on the inner labels, giving $P_{\lambda^{\otimes(d+1)}}$. Each power is a sampled diffuse law by taking independent samples on disjoint raw inputs and coding the tuple by a single real. Commutation of $\nu$ with $\lambda$ implies commutation with each finite power by moving the $\nu$ integral past one $\lambda$ integral at a time. If needed, a smaller exponent can be increased to any fixed larger finite one by applying the same argument with the very same piece at every outer label. Thus a bounded finite number of real-indexed union steps, with small unions between them, suffices for the single diffuse sampler criterion. No splitting property of the supplied $\lambda$ has been assumed.

## 4. Limitations

The proof of $P_\tau$ cannot extend to arbitrary parameter sets. For $S=\mathcal P(T)$ take a fixed stream projection $p:X\to T$. For $\tau$-null $s$ put $N_s=p^{-1}(s)$ and use the empty test otherwise. For each fixed $v$ the entire array $(p(g_t))_t$ misses $v$ almost surely by autonomous completeness. Integrating an independent $v$ with law $\tau$ shows that the range $s_g=\{p(g_t):t\in T\}$ is $\tau$-null almost surely. For such $g$ the test $N_{s_g}$ is hit on **every** row. This disproves $P_\tau$ on this domain. It does not itself give a noncommuting probability.

The proof of §3 supplies the test for an already commuting stream law. It does not produce the graph argument of §2 on all the newly covered domains. In particular it does not turn arbitrary self-Fubini probabilities into sampled laws or show that all self-Fubini probabilities commute. The conclusions above use no choice beyond ZF.
