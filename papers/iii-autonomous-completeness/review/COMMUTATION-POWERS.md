# Commutation and repeated covers for an arbitrary sampled law

This addendum to [the positive-piece argument](COMMUTATION.md) removes the finite bound on the number of successive real-indexed unions in §3 there. The stronger statement is a limit of frequencies over finite powers. It does not assume that the sampling law is invariant under splitting. It uses the same Paper III D2, in particular the small union and certificate theorems in the [applications component](REVIEW-A2.md).

## 1. Vanishing in successive finite powers

Keep the notation of the preceding note and assume autonomous completeness. Fix a diffuse sampled law $\lambda$ on $T$. Write $\lambda^n$ for the law of $n$ independent samples, on the full power set of $T^n$. Use separate fields for these samples, so all the finite products obey the two section formulas.

For each $n\ge1$ and $\vec t\in T^n$ take a whole raw field $g^n_{\vec t}$. All positions of the entire array are disjoint, using the coding of a length and a finite list of reals by a real. Consider the following property of a set $S$, for every family of $\mu$-null tests $N_s$ indexed by $S$.
\[
 \tag{1}
 \text{Almost surely, for every }s\in S,\qquad
     \lim_{n\to\infty}\lambda^n\{\vec t:g^n_{\vec t}\in N_s\}=0.
\]

**Closure.** The property holds on singletons and is closed under subsets, images, unions indexed by small sets and unions indexed by $T$.

For a fixed test all the positions avoid that test simultaneously by autonomous completeness. Subsets and images follow by extending a family by empty tests or pulling it back. For a union indexed by a small set, the null failure events are subsets of the same raw array space, so the small union theorem applies.

Now let $S=\bigcup_{i\in T}S_i$, and suppose separately that (1) holds on each $S_i$. Given $N_s$ for $s\in S$, let $K_i$ be the event on a full array of fields that the convergence in (1) fails at some $s\in S_i$. Each $K_i$ is null. For $u\in T$ form the raw array
\[
 h(u)^n_{\vec t}=g^{n+1}_{(u,\vec t)}
             \qquad(n\ge1,\ \vec t\in T^n).
\]
The arrays $h(u)$ use disjoint groups of positions, each identifiable with a single raw field. For fixed $i$ the event that any $h(u)$ belongs to $K_i$ is null by autonomy. Each hit gives a singleton certificate. The certificate theorem, using the singleton of a $\lambda$-sample, implies almost surely
\[
 \lambda\{u:h(u)\in K_i\}=0 \qquad\text{for every }i .
\]
Fix such an array. Given $s\in S$, use just one $i$ with $s\in S_i$. For $\lambda$-almost every $u$ the numbers
\[
                 \lambda^n\{\vec t:g^{n+1}_{(u,\vec t)}\in N_s\}
\]
tend to zero. They lie in $[0,1]$. Integrating in $u$ gives the $(n+1)$-st frequencies in (1), which tend to zero by bounded convergence. The same original array works for every $s$. This proves closure.

Thus (1) persists through every well-founded iteration of the indicated unions. For example, take any ordinal rank, starting with small sets, and at each positive rank permit a union indexed by a small set or by $T$ of pieces belonging individually to earlier ranks. The pieces need no simultaneous presentations at their earlier ranks. The induction uses only their separate assertions (1).

## 2. Application

Suppose every positive subset of $S$ for the second law $\nu$ contains a positive subset $D$ satisfying (1). If $\nu$ commutes with $\lambda$, it commutes with $\mu$.

Otherwise choose the relation $R$ of §1 of [the preceding note](COMMUTATION.md), with its positive set $C$, and fix such $D\subseteq C$. Its normalized restriction $\nu_D$ commutes with $\lambda$ by restriction, and hence with every $\lambda^n$ by moving the $\nu_D$ integral past one of the $n$ integrals at a time. Apply (1) to the null sets
\[
                   N_s=\{x:(x,s)\in R\} \qquad(s\in D).
\]
Fix a good array. For each $n$ and each $\vec t$ the set of $s$ with $g^n_{\vec t}\in N_s$ is $\nu_D$-conull. The integral of the $n$-th frequency over $\nu_D$ therefore equals one by commutation. By (1) these same integrals tend to zero by bounded convergence. This is impossible.

The argument only requires that a null iterated integral with the $\lambda$ variable outermost stays null on moving this variable inside. Apply that implication to the complements of the success relations. It is inherited by every positive restriction of $\nu$, and the analogous implication with $\lambda^n$ follows by adjacent interchanges on nonnegative functions. For one interchange the null integral criterion follows from the indicator version by testing the positive set of the function.

In particular on a domain obtained by the union operations of §1, commutation against the board is equivalent to commutation against some diffuse sampled law on $T$. The converse is by projection to the stream law, as in III. No countably infinite interchange is invoked. The proof uses finite powers at unbounded lengths and ordinary bounded convergence at one fixed integral.

## 3. Why the hypothesis still matters

On $S=\mathcal P(T)$ the obstruction in §4 of the preceding note also disproves (1). Given the fixed projection $p:X\to T$, use the same tests $N_s=p^{-1}(s)$ when $s$ is $\tau$-null and the empty test otherwise. Almost surely the single range
\[
           \{p(g^n_{\vec t}): n\ge1,\ \vec t\in T^n\}
\]
is $\tau$-null, by avoiding each fixed stream simultaneously and integrating over that stream. For this value of $s$ every frequency in (1) is one.
