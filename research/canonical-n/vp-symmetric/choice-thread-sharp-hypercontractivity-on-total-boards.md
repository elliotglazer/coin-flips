# Sharp hypercontractivity for arbitrary events of noisy total boards

30 December 2026. In the setting of N (earlier study outside this selection), write \(G=2^T\) and let \(X\) be a fair board of total law \(m\). This proof uses the translation, reindexing and Fubini properties. It needs no cylinder-density hypothesis for \(L^2(m)\), and no autonomous completeness.

## 1. Statement

At each \(t\in T\) let \(p_t\in[0,1]\). On an independent bank of streams \(U_t\), interpreted in binary, form
\[
      Y(t)=X(t)+1_{\{U_t<p_t\}}\pmod 2,\qquad
      \rho=\sup_t|1-2p_t|,\qquad q=1+\rho .
\]
Then for arbitrary nonnegative functions of the **whole words**
\[
                 E f(X)g(Y)\ \le\ \|f\|_{L^q(m)}\|g\|_{L^q(m)} .     \tag{1}
\]
In particular, if \(A,B\) are arbitrary old board events,
\[
               \Pr[X\in A,\ Y\in B]\le (m(A)m(B))^{1/q}.
\]
The exponent \(q\) in (1) is the best common norm exponent. The theorem also applies directly to noise of constant dyadic bias obtained by a finite bit table. The bank version is proved separately, so no identification of two full-event laws from their one-coordinate frequencies is assumed.

First prove (1) for constant dyadic \(0<p<1/2\) and finite table noise. The cases \(0,1/2,1\) for finite tables are immediate. Larger biases are reduced to smaller ones by complementing the second board. It suffices to prove the estimate for bounded nonnegative functions by truncation.

## 2. The finite cube facts

On a finite fair bit cube, the operator \(P_\rho\) of independent bit changes with probability \(p=(1-\rho)/2\) satisfies
\[
        |\langle a,P_\rho b\rangle|\le\|a\|_q\|b\|_q,\qquad
        0<\rho<1,\quad q=1+\rho .                                  \tag{2}
\]
For one bit take absolute values and use Cauchy–Schwarz on the constant and linear coefficients with weights \(1,\rho\). For a nonnegative function with values proportional to \(1\pm t\) this reduces to
\[
      \left(\tfrac12((1+t)^q+(1-t)^q)\right)^{2/q}
                              \ge 1+(q-1)t^2,\qquad |t|\le1 .
\]
The second derivative on the interior is at least \(2(q-1)\). Indeed, writing \(B=E(1+t\epsilon)^q\) for a fair sign \(\epsilon\), differentiating \(B^{2/q}\) gives a nonnegative square term and
\(2(q-1)B^{2/q-1}E(1+t\epsilon)^{q-2}\ge 2(q-1)\) by convexity of \(s^{(q-2)/q}\). The endpoint follows by continuity. For products apply the bilinear inequality to the sections in the last factor, then to their norms on the other factors. This proof of tensorization also works for arbitrary old functions on any finite list of independent total-law pairs with the common bound (2), using Fubini.

Now use a cube with \(N=2^r\) coordinates, \(r\) sufficiently large, and write \(K_k\) for convolution with the uniform sphere of weight \(k=pN\). Write \(D\) for multiplication by the total parity character. In operator norm on the finite \(L^2\) spaces,
\[
                  K_k=P_\rho+(-1)^k D P_\rho D+o(1).                \tag{3}
\]

To verify this, a Walsh character supported on \(j\) coordinates has eigenvalue \(\lambda_j\) under \(K_k\), the expected parity sign on those positions in a uniform \(k\)-subset. We have \(\lambda_{N-j}=(-1)^k\lambda_j\). For fixed \(j\), sampling without replacement tends to independent Bernoulli sampling, so \(\lambda_j\to\rho^j\). For \(L\le j\le N/2\), pair \(L\) of the marked coordinates with distinct unmarked coordinates. Any split pair of the sample cancels the parity by the uniform swap inside it, so \(|\lambda_j|\) is at most the probability of no split. For fixed \(L\) this tends to \((p^2+(1-p)^2)^L\), uniformly in this range of \(j\). Letting \(L\) increase gives a uniform comparison to \(\rho^j\) on the lower half. Complementing gives the upper half, proving (3) because the two comparison eigenvalues are \(\rho^j\) and \((-1)^k\rho^{N-j}\).

The same proof at \(k=N/2\) gives
\[
                 K_{N/2}=\Pi_0+\Pi_N+o(1),                         \tag{4}
\]
where the two projections are onto constants and total parity. Here \(N/2\) is even. The parity term in (3) cannot simply be dropped in operator norm.

## 3. Random orbits

Independently of \(X\), sample \(r\) fair boards \(V\), so each column \(V(t)\) is one of \(N\) patterns. For every truth table \(h\) on these patterns put
\[
                X_h(t)=X(t)+h(V(t)),\qquad a(h)=f(X_h).
\]
Use \(b(h)=g(X_h)\) as well. Thus \(a,b\) are functions on the finite cube of all truth tables. For any fixed \(h\) and any sphere element \(d\) of weight \(k\), the pair \(X_h,X_{h+d}\) has the desired noisy law.
 Indeed \(X_h\) is independent of \(V\) by conditional translation. The word \(d(V)\) has the specified finite-table law by N §1, using permutations of input patterns. When \(d\) has weight \(N/2\), the pair instead consists of independent fair boards.

For any fixed bounded \(u:G\to\mathbb R\), we have the following concentration in mean square:
\[
             2^{-N}\sum_h u(X_h)\ \longrightarrow\ E u(X).          \tag{5}
\]
Subtract the mean and write \(c(h)\) for the resulting centered readings. Independence at the balanced distance gives \(E\langle c,K_{N/2}c\rangle=0\). By (4),
\[
            E\|\Pi_0 c\|_2^2+E\|\Pi_N c\|_2^2
                          \le o(1)\,E\|c\|_2^2=o(1),
\]
proving (5). In particular the random orbit norms \(\|a\|_q,\|b\|_q\) converge in probability to the respective whole-board norms, by applying (5) to the \(q\)-th powers. The norms are uniformly bounded.

Applying (3) and (2), we obtain
\[
\begin{aligned}
 E f(X)g(Y)&=E\langle a,K_k b\rangle\\
            &\le 2 E\|a\|_q\|b\|_q+o(1)
             \ \longrightarrow\ 2\|f\|_q\|g\|_q
             \quad\text{as an upper bound}.
\end{aligned}
\]
The factor two comes from total parity. To remove it, apply this same bound to \(d\) independent copies with product test functions, reindexing \(T\times d\) as \(T\). The bias is the same on every copy and all events are allowed, so the constant is still two. Taking \(d\)-th roots and letting \(d\to\infty\) proves (1) exactly for constant finite-table noise.

## 4. Arbitrary biases and sharpness

A finite list of dyadic biases on specified address blocks is covered by the tensorization in §2, using unused padding outside each block. Enlarge the individual \(q\)'s to their maximum by monotonicity of probability norms.

For the stream implementation freeze all bits after the first \(b\) at all addresses. Whatever the frozen data, the remaining probabilities are dyadic with denominator \(2^b\), and within \(2^{-b}\) of \(p_t\) at each address by the uniform mesh of the equally spaced possible values. The output law at fixed tail is fair by translating \(X\) conditional on the noise, so both norms in (1) continue to use \(m\). Apply the preceding paragraph with \(q_b=\min(2,q+2^{1-b})\), integrate and let \(b\) tend to infinity. This is an argument by uniform bounds on the norms. It does not take limits of pointwise membership in the board events.

Sharpness follows already from a single site. Use \(1+a(-1)^{X(t)}\) and \(1\pm a(-1)^{Y(t)}\) with the better sign. The left side is \(1+|1-2p_t|a^2\), while the two norms at exponent \(s\) have product \(1+(s-1)a^2+o(a^2)\) as \(a\to0\). Therefore \(s\ge 1+|1-2p_t|\) is required at every \(t\).

Taking arbitrary bounded centered perturbations in (1) likewise gives
\[
          |\operatorname{Cov}(f(X),g(Y))|
                  \le \rho\,\sqrt{\operatorname{Var}f\operatorname{Var}g}.
\]
Indeed normalize to variance one and compare the quadratic coefficients for \(1+af\) and \(1\pm ag\). Truncation gives the estimate for all square-integrable functions, and the one-coordinate tests make it sharp.
