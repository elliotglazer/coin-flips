# Bare autonomous completeness and commutation on real quotients

30 December 2026. Unlike the all-probabilities result (earlier study outside this selection), this argument needs no elementary presentation, inspection theorem, real-witness selector or list of ordinal codes. Work with the total translation- and reindexing-invariant board probability \(m\), split Fubini and autonomous completeness of [parameter-uniform avoidance](scfa-homogeneity-transfer-parameter-uniform-avoidance-for-sampled-hits.md), denoted P. Write \(G=2^T,\ T=2^\omega\).

## 1. The claims

Let \(S\) be any image of a subset of \(\kappa\times T\) for some ordinal \(\kappa\), and let \(\nu\) be a countably additive probability on all subsets of \(S\).

* If \(\nu\) has self-Fubini, then **\(\nu\) commutes with \(m\)**.
* With no self-Fubini assumption on \(\nu\), commutation with \(m\) is equivalent to commutation with **some** point-null image law of \(m\) on \(T\). In particular commutation with the total fair stream law suffices.

Here commutation means equality of the two iterated integrals on every event, hence on all bounded functions. It suffices to prove the following null-section assertion:
\[
 \left.\begin{array}{l}
     N_s\subseteq G,\quad m(N_s)=0\quad(s\in S)
 \end{array}\right\}
 \quad\Longrightarrow\quad
        \nu\{s:x\in N_s\}=0\quad\text{for }m\text{-almost every }x. \tag{1}
\]

Indeed, given a bounded test \(f(x,s)\), pack independent boards \(x_n\) into \(x\) by reindexing. For fixed \(s\), the dyadic-length averages of \(f(x_n,s)\) converge almost surely to \(m(f(\cdot,s))\), by the variance bound, Chebyshev and summability. Take the failures as \(N_s\). By (1) one can choose a sequence correct for \(\nu\)-almost all \(s\), and also correct for the single test \(v(y)=\int_S f(y,s)\,d\nu(s)\). Integrating those averages in \(s\) gives commutation by bounded convergence.

## 2. Acyclic relations with large successor sets

First assume that \(S\) is an image of \(T\), say under \(q:T\to S\), and that \(\nu\) has self-Fubini. Suppose (1) fails. Choose \(\delta>0\) such that with positive probability in \(x\) the set \(\{s:x\in N_s\}\) has \(\nu\)-measure at least \(\delta\). On one input board \(y\) pack countably many independent \(x_n\) and put
\[
              B(y)=\{s:(\exists n)\ x_n\in N_s\}.
\]
Almost surely \(\nu(B(y))\ge\delta\), by independent repetition. For each fixed \(s\), the event \(s\in B(y)\) is null.

Now use independent board rows \(g_j\) for \(j\in T\). By autonomous completeness almost surely
\[
                    \nu(B(g_j))\ge\delta\qquad\text{for every }j .
\]
At the same time the directed graph on \(T\) with edges
\[
                          j\longrightarrow i
                \quad\Longleftrightarrow\quad q(i)\in B(g_j)
\]
almost surely has no finite directed cycle, including no loops.
 This is exactly P §4, using the null test at row \(j\) specified by \(q(i)\). A shortest cycle has distinct vertices. The tests may depend arbitrarily on the labels.

Fix such an array. Form the directed relation on \(S\) by
\[
                    s\longrightarrow t
            \quad\Longleftrightarrow\quad
                (\exists j)\ [q(j)=s\ \land\ t\in B(g_j)].
\]
There is no finite directed cycle here either. Along a proposed cycle choose finitely many witnessing \(j\)'s, one per edge. They give a cycle in the first graph, because the test of the next vertex uses **only its image** under \(q\). No section of \(q\) is needed. Every successor set \(R_s\) has \(\nu\)-measure at least \(\delta\).

This is impossible. Sample \(n\) points of \(S\) under the iterated product of \(\nu\). Every induced finite graph has a sink, so at least one sample has no edge to any of the others. Repeated samples cause no problem since there are no loops. For each given position, the probability of having no such edge is
\[
                 \int_S (1-\nu(R_s))^{n-1}\,d\nu(s)
                                   \le(1-\delta)^{n-1}.
\]
Self-Fubini permits placing this position outermost by adjacent interchanges. Thus \(1\le n(1-\delta)^{n-1}\), a contradiction for large \(n\).

For general \(S\), partition it according to the least ordinal occurring in a presentation of the point. Wellordered completeness of \(\nu\) follows from self-Fubini by comparing the first-hit indices of two independent samples, as in P §2. Thus \(\nu\) is concentrated on the countably many positive pieces. Its normalized restriction to each is self-Fubini and that piece is an image of \(T\), by extending the partial map with a default. Apply (1) separately to the positive pieces. This proves the first claim.

## 3. A single stream test suffices

Now take any \(\nu\) as in §1. Suppose that \(\lambda\) on \(T\) kills points, is an image of \(m\), and commutes with \(\nu\). If (1) fails, construct \(B,g_j,\delta\) as before, so \(\nu(B(g_j))\ge\delta\) at every \(j\) almost surely. Apply P (1) to the single sampler returning the singleton of a \(\lambda\)-sample. Using the null tests \(s\in B(g_j)\) gives, almost surely,
\[
                  \lambda\{j:s\in B(g_j)\}=0
                                      \quad\text{for every }s\in S .
\]
In detail, apply P to the real parameter in the presentation at each fixed ordinal, with empty events at unused parameters. Then use wellordered completeness of \(m\), with no analogous requirement on \(\nu\).

For a fixed array with both properties the relation \(s\in B(g_j)\) contradicts commutation of \(\lambda\) and \(\nu\). This proves sufficiency. Necessity follows immediately by pushing \(m\) forward, and the fair stream is a point-null image by restricting to countably many bits.

The argument does not establish commutation between two arbitrary point-null total laws. It shows in particular that any failure with the board against a law on a real quotient must already be visible against every point-null sampled real law, and that such a failing law cannot have self-Fubini.
