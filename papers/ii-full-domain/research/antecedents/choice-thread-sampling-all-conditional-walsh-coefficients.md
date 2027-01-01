# Sampling all conditional Walsh coefficients, including on an arbitrary board event

30 December 2026. In exact row averaging, each prescribed bounded test has the correct integral almost surely. Here one may test that same function **simultaneously against the full cylinder-generated product sigma algebra**, with arbitrary positions chosen after the sample. The test itself may be an arbitrary function of the entire board.

## 1. Statement

Let \(T=2^\omega\), \(X=2^T\), and let \(\rho\) be the invariant total Fubini board probability with autonomous completeness. Let \(\mu\) be any diffuse countably additive probability on all subsets of \(T\). Draw a field \(g(t)\) of boards from one board, with rows indexed by \(t\in T\). Let \(F:T\times X\to[-1,1]\) be arbitrary. For a finite \(I\subseteq T\) let
\[
                      \chi_I(z)=(-1)^{\sum_{x\in I}z(x)}.
\]
Almost surely in \(g\), for all finite \(I\) simultaneously,
\[
 \int F(t,g(t))\chi_I(g(t))\,d\mu(t)
     =\int \left(\int F(t,z)\chi_I(z)\,d\rho(z)\right)d\mu(t).
                                                               \tag{1}
\]

Consequently almost surely the same holds replacing \(\chi_I(z)\) by **any** bounded function of \((t,z)\) measurable for the product of the Borel input and the cylinder-generated sigma algebra on boards. One can also add any prescribed wellorderable family of input events to the input generators. In particular the selected product test can depend on the realized field. These statements hold for each prescribed wellorderable family of \(F\)'s simultaneously.

Here and below probability uniqueness on generated sigma algebras has its usual codewise reading if countable choice is unavailable. In particular the assertions cover any specified countable lists of coordinate indices and ordinary Borel codes there. We do not infer that an arbitrary evaluation at an input-dependent address is product measurable.

## 2. Proof

For each clopen cell \(C\subseteq T\) restrict both sides of (1) to the integral over \(C\), and let \(b_C(I)\) and \(a_C(I)\) be the resulting left and right values. The discrepancy
\[
                         e_C(I)=b_C(I)-a_C(I)
\]
uses only sample rows over \(C\). For each **fixed** \(I\) it is zero almost surely by row averaging, §3.

For every positive \(\varepsilon\), only finitely many \(a_C(I)\) can have magnitude at least \(\varepsilon\). Indeed for finite sets of indices the sum of squares is at most \(\mu(C)^2\), by Bessel for the Walsh system under \(\rho\), followed by Cauchy–Schwarz in \(t\). The sampled monomials \(\chi_I(g(t))\) are an orthonormal system under \(\mu\) almost surely by independent bits, §§1–3, applied to the transposed bit array. Thus almost surely only finitely many \(b_C(I)\) have magnitude at least \(\varepsilon\), by Bessel on \(1_CF(t,g(t))\). Only finiteness is needed, and this latter sum-of-squares bound may be taken to be \(\mu(C)\).

For disjoint cells \(C,D\), almost surely there is no \(I\) with both discrepancies nonzero. Indeed freeze the rows on \(C\) first. Almost surely there are finitely many \(I\) with \(|e_C(I)|\ge1/n\) for each \(n\ge1\). For those particular indices the independent rows on \(D\) give discrepancy zero almost surely. Intersect over \(n\), then integrate. This use of Fubini concerns the board copies only, never the pair \(\rho,\mu\).

Apply the disjointness conclusion simultaneously at all dyadic levels. For any \(I\), at most one cell at each level contributes to the discrepancy over the whole input. Hence simultaneously for all \(I\),
\[
            |e_T(I)|\le 2\max\{\mu([s]):|s|=n\}\qquad(n<\omega).
\]
The right side tends to zero by diffuseness and finite branching. This proves (1).

Apply (1) also after multiplying \(F\) by all basic input cylinder indicators and by all finite Boolean combinations of the additional input generators. This is allowed by wellordered completeness of board nullity. Expand the finite board patterns in Walsh monomials. We get equality of the finite signed measures on a generating family of rectangles, hence on the generated sigma algebra. Both measures are well defined even for the original arbitrary \(F\), by totality and bounded monotone convergence in each prescribed order. The assertion for bounded product-measurable functions follows.

