# Finite orbit quotas and a relative gap

1 January 2027. Working arguments for the full-domain paper. The first adapts the [finite allocation for I](https://github.com/elliotglazer/coin-flips/blob/4bc54d807bc8760a9c54e8f856afce2ad10ad044/verification/ORBIT.md). The second replaces several inputs of the [countable-cube proof](../research/antecedents/spreadability.tex) by calculations with three finite groups.

## Tightness at a partition

Write $s=\sum_i d_i$ for the sum of the limiting row frequencies in a countable partition. The respective binary trials give the values $d_i$. Simultaneous convergence follows from countable closure of the qualitative null ideal. If $s<1$, choose $K$ so that
\[
 r=\sum_{i<K}d_i,\qquad (s-r)/(1-r)<1/4.
\]
A sequence of labels with those frequencies has a first coordinate $m$ with label $i\ge K$. Its class is $(m,i)$. Under permutations of the first $n$ positions, the fraction with this class converges to $r^m d_i$, by sampling without replacement. The total of these limits is less than $1/4$, yet the classes cover. This loss of mass gives a compression. A quota $2r^m d_i+2^{-e(m,i)-2}$ with an injection $e$ into $\omega$ leaves room for two targets per source in every finite orbit, eventually for every fixed class. Allocate inside increasing finite orbits, never retracting old assignments, and subdivide by the first implementing permutation. On passing to arbitrary arrays use the same permutation on every point of a label fiber. One copy misses an entire orbit section, since the second copy provides an omitted point on every orbit. The six-track comparison from I kills its range defect, and countable closure kills its saturation.

Integrating the limiting frequencies before this step would require convergence under a merely finitely additive function. Almost sure convergence alone cannot justify that step.

## Three finite subgroups

Work over $K=\mathbb F_8=\mathbb F_2[d]/(d^3+d+1)$, $R=K[t]$. Put
\[
 U=I+K e_{12},\quad V=I+K e_{23},\quad W=I+tK e_{31},
 \qquad \Gamma=\langle U,V,W\rangle .
\]
Each pair generates a Heisenberg group of order $8^3$ with central commutator the remaining off-diagonal entry. For the first two the commutator of parameters $a,b$ is $ab$ in entry $13$. In the other two cases one factor of $t$ is present in the central entry. The grade in $t$ leaves the finite multiplication table unchanged.

In any unitary action let $P_i$ average over subgroup $i$ and $D_i=1-P_i$. For a pair, on a central character summand with nontrivial character, $P_i h P_i=0$ for every nonidentity $h$ in subgroup $j$. Conjugating $h$ by the first subgroup and averaging inserts the mean of a nontrivial character. Thus $P_iP_jP_i=P_i/8$. On the trivial central character the projections commute. Consequently
\[
 \operatorname{Re}\langle D_i f,D_jf\rangle\ge
 -8^{-1/2}\|D_i f\|\|D_j f\|.
\]
Check the complement step in the span under the finite pair group. On a nontrivial sector let $c=8^{-1/2}$, take an orthonormal basis $e_l$ of the first projected space, and $f_l=P_j e_l/c$. These vectors are orthonormal with overlaps $c\delta_{lm}$, and span the second space by the reverse identity. The two orthogonal complement lines in each resulting two-plane have absolute overlap $c$. On the orthogonal remainder both complements act as identity. Finite sectors may be combined by Cauchy–Schwarz.

For $A=(P_1+P_2+P_3)/3$ this gives
\[
 \|(1-A)v\|^2\ge d\langle v,(1-A)v\rangle,\qquad
 d=(1-2/\sqrt8)/3>0 .
\]
Write $E(v)=\langle v,(1-A)v\rangle$. The inequality
$E(Av)\le E(v)-\|(1-A)v\|^2$ follows by positivity of $A$ applied to $(1-A)v$. Hence $E(A^nv)\le (1-d)^n E(v)$.
For bounded real functions on a probability space acted on by the group, the successive differences have summable $L^2$ norms by Jensen, hence summable pointwise absolute values almost everywhere. The limit $Jf$ is invariant, with the same integral as $f$ on every invariant measurable set. Remove the countable saturation of any failure set. Applying the same argument on each invariant set gives an exponential bound on $J[(A^nf-Jf)^2]$ relative to $J[f^2]-(Jf)^2$.

If $J\mathbf1_E=J\mathbf1_F$, split the free part by a fixed subgroup involution. Choose the lexicographically smaller marker in each pair. Bisect each of the sixteen paired event cells by ordered marker cylinders using their conditional weights $J$. The largest conditional cylinder weight must tend to zero. This follows in each intended application from an independent or mixing ordinary marker process, with deterministic weights. The neighborhood growth and augmenting path estimates of I now hold with $J$ in place of its scalar probability, simultaneously on the countably many sets of the matching algorithm. Orbit-separating binary markers suffice to color paths even if the entire board cannot be injected into the reals.

## Infinite-order test

With $u,v,w$ the three generators of parameter 1 the matrix $h=uvw$ has diagonal $1+t,1,1$, all principal two-row minors 1, and determinant 1. Its characteristic polynomial is
\[
 (z+1)^3+t z^2.
\]
It has no root of unity, since $t$ would then be algebraic over the finite field. Thus $h^k-h^\ell$ is nonsingular over $K(t)$ when $k\ne\ell$. The same element works in the shift action on row indices and in the affine action on $K$-valued bilateral streams. For the latter, solve scalar finite recurrences separately on each orbit with zero starting values and then use the adjugate. The pair $(a+h^k u,a+h^\ell u)$ of outputs of independent Haar inputs is jointly Haar on the full product by commutation of the two laws. This gives the required conditional mass for arbitrary event indicators.
