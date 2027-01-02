# Simultaneous splitting of unsampled laws under support bounds

30 December 2026. The sampling grid (earlier study outside this selection) permits arbitrary real-indexed families of diffuse **sampled** laws. Here is a different criterion for possibly unsampled laws, and a localization necessary for failure without the criterion. It uses [the small-union theorem](../../orderable-images/finite-changes-and-null-subgroups.tex) and [the disjoint-cell argument](choice-thread-no-maximal-orthonormal-or-independent-family.md).

Work with the invariant total Fubini law \(\rho\) on boards \(b\in 2^T,\ T=2^\omega\), with autonomous completeness. A set is small when it does not surject onto \(T\). Every small union of \(\rho\)-null events is null by the cited theorem. Small sets are closed under small unions.

## 1. Criterion

Let \(\lambda_i\), \(i\in I\), be any family of finite signed countably additive measures on the whole power set of \(T\) with diffuse total variations. Suppose for each \(A\subseteq T\) that
\[
                      \{i:\lambda_i(A)\ne0\}\text{ is small}.       \tag{1}
\]
Then almost surely
\[
            \forall i\quad \int s_b(t)\,d\lambda_i(t)=0,
                     \qquad s_b(t)=(-1)^{b(t)}.                    \tag{2}
\]
No orientation or cardinal bound on \(I\) is assumed.

For fixed cell \(D\) and fixed \(i\), the integral restricted to \(D\) vanishes almost surely by finite partition flips. Indeed the mixed second moments between cells vanish and the sum of the squares is bounded by \(|\lambda_i|(T)\) times the maximum cell variation, which tends to zero for the dyadic partitions. The support of all restricted integrals at a fixed board is small by applying (1) to the two sign pieces of \(D\). Thus for disjoint dyadic cells the two supports are disjoint almost surely. Freeze the first and apply small-union completeness over its actual support to the second, then use Fubini. Hence on a common conull event each \(i\) receives at most one nonzero contribution at each level. The bound by the largest individual cell variation goes to zero for that \(i\). A uniform mesh bound over indices is unnecessary.

In particular if \(\mu_i\) are arbitrary diffuse total probabilities and \(\mu\) is one further such law, and for every event \(A\) only a small set of \(\mu_i\)'s disagree with \(\mu\) there, then almost every board splits every \(\mu_i\) exactly. Apply (2) to \(\mu_i-\mu\) and the individual calculation to \(\mu\). One example uses an arbitrary indexed orthonormal family \((e_i)\) of bounded real functions orthogonal to the unit in \(L^2(\mu)\), with \(|e_i|\le1\), and densities \(1+e_i\). Condition (1) follows by Bessel on every indicator. Neither representatives of the functions nor samplers of the measures need to be chosen simultaneously.

## 2. Necessary local multiplicity without (1)

Keep the measures and drop (1). Let \(a_D(b,i)=\int_D s_b\,d\lambda_i\), and \(A_D(b)=\{i:a_D(b,i)\ne0\}\). Almost surely the following holds for every finite disjoint list of dyadic cells \(D_0,\ldots,D_n\) with \(n\ge1\):
\[
 \text{if }\bigcap_{j\le n} A_{D_j}(b)\ne\varnothing,\quad
          \text{then }\bigcap_{j<n} A_{D_j}(b)
                                    \text{ surjects onto }T.      \tag{3}
\]
Indeed freeze the cells before the last. If the displayed earlier intersection is small, all these indices have zero final contribution almost surely. Integrate and take the countably many lists.

The same statement allows restricting the earlier intersection by any one prescribed constraint on indices using only the exterior of \(D_n\), provided the common witness satisfies that constraint too. For the proof use this restricted set at the freezing step. This includes any prescribed wellorderable collection of such tests simultaneously by wellordered completeness. In particular one may impose any finite collection of rational interval constraints on values of the measures and on the signed integrals over dyadic cells outside \(D_n\).

If \(a_T(b,i)\ne0\), then for each integer \(m\), all sufficiently fine dyadic partitions have at least \(m\) cells with nonzero contribution for this same \(i\). Otherwise the bound by \(m\) times the largest cell variation would force zero. Thus a failure of simultaneous splitting for an arbitrary family requires not merely isolated exceptional parameters. It requires arbitrarily long finite lists of disjoint nonzero contributions for a common parameter, with every proper sublist admitting a set of matching parameters that surjects onto \(T\), even after the indicated rational restrictions. This does not eliminate the case of completely arbitrary real-indexed unsampled laws.

## 3. Coordinate consequence

The small-union argument also strengthens the coordinate obstruction (earlier study outside this selection). In §2 there, it suffices that every output support be small, even when it is not wellorderable. Equivalently every point-separating family of additive scalar functionals on the indicated \(L^p\) space has some vector with a support surjecting onto \(T\). The same strengthening applies to §4 of the orthonormal-family note.
