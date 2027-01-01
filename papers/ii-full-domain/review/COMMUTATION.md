# Trial laws, singularity and commutation

Supplementary consequence of the Paper II representation argument, 1 January 2027. This note uses the notation and conventions of its initial statement.

## A dichotomy for full board laws

Let $\nu,\eta$ be two board laws on the same splittable set $S$. They are equal or mutually singular. Indeed, if $\nu(E)\ne\eta(E)$, the event $A$ that the row-frequency of $E$ converges to $\nu(E)$ has $\nu$-probability one and $\eta$-probability zero by the trial strong law. There is no regularity or choice requirement on $E$. In particular absolute continuity in either direction is enough for equality.

If both laws are fair Fubini measures and distinct, the failure of commutation is maximal. Put
$$
 D=\{(x,y):x+y\in A\}.
$$
Every section in the first variable has $\nu$-probability one and every section in the second has $\eta$-probability zero. This uses translation invariance of each law separately. The two iterated integrals are therefore 1 and 0. Conversely equal laws commute by the board section formulas. Thus the fair Fubini measures supported on a given board coincide whenever both occur as pushforwards of the same total law with full self-Fubini. The pushforwards need not be coded.

## Interior bias and the column test

On $\mathbb N$, for each nondegenerate board law $\nu$ let $\tau_\nu$ be its fair law obtained by comparing pairs of streams lexicographically, with a fixed tie default. For two such laws, even of different biases, precisely one of the following alternatives holds.

1. $\tau_\nu=\tau_\eta$. Then $\nu,\eta$ are threshold pushforwards of this common measure, so their two orders of integration coincide on every test.
2. $\tau_\nu\ne\tau_\eta$. Then some test has iterated integrals 1 and 0, with the inner values constant for every parameter. Use the preceding $D$ for these two fair laws and pull it back through the two comparison maps.

A point mass commutes with every total law by evaluation. For any pair of distinct biases their board laws are already singular by the one-bit row test, including in the first alternative above. Commutation and singularity concern different questions.

The same pair of alternatives holds for any splittable $S$ if $\nu$ and $\eta$ are given as interior threshold images of fair measures passing the column test. Indeed pair the disjoint input packets for the lexicographic comparison using $S\times\mathbb N\simeq S$. On a single column the Borel construction combining threshold tests and comparison produces a fair bit, since the two infinite streams tie with probability zero. The full output is the original fair law by applying the column test to the constant-coordinate encoding of this bit and the encoding of the first raw bit. Borel null exceptions need no simultaneous choice. This proves uniqueness of the inducing fair measure within this class. It also proves the alternatives by using the pulled-back test again. This conclusion does not assert that every full law on arbitrary $S$ is such a threshold image.

## Several laws at once

Given a well-ordered family $(\nu_\alpha)_{\alpha<\xi}$ of distinct board laws and a *supplied* distinguishing event $E_{\alpha\beta}$ for each unordered pair, form the frequency separator for each pair and give its complementary sides to the two corresponding indices. For each $\alpha$ intersect its sides over all other indices. These intersections are pairwise disjoint and of $\nu_\alpha$-measure one by well-ordered null-union closure. The qualification on the supplied events matters in ZF. For a simultaneous choice principle covering the pairs it suffices to choose only the distinguishing events. All frequency tests then use a fixed row partition.
