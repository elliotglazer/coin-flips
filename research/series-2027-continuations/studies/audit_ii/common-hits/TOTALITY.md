# Total comparability forces spreadability

Research draft T0, 1 January 2027. This concerns arbitrary positions in the full-domain formulation of Paper II. The proof is in ZF.

## 1. Statement and strategy

Let $S$ be nonempty with a given bijection $S\times\omega\cong S$. Let $\Omega=2^S$ and let $\preceq$ be a prognostic on the entire power set of $\Omega$ as in Paper II, Definition 1.1. Its trial law is denoted by $\nu$.

**Theorem.** If every two events are comparable, then
\[
             E\preceq F\quad\Longleftrightarrow\quad
                           \nu(E)\le\nu(F).
\]
In particular the prognostic is spreadable. Thus (i), (ii) and (iii) of Paper II, Theorem 1.5, are equivalent with no additional hypotheses.

We use four results of Paper II.

* The trial law is a countably additive probability on all events, with position permutation invariance and both section identities. For each balanced injection, comparisons of events pulled back along that injection are precisely numerical comparisons of their original probabilities (Theorem 1.3).
* Under trichotomy the trial-null events are prognostically null (Theorem 1.5, the unconditional forward implication). Thus events agreeing almost surely are equivalent.
* For the countable group $\Gamma$ of Paper II, §3, every probability-preserving action admits the explicitly constructed averaging operator $J$ of Lemma 3.2. For bounded functions it gives their conditional means on invariant sets. The invariant version is obtained from the limit of specified finite averages, with a fixed default after removing the translates of the exceptional set.
* For such an action preserving prognostic equivalence classes and having a marker, equality of the conditional masses $J\mathbf1_E=J\mathbf1_F$ almost everywhere gives $E\equiv F$ by Paper II, Proposition 3.4. Here a marker gives distinct binary streams to the different points indexed by the group along almost every orbit, on an invariant conull set.

If $\nu$ takes only values zero and one, the assertion follows by absorption of null events and nontriviality. Otherwise fix one event $R$ with $0<\nu(R)<1$ for the rest of the proof.

Split a board into $x,y$ on two fixed copies of $S$, and let $E_y=\{x:x\oplus y\in E\}$. We shall compare $E$ to a balanced event whose section masses are $p_y=\nu(E_y)$. To this end we order bounded invariant functions of $x$ using events with those prescribed conditional masses, first on a single board and then on the joint board. The centered conditional masses
\[
                       d_y=J\mathbf1_{E_y}-p_y
\]
are bounded in ordinary supremum norm. The key point is that almost all of them admit a common upper bound and a common lower bound **in their qualitative order, within the space of centered functions**. Their bounds, as functions of $x$ alone on the joint board, have zero qualitative value by the balanced theorem. Conglomerability then gives the desired conclusion.

## 2. One moving block and a uniform variable

Choose a balanced subset $D\subset S$, meaning that $D$ and its complement are both equipotent to $S$. Identify $D$ with $\Gamma\times S$ and write $x_a$ for row $a$ of $x$ on this block. The group acts by left shifts of these rows, fixing the positions off $D$. Also use its action on the joint board $x\oplus y$ by the same shifts of $x$ only. These actions preserve the respective laws and all equivalence classes by (P4). On either space the bits
\[
                        M_a(x)=\mathbf1_R(x_a),\qquad a\in\Gamma ,
\]
have independent finite lists of common bias $\nu(R)$, by the section identities and reindexing. A fixed enumeration of these bits gives a marker. Each nonidentity shift moves infinitely many disjoint pairs of indices, chosen successively from the enumeration by skipping used indices and their inverse images. The probability of equality of the bits in all these pairs is zero. Taking countably many translates and pairs of shifts gives the required separation.

Write $J$ for conditional averaging on $x$, and $J'$ for the joint action. One may take
\[
                 (J' f)_y=J(f_y)                                           \tag{1}
\]
by the pointwise construction of Paper II, Lemma 3.2. The finite averages act only on $x$, so the test for existence and invariance of the limit along the orbit has this same property. Alternatively the right side is invariant and has the required integrals on invariant sets by the two section identities. In particular the right side gives one prescribed version without selecting any family of versions.

Every event specified by finitely many of the bits $M_a$ has constant conditional mass equal to its ordinary probability, for either action. Indeed its translates by successive powers of the infinite-order element $h\in\Gamma$ of Paper II have zero covariance except at finitely many lags. The centered averages tend to zero in mean square. Integrating on an invariant set proves the assertion by the defining property of conditional mass.

Arrange the bits as countably many infinite lists of pairs by a bijection of $\Gamma$ with $\omega\times\omega\times 2$. For each $n$ take the first bit of the first unequal pair in list $n$, with default zero if none. Denote these bits by $b_n$. A default has probability zero by the geometric bound with ratio $\nu(R)^2+(1-\nu(R))^2<1$. The bits have independent fair finite lists with the same constant conditional probabilities. For a fixed finite list truncate each search after $m$ pairs. This is a finite-bit event with its usual constant conditional mass, and the probability of any missed termination tends to zero. Integrate on each invariant set and pass to the limit. Also, the law on all subsets of the sign sequences $\varepsilon_n=2b_n-1$ is invariant under flipping any prescribed finite set of signs. The simultaneous swaps of the two entries of every candidate pair for the indicated lists are position permutations, and reverse those outputs outside a null set. The full-domain assertion here will be used in §4.

Put
\[
                           U(x)=\sum_{n\ge0}2^{-n-1} b_n .
\]
This depends only on the positions $D$ in $x$. For a constant threshold in $[0,1]$, the conditional mass of the strict sublevel event is the threshold itself, by the dyadic grid bounds from the finite lists. For invariant $f$ with values in $[0,1]$, on either space put
\[
                            T_f=\{U(x)<f\}.
\]
Its conditional mass is $f$ almost everywhere. Indeed the assertion holds for invariant finite-valued thresholds by decomposing into invariant level sets, and approximation above and below by dyadic thresholds gives the result in general. The cases zero and one are included. Thus every event is equivalent to the threshold event for its conditional mass by Proposition 3.4. This assertion on the joint space uses the original comparison of interleaved boards.

## 3. The two orders on functions

Here we use actual bounded invariant functions defined everywhere. Almost sure equality implies equivalence. No choice of representatives of function classes will be needed.

On either board space order the invariant functions in $[0,1]$ by their threshold events, writing $f\unlhd g$ for $T_f\preceq T_g$ for the moment. This is a total preorder. For $f,g,w$ in the cube with $f+w,g+w$ also there, one has
\[
                      f\unlhd g\quad\Longleftrightarrow\quad
                                   f+w\unlhd g+w.                           \tag{2}
\]
In fact $T_w$ is disjoint from both $T_{w+f}\setminus T_w$ and $T_{w+g}\setminus T_w$. These differences have conditional masses $f,g$, respectively, hence are equivalent to $T_f,T_g$ by the matching proposition. Apply (P3). In particular the comparison depends only on $g-f$ by removing the common minimum.

For every positive integer $n$ and $f,g$ valued in $[0,1/n]$ we have
\[
                         f\unlhd g\quad\Longleftrightarrow\quad
                                      nf\unlhd ng.                          \tag{3}
\]
The forward implication follows by successively replacing a copy of $f$ by $g$ in the $n$-term sum, using (2). A strict comparison also stays strict at every replacement by the reverse direction of (2). Thus, if $f\unlhd g$ fails, totality gives the reverse strict comparison and consequently $nf\unlhd ng$ fails. This is a use of totality.

To extend to all bounded invariant real functions put $v^+=\max(v,0)$ and $v^-=\max(-v,0)$. Declare $v$ nonnegative in the extended order exactly when
\[
                         v^-/n\ \unlhd\ v^+/n,                              \tag{4}
\]
where $n\ge1$ is any integer at least $\|v\|_\infty$. Equation (3), applied after taking a common multiple of two denominators, proves independence of $n$. The declared cone contains zero and one of $v,-v$ for every $v$. It is closed under addition. For two members $v,w$ take $n$ at least $\|v\|_\infty+\|w\|_\infty$ and at least one. Add the two inequalities by (2), then remove the common minimum from the two sums. This gives (4) for $v+w$. Multiplication by a positive rational preserves and reflects membership by (3), or by the denominator rule for positive integers and their reciprocals.

Write $a\unlhd b$ when $b-a$ belongs to this cone. This extends the order on the cube by the common-minimum observation. It is a translation-invariant total preorder on the rational vector space of bounded invariant functions, preserved and reflected by multiplication by positive rationals. Its strict part is denoted by $\lhd$ and equivalence by $\simeq$. Write $\unlhd_x$ and $\unlhd_{xy}$ for the two versions. We shall need the following links.

1. If $a,b$ are bounded invariant functions on the joint space with $a_y\unlhd_x b_y$ for $\nu$-almost every $y$, then $a\unlhd_{xy} b$. Use one denominator in (4) for $v=b-a$ on the entire joint space. The sections of the corresponding threshold events are the thresholds in $x$ for the two functions of the sections. Remove the cylinder of the exceptional $y$ from both events. It is null by the section identities and reflection. Now apply (P6) and absorb the removed pieces.
2. If $g$ is a bounded invariant function of $x$ with $\int g\,d\nu=0$, then $g(x)\simeq_{xy}0$. Both threshold events in (4) use only the $x$ block, and their probabilities are equal by conditional averaging and centering. They are equivalent by balanced comparison. This assertion is about the joint order even when $g$ is nonzero in the single-board order.

## 4. A boundedness lemma using random signs

**Lemma.** Let $V$ be a rational vector space of bounded real functions on a set, closed under series of its members with summable supremum norms. Let $\unlhd$ be any translation-invariant total preorder on $V$ preserved and reflected by multiplication by positive rationals. Suppose there exists a countably additive probability on **all** subsets of $\{-1,1\}^\omega$ invariant under each finite set of sign flips. Then every sequence in $V$ bounded in supremum norm has an upper bound and a lower bound in $V$ in this preorder.

**Proof.** Suppose $(a_n)$ has no upper bound. Let $c_i$ be a greatest one of $0,a_j,-a_j$ for $j\le i$ in the preorder, using the first greatest element in a specified finite listing. For each $i$ choose the least $k_i$ such that
\[
                   a_{k_i}\ \rhd\ 2^i c_i,\qquad u_i=2^{-i}a_{k_i}.
\]
Here $\rhd$ denotes strict comparison in the indicated direction. Existence follows since $2^i c_i$ is not an upper bound and the order is total. Thus $u_i\rhd c_i\unrhd0$ and $\sum_i\|u_i\|_\infty<\infty$. For every sign sequence the sum
\[
                             Z(\varepsilon)=\sum_i\varepsilon_i u_i
\]
belongs to $V$. No continuity of the order is being asserted.

For fixed $i$, consider the event
\[
                         -c_i\unlhd Z(\varepsilon)\unlhd c_i.
\]
Freeze the signs except at $2m$ indices $j\ge i$, and identify the remaining choices with subsets of these indices by their positive signs. The choices in this event form an antichain. Indeed, strict inclusion increases the sum by twice a nonempty finite sum of the $u_j$, each strictly above $c_i$ since $c_j\unrhd c_i$. This increment strictly exceeds $2c_i$, impossible for two sums in the interval. The difference calculation uses only a finite change in a pointwise absolutely convergent series.

At most $\binom{2m}{m}$ subsets lie in such an antichain. To see this, each chain of initial segments of a permutation meets it at most once. Averaging over permutations counts a given set of size $k$ with weight $1/\binom{2m}{k}$. Hence the fraction of sign choices in the event is at most
\[
                  4^{-m}\binom{2m}{m}
                    =\prod_{j=1}^m(1-1/(2j))\ \longrightarrow\ 0 .
\]
For each sign sequence average the indicator over all flips of the selected $2m$ coordinates and integrate. Invariance shows that the probability of the event is bounded by this fraction for every $m$, hence zero.

But the intervals $[-c_i,c_i]$ in this order cover $V$. For any $v$ some $a_j$ lies strictly above $v$ and some $a_k$ strictly above $-v$, since neither can be an upper bound. Use $i\ge j,k$. Thus countably many null events cover all sign sequences, a contradiction. Negating a sequence gives the lower bound as well. $\square$

For the application take the subspace
\[
        V_0=\{g:g\text{ is a bounded invariant function of }x,\
                                      \int g\,d\nu=0\}
\]
with $\unlhd_x$. It is closed under the indicated series since the partial sums converge uniformly and the integrals are continuous in the supremum norm. The signs of §2 supply the required full probability. The lemma gives order bounds **inside** $V_0$, without prescribing a numerical size for their norms.

## 5. Bounding almost all sections

Fix an arbitrary event $E$ on the joint board. Define everywhere
\[
 f(x,y)=J(\mathbf1_{E_y})(x),\qquad
 p(y)=\nu(E_y),\qquad d(x,y)=f(x,y)-p(y).
\]
These are invariant for the joint action, and every $d_y$ belongs to $V_0$ with $\|d_y\|_\infty\le1$. We prove there are $g_-,g_+\in V_0$ such that
\[
                     g_-\unlhd_x d_y\unlhd_x g_+
                                  \quad\text{for almost every }y.           \tag{5}
\]

First put $q(y)=\nu\{z:d_y\unlhd_x d_z\}$. The set $C$ where $q=0$ is null. Otherwise in $C\times C$ the comparison $d_y\unlhd_x d_z$ holds on a set of product mass zero by integrating first in $z$, and the reverse comparison on another set of mass zero by integrating first in $y$. The section identities and totality would imply $\nu(C)^2=0$. Similarly for almost every $y$ the set of $z$ with $d_z\unlhd_x d_y$ has positive measure.

Take a sequence of rows $(z_i)$ from a separate board on the given countable splitting. For each fixed $y$ with $q(y)>0$ the probability that its first $m$ rows all fail $d_y\unlhd_x d_{z_i}$ is $(1-q(y))^m$. The same argument applies in the opposite direction. By the two section identities between the board of rows and $y$, there is **one** realization of the sequence such that for almost every $y$, some $d_{z_i}$ dominates $d_y$ and some $d_{z_j}$ is below it. These are full-domain events by hypothesis, with no regularity requirement on the comparison relation as a set. The rows come from one board, with no selection of representatives in a family of nonempty sets.

Apply §4 in $V_0$ to this sequence $(d_{z_i})$. Its upper and lower bounds there prove (5).

## 6. Conclusion

Use both links from §3. Equation (5) implies
\[
           g_-(x)\unlhd_{xy}d(x,y)\unlhd_{xy}g_+(x),
           \qquad g_-(x)\simeq_{xy}0\simeq_{xy}g_+(x).
\]
Therefore $d\simeq_{xy}0$, and translation gives $f\simeq_{xy}p$. Both lie in the cube. By (1) and conditional matching, this says exactly
\[
                    E\equiv T_f\equiv \{x\oplus y:U(x)<p(y)\}.               \tag{6}
\]
The last event uses only $D$ in the $x$ block and the entire $y$ block. This same specified set of positions works for every $E$, is equipotent to $S$, and leaves a complement equipotent to $S$. Its event in (6) has mass $\int p(y)\,d\nu(y)=\nu(E)$ by the section identities. Thus any two events are equivalent to events on the **same balanced set** with their original probabilities. Each of these is a pullback along one fixed enumeration of that set by $S$. Balanced comparison gives exactly the assertion of §1. $\square$

## Dependencies and limits

The only project input is Paper II, Definition 1.1, Theorems 1.3 and 1.5 in the directions stated in §1, Lemma 3.2 and Proposition 3.4. Its D2 ten-file TeX source manifest has SHA-256 13d6b7c0d30562cec73a3c2e959446df527c8f0b15e11a80e74c795a44131fe2, with matching.tex SHA-256 77f466235327fc7d6f7e22b7c41d2ee2507b6a933fc52c549a3d27d27551533f. The antichain estimate is proved in §4. The proof uses no additional real-position law, model construction, column criterion or choice principle.

Totality enters the order extension, the no-upper-bound argument and the two-sided sampling in §5, in addition to the implication to null reflection in Paper II. Null reflection by itself does not provide these order properties. The separate example HYPERGRAPH.md H0, SHA-256 86202864895870d070c0be94fc63928bbf2e37dfe8133a7d7de5b340cfb72a2f, shows why that distinction matters.
