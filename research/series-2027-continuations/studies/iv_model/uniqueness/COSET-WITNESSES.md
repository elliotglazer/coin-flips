# Real-indexed witnesses after admitting long coset lists

2 January 2027. This note works in the actual enlarged model $M^+$ of IV, with arbitrary choice ground. The same proof applies with the long-list bound $\delta$ replaced by any ground cardinal $\theta$ with $\delta\le\theta<\lambda$. Use $\kappa=(2^\omega)^V$, $\delta=(\kappa^+)^V$, $T=2^\omega$, $K=2^T$, and write $H(d,L)$ for $H(D,P,L)$. Here $d=(D,P)$ is the original small data, and "small data" means cardinality at most $\kappa$ in the ground. Below a set of *points* is called small if it embeds into $T$ internally.

## 1. The result

If $R\subseteq T\times Y$ has domain $T$, there is a function $u:T\to Y$ whose range meets every section. The target can have arbitrary rank. In particular:

* Every family of nonempty sets indexed by a small set has a small set meeting all its members.
* Every well-defined union of small sets indexed by a small set is small.
* Every surjection $Y\to T$ implies $T\hookrightarrow Y$. Thus for each fair set of sites $X$, either $T\hookrightarrow X$ or $X$ is well-orderable and embeds into $T$.
* Every total relation as above has a selector on a set of full stream measure.

The core issue is that one cannot start by assuming that $Y$ is an ordinal-times-board image. The orbit reductions below do not require that assumption. For a relation of partial domain, inclusion of a dummy target off the domain and removal of the dummy at the end give the corresponding covering assertion.

## 2. A board as witness

Let $E\subseteq T\times K$ be in $M^+$, with support $H(d,L)$. Use the old tests in the proof of IV Theorem `cs:extendible`, with old target $T\times K$. For each ground $J\in[L]^{\le\kappa}$ let $B_J$ be the old test there, supported by $d_J$. The well-ordered family of these tests is in $M^+$. Its projections onto $T$ cover the projection of $E$ because any individual pair has an old name with small ordinary support. Include the intersection of that support with $L$ in $J$ and apply `cs:oldagree`. We remove $D$ from $L$ initially as in that proof.

Fix one $J$. In $M$ choose a list $s\mapsto b_s$ indexed by $T$, witnessing all nonempty sections of $B_J$ by IV Lemma `lem:h6`, arbitrary elsewhere. In the ground one can choose such a list name working everywhere by countable-antichain mixing. Move its support off $L\setminus J$ over $d_J$ by the spare-label matching of `cs:extendible`. It is still a witnessing list for the same old test.

The following identity holds **simultaneously** over the whole square:
$$
  E(t,b_s)\quad\Longleftrightarrow\quad B_J(t,b_s)
           \qquad(t,s\in T).
$$
Indeed these two tables on real pairs have ordinary support on the joint data $d_J$ and the support of the list. For the first table this follows by IV `cs:match` and the real-table argument even though $E$ itself can require long coset support. For a pair of names avoiding $L\setminus J$, apply `cs:oldagree`. Any proposed counterexample on a positive piece can be moved away from $L\setminus J$ over the indicated common ordinary support by the same spare-label matching. This proves the assertion.

Internally assign to each point of the domain the least index of a projection covering it. The ordered set of indices used has order type below $\delta$ by $\Theta(T)=\delta$. Only for these indices choose lists witnessing the indicated sections of $E$, using $\mathsf{DC}_{<\delta}$. Their union is a real-indexed list, since each ordinal below $\delta$ embeds into $T$ and $T^2$ is equipotent to $T$. The empty case is immediate.

## 3. Orbit domains

Return to $R$ in §1 with support $H(d,L)$. Fix a ground well-ordered set of member names $y$ covering $Y$, using those of its given symmetric name, including their weights when testing membership. For each such name choose $L_y\supseteq L$ and small data $d_y\supseteq d$ such that $H(d_y,L_y)$ fixes $y$. Put
$$
 O_y=\{\sigma y:\sigma\in H(d,L_y)\},\qquad
 A_y=\{t:\exists z\in O_y\ ((t,z)\in R)\}.
$$
These are names for the indicated orbit of values and its tested domain. A name need not be forced to belong to $Y$ everywhere. We test actual membership via $R$, so the unweighted orbit itself suffices. The set of pairs of the given name suffices for coverage, as every value in $Y$ is represented where it occurs.

Each $A_y$ has support $H(d,L_y)$. Thus its real-name table has ordinary support on $d$ alone by `cs:match`. Consequently the *entire ordinal list of domains* has one old name with this support. No list of the orbits themselves is required. These domains cover $T$, so again only a list of length below $\delta$ is needed.

For each fixed $y$, $O_y$ is a partial board image. Encode a tuple of all graphs and raw parameters of $d_y$ into a single board $b$. Use old pairings and a ground list of at most $\kappa$ distinct reals. The orbit of $(b,y)$ under $H(d,L_y)$ is a partial function, internally. In fact if $\sigma$ of this group fixes $b$ globally in Boolean value then it fixes $y$ by support. To pass to a local equality, a failure on a positive piece where $\sigma b=b$ yields, exactly as in the null-error argument of `cs:extendible`, a smaller positive $w$ disjoint from $\sigma^{-1}w$ on which to transpose by $\sigma,\sigma^{-1}$. If all subpieces were fixed, names would agree there automatically. This transposition still lies in $H(d,L_y)$ since $\sigma$ and its inverse preserve all its cosets, and it fixes $b$ globally. It cannot move $y$ on $w$. Apply the inequality to relative products of orbit elements. A name for the partial map is fixed by reindexing its orbit.

Now pull back $R$ to $T\times K$ along this partial map. Section 2 gives a real-indexed family of witnesses for $R$ over $A_y$, after applying the map and omitting unused entries. This is an existential statement in $M^+$ with parameters $R,A_y$. Thus it can be used for the required short list of domains without the orbits as parameters. Choose such lists by short choice, fill missing values with a single default and combine the lists as before.

## 4. Consequences

The range of a real list is small by CPP, which holds for arbitrary equivalence relations on $T$. A small family of small sets has a small set of candidate injections into $T$, by the witness result applied to the possible injections. Retain actual candidates. Their domains cover the union, and using inverse values gives a partial surjection from $T^2$ onto that union. Apply CPP again.

If $Y$ maps onto $T$, the witnesses for the inverse relation give a small subset of $Y$ still mapping onto $T$. This subset cannot be well-orderable. It has a copy of $T$ by IV's size dichotomy on subsets of $T$.

Suppose $X$ has a fair law and does not contain $T$. Every map from $X$ to $T$ then has well-orderable range by the preceding paragraph and that dichotomy. Sample stream labels $(s_x:x\in X)$ from disjoint blocks of the fair law. For any fixed cut $C\subseteq X$ the set of differences $s_x+s_y$ across the cut is well-orderable at each sample. It is null for a fresh countable stream by singleton nullity and closure under well-ordered null unions. Commuting the two laws and translating all streams on $C$ by a common constant show that the probability of any collision across $C$ is zero. Take $C$ itself from an independent bit block. Every particular collision has probability $1/2$ of crossing it, by translation invariance. Interchange gives almost sure injectivity. Its well-orderable image gives the claim.

Finally, to select on a conull set, pull $R$ back along the witnessing list. The resulting total relation on $T^2$ is old. Apply old almost-everywhere real selection (CS §2), which persists because the stream probability and all real sets agree. Compose with the list.

## Inputs checked

The real-square comparison of §2 is the argument of `coset-marks.tex`, specialized to the witness table. Section 4 uses the elementary deductions in `CLASS-SELECTION.md` and `FAIR-SIZE.md`. The new step is preserving real witness sets without a global ordinal-times-board evaluation of arbitrary ranks. SHA-256 versions:

* Revision IV `model.tex` (especially `lem:h6`) — `af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a`.
* `coset.tex` — `91456a9ce639bf30291eeb90caff793b487c1c5ecd19b0889dc5a418900c9d34`.
* `coset-law-extension.tex` — `553d944951284eee97a910d4216f4403a6376b2f7fac82bcceff7815d45ec96f`.
* `coset-marks.tex` — `21b3606688da780962504f1dc6a8300b9cb59a649083427796e7de03bd56b9aa`.
* `CLASS-SELECTION.md` — `1d6696b4417cc885c16c96e0abdc38dd6c5c23cad60364a8f8b1bf3effb4d485`.
* `FAIR-SIZE.md` — `4cb65b785d398ff763b1ca236cd1f638b6681afd6a49d6b05221ddec891dbba2`.
