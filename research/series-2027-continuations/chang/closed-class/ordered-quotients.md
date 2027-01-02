# Chain ideals and unions indexed by quotients of the board space

Research note, 2 January 2027. This resolves the last question in [An ideal for continuum many unopened boxes](ordered-ideal.tex#L220-L225). The earlier note proves the positive assertion in a particular inner model. These arguments supplement the tagged papers.

Let $T=2^\omega$, $K=2^T$, and let $v$ be the prescribed law on $K$. Write $E[p]=\{x:x[p]\in E\}$, where $x[p]$ overwrites $x$ by the fixed partial assignment $p$. Let $E^{[\eta]}$ consist of boards that can be changed into members of $E$ by changing at most $\eta$ sites. Write $E^{\mathrm{wo}}$ for the same operation allowing any well-orderable set of sites. Under strong coin flipping, $\kappa$ is the largest well-ordered cardinal injecting into $T$, so $E^{\mathrm{wo}}=E^{[\kappa]}$. We use $\mathsf{SCFA}(F)$ for a sufficiently large fixed finite ground fragment or a stronger presentation. The quotient transfer below may be included when fixing that fragment.

## 1. Every level is a chain-ideal

**Proposition.** Suppose only that $v$ is a Fubini law. For every nonempty inclusion chain $\mathcal C$ of events,

$$
v\left(\left(\bigcup\mathcal C\right)^{[\eta]}\right)
=\sup_{E\in\mathcal C}v(E^{[\eta]}).
$$

Indeed saturation is monotone and commutes with arbitrary unions. Apply [the chain lemma of Paper II](../../../../papers/ii-full-domain/reflection.tex#L19-L63) to the chain of saturations. The same argument works for each fixed overwrite $E\mapsto E[p]$. Thus both the ideal defined by null saturation and the intersection of the null tests for fixed overwrites are chain-ideals in ZF. Their identification under strong coin flipping is a separate [theorem of Paper IV](../../../../papers/iv-strong-coin-flipping/ideals.tex#L11-L41). No assumption on $\Theta$ is needed for the chain argument.

A family indexed by a linear order need not be a chain under inclusion. For infinite $\eta<\rho\le\kappa$, choose $\rho$ sites and take the cylinders prescribing all their bits. Each cylinder belongs to $\mathcal I_\eta$ since after at most $\eta$ changes arbitrarily many prescribed coordinates remain. The family covers $K$ and its index $2^\rho$ is both linearly orderable and an image of $K$. Thus the next result is specific to the top level.

## 2. Quotients with choice on pairs

Call $L$ oriented if there is a choice function on $[L]^2$. Its decisions need not be transitive.

**Theorem.** In $\mathsf{ZF}+\mathsf{SCFA}(F)$, if $L$ is oriented and is a surjective image of $K$, then $\mathcal I_\kappa$ is closed under $L$-indexed unions. In particular this holds for every partition of $K$ with a choice function on pairs of cells.

**Proof.** Let $q:K\to L$ be onto, write $aEb$ for $q(a)=q(b)$, and let $D(a,b)$ hold when $q(a)\ne q(b)$ and the choice from their pair is $q(a)$. Given a family $(A_i)_{i\in L}$, put $R(a,x)$ iff $x\in A_{q(a)}$. We transfer the following universal assertion about three binary relations on $K$.

* Require $E$ to be an equivalence relation. Require $D$ to be invariant under $E$ in both coordinates, false within each class, and to choose exactly one direction between inequivalent arguments. Require $R$ to be invariant under $E$ in its first coordinate.
* Writing $R_a=\{x:R(a,x)\}$, require under these hypotheses that

$$
\left[\forall a\in K\quad v(R_a^{\mathrm{wo}})=0\right]
\ \Longrightarrow\quad
v\left(\{x:\exists a\in K\ x\in R_a^{\mathrm{wo}}\}\right)=0.
$$

In the symmetric classifier form the quotient $K/E$. Its orientation and the family of rows descend by invariance. Apply [the unrestricted union theorem](../../../../papers/iv-strong-coin-flipping/consequences.tex#L838-L846) to this family, using $R_a[p]\subseteq R_a^{\mathrm{wo}}$. Saturation commutes with unions. This proves the displayed assertion without choosing any representatives.

For transfer, pairs of boards are coded by boards. Supply $E,D,R$ and one computation record as universally quantified predicates, conditioning on correctness of the record. A witness to $x\in R_a^{\mathrm{wo}}$ consists of a board $y$ with $R(a,y)$ and a well-order of the set of sites where $x$ and $y$ differ. The order and all subsets needed to check well-foundedness have board codes. Both probability tests are therefore [lower-sort substitutions in the same record](../../../../papers/iv-strong-coin-flipping/consequences.tex#L1702-L1714). Tag the predicates as one event. This is a $\Pi^3_1$ assertion in the convention of Paper IV, so [elementary transfer](../../../../papers/iv-strong-coin-flipping/presentations.tex#L117-L136) applies. In the target model substitute the relations arising from $q$. The conclusion says precisely that $\bigcup_{i\in L}A_i\in\mathcal I_\kappa$. $\square$

**Corollary.** The same conclusion holds if $L$ is oriented and is an image of $\alpha\times K$ for some ordinal $\alpha$. More generally $L$ may be a well-ordered union of images of $K$ and empty sets.

For each slice take the union indexed by its range, with the inherited orientation. The theorem applies separately to each range, and the slice unions are uniquely specified. Every chain-ideal is closed under well-ordered unions by induction on the initial unions. This proves the corollary without any simultaneous choice of surjections.

In particular $\mathsf{SCFA}(F)+\mathsf{SVC}(K)$ suffices for the unrestricted assertion about oriented sets. The [classifier has this particular SVC witness](../../../../papers/iv-strong-coin-flipping/consequences.tex#L1536-L1585). The [closed inner model](ordered-ideal.tex#L73-L127) can obtain unrestricted closure by transferring the family assertion directly through its diagram.

## 3. Failure for unrestricted linear orders

**Observation (Elliot Glazer).** Relative to consistency, strong coin flipping alone cannot give closure under arbitrary linearly ordered index sets.

Let $S$ be any fixed finite-order arithmetic sentence, for instance $\mathsf{SCFA}(F)$ as in [the syntax lemma](../../../../papers/iv-strong-coin-flipping/presentations.tex#L49-L101). Both $S$ and $\neg S$ are structural $\Pi_2$ over ZF. Full second-order arithmetic categorically specifies the natural numbers, and finitely many additional sorts with extensional incidence and full second-order comprehension specify the required iterated power sets. A validity conditional on these axioms expresses either truth value.

By [Glazer's structural conservativity theorem](https://mathoverflow.net/questions/301773/does-foundation-increase-the-strength-of-second-order-logic/506933#506933), if $\mathsf{ZF}+S$ is consistent, so is $\mathsf{ZF}+S+\mathsf{KW}_1^*$. Otherwise $\mathsf{ZF}+\mathsf{KW}_1^*$ would prove the structural $\Pi_2$ sentence $\neg S$, and hence ZF would prove it.

In a model of the combined theory with $S=\mathsf{SCFA}(F)$, take a surjection $f:\mathcal P(\lambda)\to K$. Its domain is linearly ordered by first difference. Each singleton belongs to $\mathcal I_\kappa$, yet

$$
\bigcup_{s\subseteq\lambda}\{f(s)\}=K.
$$

Here each saturation of a singleton is null by the fixed overwrite characterization. Every fixed overwrite on a well-orderable domain leaves arbitrarily many fair bits to match, since $T$ is not well-orderable. In fact every ideal containing all singletons and closed under all linearly ordered unions would then contain $K$. This argument needs only one ordered surjection onto $K$. By the corollary its domain cannot itself be a surjective image of $\alpha\times K$ for any ordinal $\alpha$.

[An explicit extension of the classifier](high-labels.md) gives the same separation while preserving any specified rank and $\mathsf{DC}_{<\Theta}$. The law and all the individual events can stay fixed while new high-rank indexing families appear.
