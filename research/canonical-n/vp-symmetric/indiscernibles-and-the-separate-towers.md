# Indiscernibles and the separate towers

29 December 2026. This weakens the Ramsey limit argument (earlier study outside this selection). A set of remarkable indiscernibles of order type just $\omega_1$ suffices. No ultrafilter on the height of the construction is needed.

**Theorem.** Assume ZFC and CH. Let $\lambda$ be inaccessible with unboundedly many Woodin cardinals below it. In the expansion
$$
          \mathcal A=(V_\lambda,\in,\triangleleft,e)
$$
fix a wellorder of the universe and a list $e:\omega_1\to 2^\omega$ onto. Assume there is a strictly increasing sequence $I=(\eta_i:i<\omega_1)$ of inaccessible limits of Woodins below $\lambda$ such that for each $i$ its tail **including** $\eta_i$ is order indiscernible in $\mathcal A$ with all parameters from $V_{\eta_i}$. Then in $V$ there is a transitive set $P$ satisfying ZFC with a proper class of Woodins, with $\Omega=\omega_1^V$ inaccessible in $P$, and there is a $P$-generic
$$
    (A,H)\quad\text{for}\quad
       \operatorname{Col}(\omega,{<}\Omega)*\dot{\mathbb B}_\Omega
       \quad\text{with}\quad \mathbb R^{P[A][H]}=\mathbb R^V.
$$
Here $\mathbb B_\Omega$ is the independent random array, recomputed in the intermediate model. The same conclusion holds omitting the random factor.

The indiscernibility in the hypothesis is of the kind used in [Silver's lemma, Lemma 8 in the Chang conjecture paper](https://math.ucla.edu/~ineeman/ccsq.pdf/#page=3). That statement uses ordinal parameters. An enumeration respecting the ranks at inaccessible cuts allows constants from the whole lower rank. We state the exact property used, without identifying $\lambda$ with the least partition cardinal. Section 4 verifies an upper bound for the hypothesis itself.

## 1. One additional point

Take definable Skolem functions using $\triangleleft$. For each $i$ put
$$
                   R_i=\operatorname{Hull}^{\mathcal A}
                          (V_{\eta_i}\cup\{\eta_i\}).
$$
For $i<j$ map $R_i$ to $R_j$ by fixing $V_{\eta_i}$ and sending $\eta_i$ to $\eta_j$. Indiscernibility makes these well-defined commuting elementary maps. The direct limit is well-founded because every countable set of representatives occurs by a common stage. Use its transitive collapse $R$. It satisfies ZFC with arbitrarily large Woodins. It also has Separation and Replacement for the extra predicates, as these hold in $\mathcal A$ by inaccessibility.

The common image $h$ of the $\eta_i$ is exactly $\sup I$, and
$$
                            V_h^R=V_h .
$$
Indeed the segment below the marked point at stage $i$ is the actual $V_{\eta_i}$, fixed pointwise by the transitions. In $R$ the point $h$ is inaccessible. For every $i$ the sequence consisting of the tail of $I$ starting at $i$ followed by $h$ is indiscernible over $V_{\eta_i}$ in $R$. Any finite comparison can be made in some $R_j$ with $j$ above all the ordinary indices involved. It then holds in $\mathcal A$ by the assumed indiscernibility.

## 2. Large hulls with small traces

For $A\subseteq V_h$ write
$$
                 X(A)=\operatorname{Hull}^{R}(I\cup\{h\}\cup A).
$$
Here the individual points of $I$ are the generators. The set $I$ itself is not inserted as a parameter. If $A$ is countable and contained in $V_{\eta_j}$, then
$$
                      X(A)\cap V_{\eta_j}\text{ is countable}.
$$
Fix a term, its parameters from $A$, and the finite list of its indiscernibles below $\eta_j$. If a tuple from the remaining tail produces a value $x\in V_{\eta_j}$, every increasing tuple of that length there produces $x$, by using $x$ as another parameter. There are only countably many choices of the fixed data.

Write $\gamma_i$ for the least Woodin in $R$ above $\eta_i$. Then $\eta_i+\omega<\gamma_i<\eta_{i+1}$. This uses the hypothesis that the points are limits of Woodins. The existence of unboundedly many Woodins in $\lambda$ alone would not guarantee that they occur between these points.

Start with $A_0=\varnothing$. At step $i$ the set $A_i$ is countable and contained in $V_{\eta_i}$. Enlarge it to a countable $A_{i+1}$ by adjoining parameters in $V_{\gamma_i}$ so that
$$
 X(A_{i+1})\cap V_{\eta_i+\omega}=X(A_i)\cap V_{\eta_i+\omega}
$$
and $X(A_{i+1})$ catches every predense family for the countable stationary tower of height $\gamma_i$ belonging to that hull. Take unions at limits.

Here are the details of the enlargement. Throughout the step the trace of the hull $X$ on $V_{\eta_{i+1}}$ is countable by the calculation above. In particular all its predense families at $\gamma_i$ can be scheduled in $\omega$ steps, including new ones in subsequent hulls. For the next family, the [small semiproper extension calculation](separate-stationary-towers-and-one-random-array.md#1-the-small-elementary-extensions) uses a measurable $\zeta<\gamma_i$ above the protected rank, initially $\eta_i+\omega$, chosen in $X$. The trace on $V_{\zeta+1}$ is countable elementary there, and contains the club function used for this step. The relevant stationary sets, their countable traces and that rank segment are actual ones by §1. Take the small elementary extension $Z$ of the trace catching a member of the restricted family and end-extending below $\zeta$. Adjoin the members of $Z\cap V_\zeta$ to the generators.

The new trace on $V_\zeta$ equals $Z\cap V_\zeta$. A Skolem term with old parameters, on finite tuples from $V_\zeta$, gives after defaulting values outside $V_\zeta$ a function in $X\cap V_{\zeta+1}$, by Replacement in the expanded language. Thus its values on new generators belong to $Z$. This is why only the low trace must be countable. Preserve the support of the new catch by raising the protected rank in the next step. After $\omega$ steps the union is the required hull. At later stages the whole trace on $V_{\gamma_i+\omega}$ is protected.

## 3. Continuity and capture

Let $X=X(\bigcup_i A_i)$. At each $i$ the final trace on $V_{\eta_i}$ is countable. For limit $i$,
$$
                X\cap V_{\eta_i}=\bigcup_{j<i} X\cap V_{\eta_j}.
$$
Indeed the left trace is already final before the enlargement at $i$. Write an element $x$ of it by a term from finitely many earlier added parameters, finitely many earlier indiscernibles, and a tuple of points at or above $\eta_i$, possibly including $h$. All lower parameters belong to some $V_{\eta_j}$ with $j<i$. Move the high tuple strictly above $\eta_i$, retaining $x$ by indiscernibility over $V_{\eta_i}$. In the formula asserting that the value of this shifted term belongs to $V_{\eta_i}$, replace the indicated bound $\eta_i$ by $\eta_j$ while keeping the shifted arguments fixed. This is legitimate by indiscernibility over $V_{\eta_j}$. Hence $x\in V_{\eta_j}$.

Every point of $X\cap h$ is below some $\eta_i$ since $h=\sup I$. Thus $X\cap h$ has order type $\omega_1$ and the collapsed $\eta_i$ form a club. Each bounded rank below the collapsed $h$ is externally countable. Collapse $X$ to $P$.

For a real $e(\alpha)$ take $\beta\in X\cap h$ whose image is $\alpha$, and take $i$ with $\beta<\gamma_i$. In the collapsed tower extension from the selected traces at $\gamma_i$, read bit $n$ by the partition of countable $x\subseteq\beta$ according to bit $n$ of $e(\operatorname{otp}(x))$. The selected trace is $X\cap\beta$ before collapse. This recovers the real. Now apply [§§2–4 of the separate towers proof](separate-stationary-towers-and-one-random-array.md#2-each-real-is-present-in-a-small-generic-extension). Each current bounded generic together with the next real is present in one small extension. The next collapse absorbs its quotient. At limits the inaccessibility of the cut in $P$ guarantees that every internal antichain was already seen strictly earlier. This proves the theorem.

## 4. Below the Ramsey bound

If $\rho$ is Ramsey and a limit of Woodins, there are $\lambda<\rho$ as in the hypothesis of the theorem. We give the argument to make precise the lowering of the upper bound. Use $P_0,U,j:P_0\to Q$ at $\rho$ from §1 of the Ramsey limit proof (earlier study outside this selection), including $V_\rho$, a bijection with $\rho$, the wellorder, the CH list and a code of the satisfaction relation of the chosen expansion of $V_\rho$ in $P_0$. Also include the actual club of $\xi<\rho$ such that the expansion restricted to $V_\xi$ is elementary in it. The club is obtained by simultaneous closure under countably many Skolem functions, using regularity and the strong limit property.

The set of inaccessible limits of Woodins belongs to $U$ by the computation of $\rho$ in $Q$. The elementary club belongs to $U$ by normality. Take a coding of the objects of $V_\rho$ by ordinals below $\rho$ such that all members of $V_\xi$ have codes below $\xi$ on a club in $P_0$.

For each fixed formula and fixed finite arities of variables and parameters, form a binary coloring of tuples for each code of a parameter tuple. There is a single $P_0$-array of $U$-large homogeneous sets, one per code. Indeed, for a last variable take the majority value modulo $U$ for each prefix and code. This table belongs to $P_0$ by weak amenability. Repeat to arity zero. At each arity restrict the tuples so that extension by a larger member of the set realizes the prescribed majority at the preceding arity. For a fixed code take a diagonal intersection over prefixes, using a club closed under finite-tuple coding. These sets belong to $U$ by normality. The array of sets is in $P_0$ since the construction from the finitely many tables is uniform. Take a further diagonal intersection over parameter codes. On this $U$-large set all tails starting at a coding closure point are homogeneous for every parameter tuple from below that point.

There are countably many of these requirements. Their external intersection is unbounded in $\rho$, by external countable completeness applied also to any tail. Take $\omega_1+1$ increasing points from it also meeting the earlier club and inaccessibility requirements. Restrict to the last point $\lambda$, using elementarity of its expanded rank. The preceding $\omega_1$ points give the hypothesis at $\lambda$. The last point can in fact be taken arbitrarily high below $\rho$.

**Scope.** The three classifier consequences (earlier study outside this selection) apply unchanged. The closed class conclusion uses the same fixed-predicate comparison, in addition to the classifier and universal-sentence inputs. The proof above still uses $\omega_1$ distinct tower heights. A measurable above a countable sequence of Woodins does not provide the required sequence of intervals by this argument.
