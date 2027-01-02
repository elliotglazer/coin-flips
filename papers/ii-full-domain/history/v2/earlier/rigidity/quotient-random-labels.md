# Recovering a quotient law by comparing random labels

Working proof for the quasi-categoricity theorem of Paper II, 2 January 2027. This gives another sufficient hypothesis for recovering a quotient law. It uses no autonomous completeness or generalized substitution. In the notation of that theorem, a quotient $Y$ need not inject into the reals.

## The array test

Work in coin-flipping theory with the set $T=2^\omega$ of streams. Let $Y$ be any set. Write

$$
p(Y)=P_{Y\times\omega}\{\exists y\in Y\ \ W_y=0^\omega\}.
$$

Here $W_y$ is the stream in row $y$. For each specified family $(r_y:y\in Y)$ of streams, the event $\exists y\in Y\ W_y=r_y$ has the same probability by translation. In particular the definition is unchanged if $0^\omega$ is replaced by any fixed stream.

**Lemma 1.** The value $p(Y)$ is zero or one. When it is one, for each ordinal $\alpha$ there is a family $(U_\xi:\xi<\alpha)$ of pairwise disjoint subsets of $Y$ with $p(U_\xi)=1$ for every $\xi$. Thus every nonzero ordinal is a surjective image of $Y$.

**Proof.** A zero row requires that the array on the even columns have a zero row and that the one on the odd columns have a zero row. The rows witnessing the two events need not agree. The two events are independent copies of the original test, so $p(Y)\le p(Y)^2$.

We use closure of nullity under uniformly given well-ordered unions. Here is the verification on formulas. If a given family of null events has a positive union, take the least initial segment whose union $U$ has positive probability. Its length must be a limit, by finite subadditivity. For a board in $U$ let $\eta$ be its first hit. On pairs from $U$ consider the relation $\eta(x)\le\eta(x')$. At fixed $x'$ the section is a shorter initial union, hence null. Fubini gives a null relation, and swapping factors gives a null converse. Their union is $U^2$, a contradiction.

Suppose $p(Y)=1$. Fix $r\in T$, and take two independent arrays $W,Z$ on $Y\times\omega$. Almost surely some $y$ has $W_y=r$ and $Z_y=0^\omega$, by interleaving and translation. At fixed $W$ the probability in $Z$ is $p(\{y:W_y=r\})$ by restriction of sites. Hence almost surely in $W$ this last value is one. Given $\alpha$, take an injection $e:\alpha\to T$ by the size theorem for ordinal rows. The preceding statement holds simultaneously for all $r=e(\xi)$ by well-ordered closure. Fix a successful $W$ and take $U_\xi=\{y:W_y=e(\xi)\}$. All these sets are nonempty. For nonzero $\alpha$ their index map, extended by zero, is the required surjection. No members of the $U_\xi$ need be selected. $\square$

The zero condition also holds for any well-ordered union of sets satisfying it, by pulling back the tests to the whole board and using the same closure. In particular a failure of surjectivity onto even one nonzero ordinal suffices. The converse is not used.

## A decoder on a conull domain

Let $q:T\to Y$ be onto. Assume that we are given a family $(C_y:y\in Y)$ of nonempty subsets of the respective fibers, and that each $2^{C_y}$ is a set. We can use the fibers themselves when their power sets exist. This applies in particular to countable fibers, because pulling back streams along any injection $C_y\to\omega$ gives every subset of $C_y$. The power set so obtained is unique, without a choice of the injections.

**Lemma 2.** If $p(Y)=0$, there is a definable class $D$ of real-site boards of probability one and a rule $L$ on $D$ with values in boards on $Y$, both allowing set parameters, such that for every $b\in D$ and every $x\subseteq Y$,

$$
 b+q^{-1}[x]\in D,\qquad L(b+q^{-1}[x])=L(b)+x.
$$

**Proof.** The set

$$
 S=\{(y,A):y\in Y,\ A\subseteq C_y\}
$$

exists by Separation, Replacement and Union. Flip on $S\times\omega$ to label each pair $(y,A)$ by a stream $d(y,A)$. Use independent flips for a board $b\subseteq T$. At a fixed $b$ put $A_y=b\cap C_y$ and $B_y=C_y\setminus A_y$. The two label sites $(y,A_y)$ and $(y,B_y)$ are distinct since $C_y$ is nonempty. Across different $y$ they are disjoint by the tag. The site injection selecting them therefore gives two independent arrays of streams on $Y$. At any fixed first array, the chance that the second array matches it at at least one index is $p(Y)=0$. Fubini gives simultaneous inequality of all the paired labels almost surely.

Interchanging the order of the labeling and the real board, fix a labeling $d$ for which simultaneous inequality holds on a conull class $D$ of boards $b$. Each individual labeling is a set. For $b\in D$ put

$$
             y\in L(b)\quad\Longleftrightarrow\quad
                    d(y,A_y)<_{\mathrm{lex}}d(y,B_y).
$$

Translation by $q^{-1}[x]$ interchanges exactly the pairs for $y\in x$. This preserves $D$ and gives the identity for $L$. $\square$

The auxiliary experiment has sites $S\times\omega$, which need not inject into $T$. Its sole use is to obtain a single parameter $d$ inside the interpreted model. The construction never selects a real coding $y$, never compares two laws on $S\times\omega$, and does not require an agreed simulation there. If the individual powers do not exist, the displayed comprehension for $S$ need not be a set. Labeling that entire class is not an allowed experiment.

## Application to the two models

Suppose the membership structures have been identified as in Paper II, Theorem `rig:main` (a), and every interpreted event on real sites has its original probability. Assume the hypotheses of Lemma 2 in the interpreted structure $N$. Write $v=P_T$ for the law on real sites. For each interpreted event $E$ on $Y$ the quantity

$$
                   v\{b\in D:L(b)\in E\}
$$

is common, interpreting the formula on the $M$ side. In each model test $b\in D$ and $L(b)+x\in E$ using independent native boards $b$ on $T$ and $x$ on $Y$. At fixed $x$ the probability equals the display by translation and equivariance. At fixed $b\in D$ the probability is that of $E$ on $Y$ by translation. Since $D$ has common measure one, Fubini yields preservation on $Y$. This works also for an event given by a formula with nested binders.

Consequently the transfer holds when each fiber has a power set and $Y$ does not map onto some nonzero ordinal. No missing ordinal power set is needed for this conclusion. When an ordinal power set is missing, the lexicographic argument of Paper II, Corollary `rig:fiber`, has no restriction on $p(Y)$.

## Limit of this argument

Zero or one is an actual dichotomy for this construction. If $p(Y)=1$, the chance of at least one tie is one at every fixed $b$. Fubini then says that almost every labeling works on at most a null domain. It does not exclude special labelings or other decoders. This note provides no example with $p(Y)=1$ and makes no deduction that real-site simulation is insufficient for any quotient. The condition that every set is an image of the reals gives no specified real representative for each member of $Y$.
