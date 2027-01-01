# Removing the choice hypothesis from the well-orderable-set obstruction

**New strengthening, 1 January 2027.** This concerns applications-v2.tex, SHA-256 e52f8e49d01a8ffcff04d62324b9102c3113e3ff7b6b0d56bfed4fd2975a323d, lines 494–552. The original quotient argument and its conditional corollary are valid. The stronger obstruction in that corollary is already a theorem of ZF. No dependent choice below $\Theta$ is needed.

## Statement

Let $S$ be nonempty with a given splitting $S\cong S\times\omega$. If $S$ supports a fair Fubini measure, then the family
$$
 \mathcal U=\{A\subseteq T:A\text{ is well-orderable and }E_0\text{-invariant}\}
$$
does not inject into $S$. Consequently neither $\mathcal W(T)$ nor $\mathcal W(T/E_0)$ injects into $S$. The same obstruction holds for the null ideal of every point-null, self-commuting total law on $T$.

## Proof

Suppose there is an injection $\mathcal U\to S$. Use it and the splitting to sample an array of streams $(z_A)_{A\in\mathcal U}$. The collision rule must use this actual array, because the sequence of its **values** supplies representatives even though the sequence of its classes alone need not.

For each array use the recursion
$$
 A_\alpha=\bigcup_{\beta<\alpha}[z_{A_\beta}]_{E_0},
$$
including $A_0=\varnothing$. Continue until the first repeated output class. Every argument in the recursion belongs to $\mathcal U$. It is a union of classes by definition. For well-orderability, fix the explicit enumeration $d_n$ of finite binary changes. For the particular sequence already constructed, the map
$$
 (\beta,n)\longmapsto z_{A_\beta}+d_n \qquad (\beta<\alpha,\ n<\omega)
$$
is onto $A_\alpha$. The domain is well-ordered lexicographically. Taking the first preimage of each element gives a well-ordering of $A_\alpha$, including at limit stages. No representative was selected from a bare sequence of $E_0$-classes. Each is an actual entry of the prescribed array.

A repeated output class occurs before the Hartogs ordinal of $T/E_0$. Otherwise the classes would give an injection of that ordinal into the quotient. Prior to repetition each successor adds an entire new nonempty class. At the first repeated output, the argument is still strictly larger than each previous argument. Let $A,B$ be this argument and the first previous argument giving the same output class. Then $A\ne B$ and $z_A\,E_0\,z_B$.

Changing finitely many complete columns of the array preserves the class of every $z_C$ simultaneously. By transfinite induction it preserves every recursively constructed *set* $A_\alpha$, the stopping ordinal and the two selected arguments. The temporary well-orderings used to prove that these sets are legitimate indices may change. They are never parameters of the recursion.

For any $n$ and $k>0$ fix the columns outside $n,\ldots,n+k-1$. The two arguments are now fixed independently of the remaining columns. The conditional probability that the two corresponding streams agree on the $k$ positions is $2^{-k}$ since their $2k$ bits are distinct fair coordinates. The full section identity gives this bound for agreement from $n$ onward. Letting $k$ tend to infinity and then taking the countable union over $n$ contradicts eventual equality.

The inclusion $\mathcal U\subseteq\mathcal W(T)$ proves the first consequence. The map $A\mapsto\{[t]_{E_0}:t\in A\}$ injects $\mathcal U$ into $\mathcal W(T/E_0)$ because the quotient image of a well-orderable set is well-orderable and saturation recovers $A$. Finally each $A\in\mathcal U$ is a well-ordered union of null singletons for any indicated point-null self-commuting law. This proves all claims.

## Scope and a necessary distinction

One cannot justify this proof by claiming that *every* well-orderable family of countable classes has well-orderable union in ZF. The special family used at stage $\alpha$ has an already supplied sequence of representatives from the array. The collision argument concerns the map $A\mapsto[z_A]_{E_0}$ furnished with its displayed lift $A\mapsto z_A$. A bare map to the quotient is not asserted to admit any such lift. The section calculation fixes the resulting **arguments**, never the witnesses to their well-orderability. The initial quotient argument and the conditional corollary can accordingly be replaced by this single statement and proof.
