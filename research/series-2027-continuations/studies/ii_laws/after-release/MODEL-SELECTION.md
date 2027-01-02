# Almost-everywhere selection in the sample and packet models

Research note P0, 1 January 2027. This verifies the additional selection hypothesis of UNIFORMIZATION.md U0 for the specified laws below. All quantifiers in the conclusions are internal to the indicated symmetric model. We use $T=2^\omega$, $K=2^T$, and $\kappa=(2^{\aleph_0})^V$, $\delta=(\kappa^+)^V$ from the ground of the construction.

## 1. Statements

Say a probability $\lambda$ on the full power set of $X$ allows **almost-everywhere selection into $Z$** if for each $R\subseteq X\times Z$ with every section $R_x$ nonempty there is a function $a:X\to Z$ with $a(x)\in R_x$ for $\lambda$-almost every $x$.

For every ordinal $\gamma<\delta$, selection into $T^\gamma$ holds for the following laws.

* In any real-classifier system of Paper IV, the distinguished $\mu$ on $K$.
* In CHARACTER.md C0, the law $m$ on the current linear functionals $\mathcal L$. In COEXISTENCE.md X0 both $m$ and the ordinary law $\mu$ on $K$, and their mixed two-factor law.
* In any of the above cases with a fair field law $\mu$ on $K$, every marginal of that law on a subset of the real positions.
* In HYPERGRAPH.md H0 with its Paper IV first system, and DIMENSION.md D0 with either C0 or X0, the specified bias-zero packet law $\eta$ on $2^{A\times\omega}$. The assertions on the preceding low-rank laws also persist in the corresponding packet extensions.

In particular the real selection hypothesis of U0 holds for these laws by fixed real coding, with defaults off its range. Every reflected nonnumerical prognostic with one of these trial laws on a board as in Paper II therefore has an interval of incomparable events at each prescribed interior trial mass. The assertion on the H0 law makes no restriction to the particular weights used there.

## 2. A fresh sample and a named witness

We use the symmetric Boolean semantics of Paper IV or C0. Write $B$ for the first full algebra, and $M\subset W$ for the first symmetric and full models. A ground ordinal $\gamma<\delta$ is of size at most $\kappa$ in the ground. All $T^\gamma$ in $W$ belong to $M$ by short closure. They can be read from ground lists of $\gamma$-by-$\omega$ Boolean coefficients, and all such canonical names are supported. Ground lists of at most $\kappa$ terms or parameters have enough room in the support filter. The case $\gamma=0$ is trivial.

Take a symmetric name for a relation $R$ on a sample space with witnesses in $T^\gamma$. We may suppose every section is forced nonempty by using the full relation as default off the assertion, including the assertion's Boolean in a support. For a fixed fresh sample $Z_i$ outside such a support there is an array name $v$ with
\[
                           \|R(Z_i,v)\|=1.                              \tag{1}
\]
Indeed the witness values over canonical names join to one by symmetric semantics and short closure. In the ground choose a maximal antichain refining this cover, a corresponding name on each piece, and mix the coordinates. This antichain is countable. The same reasoning applies to a fixed pair of samples if the input is a pair. Choice in the ground for this one mixed name is enough. It does not select witnesses for every internal argument.

We will read the array $v$, or another one satisfying (1), as a list of terms in the sampled graph and other parameters protected without protecting that sample. Substitute a variable graph $x$ wherever the sampled graph occurs in these terms. The resulting function $a(x)$ exists in $M$. Indeed the well-founded expression trees, their index lists and the symbols for their operations are ground data, and the remaining actual raw bits and graphs required by the list belong together to $M$ by short closure. The internal evaluation uses ordinary Boolean operations and graph evaluations, with a fixed convention for undefined labels in Paper IV.

In particular the ground syntax of a countable join gives the ordinary countable disjunction of the evaluated bits. The Boolean value of this evaluation agrees with the join by the truth calculation. Induction on the terms gives $a(Z_i)=v$ with Boolean value one for the array being used. The construction is equivariant in the protected parameters. A name for the function, and hence for the failure event $F=\{x:\neg R(x,a(x))\}$, is supported away from $i$. The fresh-sample formula
\[
                      \mathbb E_B\,\lambda(F)
                            =\Pr_B(\|Z_i\in F\|)
\]
now gives $\lambda(F)=0$ with Boolean value one. We verify the required support and reading facts separately.

## 3. Character and mixed systems

In C0 and X0 every Boolean is a countable term in the original raw bits and graphs. Choose such terms for the array in (1). Their combined indices have size at most $\kappa$. Protect the listed raw bits and every graph in those terms other than the one being substituted. In C0 these objects have the direct pointwise stabilizers of C5. In X0 each individual graph is protected by its own single tag for the first group, so the same raw and graph lists suffice for fixing them in the enlarged group. No term descriptions of graph values as physical slots enter the protection of the graph itself. The tag being substituted is still fresh. This proves the support requirement of §2 in both systems.

For the mixed law of X0 use one fresh tag of each kind and substitute a pair of variables. The mixed indicator formula in X6 with testing condition one gives the required identity for the failure event, by the two successive local integrations there. Both tags stay outside the support of the relation and of the constructed function. The same argument works for either single sample with arbitrary other graphs in its terms.

## 4. The real classifier

In Paper IV the memory of an auxiliary tag can itself contain the sample. Simply protecting the other tags in an arbitrary term could destroy freshness. We first replace the witness by one with a different term presentation.

Let $D,P$ support the relation, with $D$ small and closed and $P$ containing the declared raw parameters. Then $D'=D\cup\{i\}$ is closed for the distinguished fresh tag $i$, which has empty memory. On all canonical array names consider the table
\[
                         r\longmapsto\|R(f_i,r)\|.
\]
It is equivariant under $\Gamma\cap A(D',P)$. By Paper IV, strong support for tables and its small-list extension (model.tex, Lemma lem:a7, consequences.tex, Lemma c:lem:tables), it is equivariant under every probability automorphism fixing the $D'$-graphs and $P$. The number of real arguments required is at most $\kappa$.

Forget all graphs outside $D'$ by the presentations lemma (model.tex, Lemma lem:a4). On the whole algebra we now have a free experiment on $D'$ with the original raw array and additional raw positions. In this presentation express all coefficients of $v$ by terms. At most $\kappa$ extra raw positions occur. Swap these with distinct original raw positions outside $P$ and outside all the witness terms. There is room since the original width exceeds $\kappa$. This permutation fixes the declared raw parameters. The raw renaming result of Paper IV gives an automorphism preserving the retained graphs and $P$. By the table equivariance just proved it carries $v$ to an array satisfying (1), even though the automorphism need not be in $\Gamma$. The new terms use only $D'$, original raw positions and ground syntax.

Now protecting $D$ and all original raw positions used by the new terms still leaves $i$ fresh. Substitution as in §2 applies, and the local frequency formula of Paper IV at condition one proves the assertion.

## 5. Marginals

Let $I\subseteq T$ and $J=T\setminus I$. The two restrictions of a fair Fubini board on $T$ have both full section identities with their marginals. To recall the argument of H0 H6, the law is invariant under reading by an injection $T\to T$ with complement equipotent to $T$ by the splitting identity. Composing with a half-size embedding first puts the range of any injection into a half, so invariance holds for all injections. Two placements of an index set can first be put in a common half, where the matching bijection extends to a permutation by Cantor–Bernstein on the complements. Place the two disjoint index sets in separate halves and apply the full splitting identity.

Given a relation on $2^I$, pull it to $K$ by restriction. Take a successful almost-everywhere selector $a$ for the lifted relation. Integrating its failure over the two marginals shows that for some single padding $z\in 2^J$, the function $y\mapsto a(y\cup z)$ succeeds for almost every $y\in 2^I$. This also gives the result for any placement of an index set embeddable into $T$.

## 6. Packet models

Use the second symmetric model $N$ of H0 or D0 and its full extension $L$. The first models are still $M\subset W$. The equality of $V_{\delta+\omega}$ in $M,N$ from H0 H4 or D0 D2 preserves the preceding claims about low-rank spaces, laws and selections. In particular all the individual witnesses $r\in T^\gamma$ are old and are checked objects for the forcing over $W$.

For an injection $e:\omega\to A$ into the packets put $x_e(a,n)=\mathbf1_{\{e(n)=a\}}$. For a relation $R\subseteq 2^{A\times\omega}\times T^\gamma$ choose one small support of its name in the packet construction. As in H0 H5 include in $F$ the packets at both the protected vertices and the colors of protected raw addresses. Call $e$ fresh when its range avoids $F$. The parameters are respectively
\[
 \begin{array}{ll}
 \mathrm{H0}: & z=t_F(e)\in 2^{I_F},\qquad
 t_F(e)([C],[J])=\chi(C\cup e[J]),\\
 & I_F=([F]^{\le\omega}/{=^*})\times([\omega]^\omega/{=^*}),\\[2pt]
 \mathrm{D0}: & z=t(e)\in\mathcal L,\qquad t(e)(J)=\chi(e[J]).
 \end{array}
\]
The H0 indices are modulo finite changes, with $J$ infinite. In D0, $J\subseteq\omega$ is arbitrary and mixed entries with the old base are the sum of the old entry and $t(e)(J)$ in $\mathbb F_2$.

For any fresh $e,e'$ with equal parameter, and **all** $r\in T^\gamma$,
\[
                          R(x_e,r)\ \Longleftrightarrow\ R(x_{e'},r).
\]
Indeed if one $r$ gave opposite answers, choose a common deciding condition over $W$ with this fixed checked argument. Apply the displacements of H0 H5 or D0 D3, fixing the protected vertex base, matching the first list with the second, and displacing the remaining vertices of the condition off its domain. Raw positions are displaced outside the protected raw set. Equality of parameters gives equality of the two tables on the overlap, hence compatibility. The action fixes the relation name and the checked argument. This contradicts the two decisions. This simultaneous determination does not require a common first-stage support of all reals.

In H0 enumerate $F$ without repetition by an ordinal $\alpha\le\kappa$ in $N$ and transfer parameters to the domain $I_\alpha$. The latter is low-rank and embeds in $T$ in $M$ by CPP, as a real codes the two lists giving a surjection onto $I_\alpha$. Use $z$ for the transported parameter. In D0 leave the parameter unchanged. Every such $z$ is realized by a fresh $e$ by H0 H5 or D0 D3. Thus
\[
               R'(z,r)\iff(\exists e\text{ fresh of parameter }z)\ R(x_e,r)
\]
defines internally a total relation on the parameter space if the original relation was total. By rank descent $R'\in M$. Use §§3–5 for $m$ in D0, or for the marginal $\mu_{I_\alpha}$ in H0, to obtain an almost-everywhere selector $a'$ for $R'$. In $N$ put $a(x_e)=a'(z)$ on fresh boards and use a fixed default elsewhere. The board determines its injection. Fresh boards are conull, and the failure event has trace exactly the failure set of $a'$ by simultaneous determination and realization. The trace formulas defining $\eta$ in H0 H6 and D0 D3 prove the claim.

## 7. Coded selection and elementary transfer

In $\mathsf{ZF}+\mathsf{SCFA}(F)$, for every ground theory $F$ containing one suitable fixed finite fragment of $\mathsf{ZFC}$, the prescribed probability $v$ of Paper IV on $K$ allows almost-everywhere selection into $T^Q$ for every well-orderable $Q\subseteq T$. So do its marginals. In particular U0 applies to $v$ and its marginals on boards meeting the hypotheses there. No universal quantification over probabilities on the fourth sort is intended.

Here is a stronger coding property for the assertion on $K$. For each output digit at each index of $Q$, the selector can be evaluated by a countable well-founded Boolean term using the input board as an oracle, fixed auxiliary real tables, and constants. This holds also for every single-valued function $K\to T^Q$ modulo a $v$-null set by using its graph. The queries to the board may depend on earlier answers.

First work in the real classifier. Choose an ordinal enumeration of $Q$ of length $\gamma<\delta$ using the Hartogs bound of Paper IV, and apply §§2,4 after reindexing the output. The term data obtained there admit one board code. Indeed the ground forest has at most $\kappa$ nodes, and is a well-founded union of countable trees indexed by $\gamma\times\omega$. Its nodes can be labelled by distinct ground reals. The fixed auxiliary tables admit simultaneous indexing by distinct reals too, and each graph, including any undefined-value tests, is a relation on a finite tuple of reals and integers. Actual raw digits used as constants and the actual enumeration of $Q$ are available in the symmetric model. Combine these data using the finite tuple and sequence coding of Paper IV, presentations.tex. The enumeration can be used simply to give the roots their final $Q\times\omega$ indices. No uniform choice over a family of input boards is used in coding.

More explicitly require a node set in $T$, ordered child lists indexed by subsets of $\omega$, operation labels, root pointers, and the auxiliary tables. Constants, complementation, joins and graph evaluations suffice, the last with a child for every digit of the address. For a partial graph test definedness explicitly and read undefined output digits as zero. Finite tuples of reals code all entries of this data. Well-foundedness can be checked by quantifying over subsets of the node set, hence over boards. Each root sees at most countably many nodes by finite paths of integer child indices. For any input board the valuation assigning all node bits is another board. Require the valuation equations at every node, with oracle reads by ordinary board membership. Well-founded recursion in $\mathsf{ZF}$ gives existence and uniqueness, so the condition that a board coding a member of $T^Q$ is the output has a first-order test on the three sorts $\omega,T,K$.

Universally give a relation on $K$ and coded outputs, and a record for the prescription, using a single tagged event as in Paper IV. Quantify over $Q$ and a candidate well-order on it in the lower sorts. Provided the record is correct and the relation total on this output space, require existence of such a program board whose failure event has prescribed mass zero. In the cut test for that event substitute the formula for failure using the given relation and the valuation test. By the record lemma and the proof of the prescribed probability theorem, this uses only lower quantifiers after the universal event. Thus the coded assertion is $\Pi^3_1$. It holds in every real classifier by the construction above and agreement of the prescription with the distinguished measure. Transfer it together with the probability sentence $\Phi$ by the elementary transfer theorem of Paper IV. In the ambient $\mathsf{ZF}$ the record exists by $\Phi$ and the record lemma, and Replacement gives the actual selector from its code. Section 5 gives the marginal claim. The finite-fragment argument uses the transfer theorem for this fixed list of sentences. It does not assume the whole symmetric universe over an arbitrary finite ground satisfies $\mathsf{ZF}$.

## 8. Scope and checks

A specified surjection from a target already allowed onto a nonempty set transfers the output conclusion by taking inverse images of sections and composing the selector. There is no corresponding assertion for arbitrary pushforwards of input laws. These proofs concern the indicated models and laws. They do not derive almost-everywhere selection from the abstract prognostic axioms or from the Fubini axioms alone. Nor do they select witnesses on the exceptional null set.

* Freshness was checked after constructing the function name. The IV move of extra raw positions is needed before this check. Equivariance of the witness table there suffices even when the ambient relation is outside the domain of the strong support lemma.
* The packet proof applies the second-stage compatibility argument to one fixed old argument at a time, using one support for the relation. The parameter relation descends by rank after transporting indices. It is not claimed that the packet set itself descends.
* In §7 the existential code has board type. An existential variable for the graph of an arbitrary selector on boards would have event type and would invalidate the indicated transfer.

### Inputs, SHA-256

Paper IV, model.tex (Theorem thm:consistency, sections sec:a7 and sec:a9, lemmas on presentations, raw renaming and strong support), consequences.tex (c:lem:tables), prescription.tex (lem:rank and th:prescription), presentations.tex (th:presentations), in order.

```
af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a
e0583c1c78c70be28e6bbf39d389fac9ae79d2e080367ed60f61a6cf44e2231d
cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8
37b8e564409f8232729252d0049b2fd377fc5606ea0288f181b541c4fcb29f43
```

Research sources and application. C0 and X0 supply term generation, filters, short closure and fresh sampling. H0, its scope note, and D0 supply rank descent and determination of packet traces. U0 is used only for the prognostic conclusion.

```
cff6843eafdfa4c28a43587ed775a50c6aa341f1cebed7ea298b7d864c7ee98c  CHARACTER.md
1751df7c0acf3d29cfc199f464b56a89cea3aa49f2d7f34784dabab94662f4a9  COEXISTENCE.md
86202864895870d070c0be94fc63928bbf2e37dfe8133a7d7de5b340cfb72a2f  HYPERGRAPH.md
d6e5c3e7101d9b333621c2e9224a0b4f64379010ffa8f5a56de63f8cd1914a72  H0-READING.md
9b42e11aa3468bce48c66ca2f8b85266e1192e32bc10817ed7479fd81e946db1  DIMENSION.md
579d3eae821da01c649b2c854bb529e5e812cf91900ca1d62e3d83a78c703d74  UNIFORMIZATION.md
```
