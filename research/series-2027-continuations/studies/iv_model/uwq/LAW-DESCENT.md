# Arbitrary fair laws descend in uniqueness from the actual classifier

This answers the completion question left in `LAW-BRIDGE.md`. The comparison is from an actual Part IV classifier to **any** transitive inner model with the same boards and reals. No CH assumption, closure of the inner model under lists of events, or capture of the event sort is needed. The uniqueness premise in the application is distinct from the extension theorem proved here.

Write $T=2^\omega$, $K=2^T$. In §§1–3 let $N\subseteq M$ be transitive models of ZF with the same $T,K$. An old set belongs to $N$. Let $\mu\in N$ be any fair Fubini law on $K$ there, in the sense of Part II `statements.tex` 63–82. Thus $\mu$ is a total countably additive probability, invariant under site permutations and translations, with the two iterated section identities under splitting into two copies of the board. All applications of $\mu$ to events below are to **old** events until the extension has been constructed.

## 1. The common real marginal

Pullbacks by injections of sites preserve $\mu$. For an injection whose complement has size $|T|$, this follows by a splitting. For an arbitrary injection, compose on the left with a fixed injection of the first kind and apply the result twice. Blocks of disjoint positions with each block a copy of $T$ consequently give independent copies for any finite number of tests. One can first use disjoint full halves, then restrict within each half. A countable list of copies is obtained by a fixed identification of $T$ with $\omega\times T$.

Read a real from a fixed countably infinite sequence of distinct positions, with law $\tau$. This is a full fair Fubini law on $T$, and it commutes with $\mu$ on every old relation on $T\times K$. Indeed pull a relation back to the split board, using the real projection in one factor, or in both factors for a relation on $T^2$. The real projection sends an integral of a pullback to the corresponding $\tau$-integral by simple approximation. Interleaving two reals or countably many reals uses only enumerations of countable position sets, so the split law on $T$ is exactly the law read this way. In particular singletons are $\tau$-null by the fair finite cylinders.

The same $\tau$ is a full fair Fubini law **in $M$**. All subsets of $T$, relations on $T^2$, and countable lists of subsets of $T$ are already old, by tagging real tuples in one board. This gives countable additivity and both section identities in $M$ as well, with the same real integrals. We do not assert a section identity in $M$ for the as yet unextended $\mu$.

For either law in a model where it is full with both section identities, any wellorderable union of null sets is null. Otherwise take a least positive initial union $U$. Order two elements of $U$ by strict comparison of the first stages at which they enter. One iterated integral is zero by nullity of every earlier initial union. In the opposite direction, the set entering at or before any given first stage is also null, adding only one null set. The integral is therefore the square of the positive mass of $U$.

We use the following trace observation for either law. Given a wellorderable family of events there is a single countable sample whose membership traces on all events coincide exactly for pairs with null symmetric difference. For each pair, a null difference is missed at all sample entries almost surely. A difference of mass $p>0$ is missed at the first $n$ entries with probability $(1-p)^n$. The exceptional events for all pairs have null union by the preceding paragraph. The sample is read from one input, splitting into countably many copies. In particular this applies to $\tau$ in $M$.

## 2. Wellorderability in the outer model suffices for old null families

**Lemma.** Let $\mathcal A\in N$ be a family of $\mu$-null events wellorderable in $M$. Then $\mu(\bigcup\mathcal A)=0$.

There is no assumption that $\mathcal A$ admits a wellorder or an enumeration by boards in $N$.

**Proof.** Identify one board with an array $h:T\to K$ by pairing real positions. Write $\mu_h$ for the resulting array law in $N$. Every such array in $M$ belongs to $N$. For $A\in\mathcal A$ put
\[
 D_A(h)=\{t:h_t\in A\},\qquad
 A\equiv_h B\ \Longleftrightarrow\
         \tau(D_A(h)\mathbin\triangle D_B(h))=0.
\]
Define in $N$
\[
 U(h)=\bigcup_{A\in\mathcal A}
       \bigcap\{B\in\mathcal A:B\equiv_h A\}.
 \tag{1}
\]

Fix $h$. In $M$ the family of sets $D_A(h)$ is wellorderable. Choose a countable sample $(t_n)$ for $\tau$ as in §1. The real
\[
                 q_A=(1_{D_A(h)}(t_n))_{n<\omega}
\]
now names the class of $A$ under $\equiv_h$ exactly. This sample belongs to $N$ by real coding. The range of $A\mapsto q_A$ is a wellorderable subset of $T$ in $M$. A witnessing wellorder is coded by a board, so it belongs to $N$ and is still a wellorder there. Thus in $N$ expression (1) is a wellorderable union over realized $q$ of $\bigcap\{B:q_B=q\}$. Each intersection is null because it lies inside any one member of its nonempty defining family. No simultaneous representatives are required. This proves
\[
                              \mu(U(h))=0
                              \quad\text{for every }h.          \tag{2}
\]
The definition in (1) does not depend on a choice of traces, samples or wellorders.

Changing just $h_t$ preserves the entire relation $\equiv_h$, since $\tau\{t\}=0$. Thus it preserves $U(h)$. In $N$ consider the single relation
\[
                   R(t,h)\quad\Longleftrightarrow\quad h_t\in U(h).
\]
For fixed $t$ split the array into row $t$ and its complement. These are two copies of the board, by pairing and the bijection $T\setminus\{t\}\cong T$. For fixed remaining data insert the zero board at $t$ to determine $U(h)$, and then vary the row freely. Its section has mass zero by (2). Hence $\mu_h\{h:R(t,h)\}=0$ for each $t$.

Conversely fix $h$. In $M$ the union of
\[
         D_A(h)\mathbin\triangle D_B(h)
             \quad(A,B\in\mathcal A,\ A\equiv_h B)
\]
is $\tau$-null, since the family is wellorderable there. Outside it a hit at any member of a class is a hit at all members of that class. Therefore
\[
       \tau\{t:R(t,h)\}=\tau\{t:h_t\in\bigcup\mathcal A\}.
\]
This equality holds in $N$ as well, using the common real marginal and the same two sections. Commuting $\tau$ with the array law in $N$ first for $R$, then for the hit relation on the right, gives
\[
 0=\int\tau\{t:R(t,h)\}\,d\mu_h(h)
   =\int\mu_h\{h:h_t\in\bigcup\mathcal A\}\,d\tau(t)
   =\mu(\bigcup\mathcal A).
\]
The last equality is the row marginal. This proves the lemma. $\square$

## 3. Simultaneous bounds for all outer subunions

**Proposition.** Let $\mathcal B\in N$ be a family of old events wellorderable in $M$. There is one old $\mu$-null event $Z$ such that **every** union of any $M$-subfamily of $\mathcal B$ agrees off $Z$ with an old event.

**Proof.** Repeat the countable trace argument of §1 for $\mathcal B$ and $\mu$ in $N$. Although a wellorder of $\mathcal B$ in $N$ is unavailable, the family of exceptional events on the sample board is an old family indexed by $\mathcal B^2$ and is wellorderable in $M$. Each of its events is $\mu$-null in $N$. By §2 their union is null. Fix one good sample $(x_n)$ and put $p_B=(1_B(x_n))_{n<\omega}$. Then $p_B=p_C$ iff $\mu(B\mathbin\triangle C)=0$.

Apply §2 once more to obtain the old null event
\[
            Z=\bigcup\{B\mathbin\triangle C:
                 B,C\in\mathcal B,\ p_B=p_C\}.
\]
If $\mathcal S\subseteq\mathcal B$ belongs to $M$, then $P=\{p_B:B\in\mathcal S\}$ is a subset of $T$ in $M$ and thus old. The event
\[
                 J=\bigcup\{B\in\mathcal B:p_B\in P\}
\]
is old, and $J\setminus Z\subseteq\bigcup\mathcal S\subseteq J$. This proves the claim. $\square$

This argument works with arbitrary outer subfamilies and involves no choice of approximating sequences. A useful refinement is that $J$ can be approximated in $N$ from below by finite unions from $\mathcal B$ restricted to $P$. Indeed the realized traces in $P$ carry an old wellorder, and on $K\setminus Z$ each trace defines just one event. For a wellordered union of measurable sets, the supremum of finite subunion masses is attained by a countable subunion, choosing first finite witnesses in a wellordering at errors $2^{-n}$. The remaining differences from that countable union have null union. The finite witnesses here can be lifted to any members of $\mathcal S$ with the specified traces, with no change in mass. In particular
\[
 \bar\mu(\bigcup\mathcal S)=
  \sup\{\mu(\bigcup F):F\subseteq\mathcal S,\ F\text{ finite}\}       \tag{3}
\]
for the value given by the bounds, even before constructing a full extension.

## 4. The actual classifier supplies the families

Let $M$ now be the actual symmetric model of Part IV over an arbitrary choice ground $V$, with $\kappa=(2^{\aleph_0})^V$. Let $N$ be any transitive inner model of ZF with the same reals and boards. By IV `presentations.tex` 275–295, the presentation assertions descend and give $\mathsf{DC}(K)$ in $N$. Use a correct record $C_*$ in $N$ from `prescription.tex` 834–867. Its verification uses only common lower sorts, so it is correct in $M$ and can be used in both models, as in `stability.tex` 26–29.

Take the one actual code $r$ for $R=b=T\cap V$ with its ground indexing, as in IV `testing.tex` 38–42. It is a board and hence old. For each pair assignment $d$ in $M$, also coded by a board with this indexing, form
\[
      \mathcal B_d=\{B_{r,i,d}: i\text{ an allowed finite list}\}.
\]
There are three distinct points to check.

* The whole family belongs to $N$. The domain of allowed codes and each membership test use only common lower sorts after the record is given, by `testing.tex` 4–15. This gives the same family in both models by Separation and Replacement.
* The family is wellorderable in $M$. At this genuine $R$ the quotient of the pointed codes is exactly $H_{\kappa^+}^V$, by `prescription.tex` 710–754. Isomorphic representatives give the same tests by the simultaneous recursion there, lines 795–832. Thus the family for fixed $r,d$ is an image of a subset of the ground wellorderable set of finite lists of ground indices. No wellorder of all board codes is used.
* Every $M$-event is a union of an $M$-subfamily of some $\mathcal B_d$. Indeed `pure.tex` 1271–1289 represents it by a ground pure formula with one support pair and a board argument. Pad the latter as a pair. The disjunction in `prescription.tex` 101–129 gives a union of sections of the singleton lists, as applied explicitly there at lines 572–582 with $V_0=V$. Alternatively take all basic members of $\mathcal B_d$ contained in the event. The asserted union is exact, without discarding a set null for the prescribed law.

The last point uses the actual classifier, not just an axiom of lower approximation in the prescribed probability.

**Theorem.** Every fair Fubini law $\mu$ in $N$ has a unique finitely additive probability extension to all events in $M$. That extension $\bar\mu$ belongs to $M$ and is a fair Fubini law there. In particular each fair law in $N$ satisfies the basic inner approximation formula of IV `testing.tex` 19–23 with its own values in place of $v$.

**Proof.** Apply §3 to each $\mathcal B_d$. Every $M$-event lies between two old events of equal $\mu$-measure. Their common value gives the unique possible extension by monotonicity and defines its graph in $M$ using $\operatorname{dom}\mu$. For countable additivity, invariance and both section identities apply `LAW-BRIDGE.md` §1. In particular disjoint countable sequences of new events are handled by tagging them on a spare board with disjoint positive cylinders and taking bounds for that single tagged event. Good old sections can be chosen in $N$ using $\mathsf{DC}(K)$. Thus the proof does not presuppose closure of the old event sort under new countable lists.

By (3) and closure of the tests at fixed $r,d$ under finite unions, every $M$-event is approximated in its extended probability from below by these tests. For an old event the same approximation holds in $N$, since all codes, inclusions and values of these tests are old. Allowing all legal codes in the supremum cannot give a larger answer by monotonicity. $\square$

## 5. Scope for the canonical transfer

Consequently **uniqueness of the fair Fubini law in an actual classifier implies uniqueness in every such inner model**. The extension map is injective on the old laws. The prescribed law restricts to the prescription in $N$ by the common rational cuts. Thus uniqueness in $M$ identifies every candidate in $N$ with that prescription. Equivalently any counterexample in an inner model with these boards lifts to a counterexample in the actual classifier.

In particular for `BOARD-TRANSFER.md` Theorem 1 it suffices to capture $K$ as there, even for this additional conclusion if the classifier uniqueness theorem holds. Take $N=N_*(K)\subseteq M$ and include the first-order unique-law assertion in the transferred target and in the test for least-rank witnesses. This use still needs the hypotheses giving the actual board capture and comparison. It establishes neither that forcing step nor uniqueness in the classifier itself. It is independent of identification with a fixed-point model. A uniqueness theorem confined to a narrower class of laws can be used only if the extensions in §4 satisfy its extra conditions.
