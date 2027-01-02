# Can the Zermelo ground itself build a classifier?

29 December 2026. Supplement to [Zermelo grounds for SCFA](scfa-bounded-zermelo-and-local-collection.md). Here we change the width and the service schedules, and allow the ground to use well-orders as codes for ordinals. These are explicit changes to the presentation. No claim is made that the original ordinal $\aleph_{\kappa^+}$ exists in every Zermelo ground.

## 1. A smaller calendar

First work in the local choice theory of §2 of the preceding note with all standard finite powers of $\omega$. Put
$$
        \kappa=2^{\aleph_0},\qquad \rho=\kappa^{++},\qquad
        \Lambda=(2^\rho)^+.
$$
Here $\Lambda$ replaces the raw width of the construction. All these cardinals exist in this theory. Hartogs on a given set requires just the set of well-orders of subsets and Collection of their order types, and is bounded in cardinality by the size of that relation space. In particular $\rho\le\beth_3$ and $\Lambda\le\beth_5$. The original counts $\kappa^{\aleph_0}=\kappa$ and $\Lambda^\kappa=\Lambda$ hold. For the latter, each function $\kappa\to\Lambda$ is bounded, and each bound permits at most $(2^\rho)^\kappa=2^\rho$ functions. Regularity here follows from Choice and the successor calculation on these sets.

Use **ordinal** exponentiation in
$$
                  t_\alpha=\kappa^{\,\omega^\alpha+1}
                            \qquad(\alpha<\kappa^+).
$$
This is the short period from the small-diagram calculation in §10 of *Ordinal definability of the Fubini measure*. The change here is to use it also on the full diagram, including every comparison schedule. The period has cardinality $\kappa$ by induction on the exponent, whose cardinal is at most $\kappa$. Its cofinality is $\operatorname{cf}(\kappa)>\omega$ by the last factor and König's theorem. For $\beta<\alpha$,
$$
             t_\beta t_\alpha=t_\alpha
$$
by addition of exponents. Thus at $u=t_\alpha(\xi+1)$ we have
$$
    \operatorname{cf}(u)>\omega,\qquad
    \sup_{\nu<u}t_\beta(\nu+1)=t_\beta u=u.
$$
The same two conclusions hold at the full horizon $\Lambda$ for each lower period, by its size and regularity of $\Lambda$.

Use period $t_\alpha$ for a tag of rank $\alpha$ with service at successor multiples and response at the next step. The ranks of individual tags are below $\kappa^+$, by their small memories. There can be $\kappa^+$ ranks overall. There is no need for a final tag above every tag. The full horizon is $\Lambda$. At any higher request cut or at this horizon:

* Each real there has a countable term and already occurs earlier.
* Each required lower service occurs cofinally below the cut, so the real has received its answer or its label whenever required.

Both conditions hold separately on two axes. They give the completed memory in every request rectangle and in the meet of two request rectangles for one tag. For the meet, either coordinate is still a service cut for the tag. The usual induction on the retained tags now compares the two strip readings. Earlier retained services have exactly the same histories after the outside responses are counted as raw bits in their original positions. The common representative argument at a meet gives the first occurrence of each request on both axes. This is the free-law induction of §§1–4 of the construction with the two preceding facts substituted for regular-cardinal spacing. It compares two short schedules directly. No longer hierarchy of cardinals is used as a reference schedule.

The bank counts are unchanged. For a rectangle on $\nu$ positions the count is $\nu^{\aleph_0}$ for a nonempty new bank. The first service uses the initial spare streams outside the declared parameters. At a later service the issue is whether some countable set of positions escapes every earlier comparable rectangle. If so, interleaving one diffuse stream for each cell met by the set gives a real outside all of them. The argument uses infinitude of each nonempty cell, independently of the cardinalities of the periods. If there is no such countable set, every argument was already available. At most $\Lambda$ banks on at most $\Lambda$ positions thus suffice by induction. The number of types and the multiplicity of their copies use $\Lambda^\kappa=\Lambda$ exactly as before.

## 2. Checking the other uses of regular cuts

Here are the adjustments to the specific proofs used for the presentation principle.

1. **Completing a small experiment before the rest.** A closed family of at most $\kappa$ tags has bounded ranks below $\kappa^+$. Assign its periods first, take $h=t_\eta$ above them, and assign all other periods strictly above $h$ respecting memories. In this assignment one may relabel the ranks by any increasing map to $\kappa^+$, such as an ordinal shift by a fixed index below $\kappa^+$. Release the remaining raw bits at $h+1$. Every lower period $t$ satisfies $th=h$, and therefore
   $$
                    t(h+\xi+1)=h+t(\xi+1).
   $$
   For a period $t'$ in a higher block, $h+t'=t'$ since these powers of an infinite initial ordinal are additively indecomposable. This gives the exact continuation calendar in §6 of the construction and in the two-copy argument of *Random boards and ordered strategies*. The small history is complete at $h$, as required. For matching over two small bases use the same $h$ above both. For the finite changes of samples serve the changed fields at a common higher period. For the bounded-stage lemma in §4 of *Ordinal definability* the larger regular cardinal $\theta$ can still be taken to be $\kappa^+$, with $\theta\omega<\Lambda$.

2. **One schedule for the countable limits.** In §7 of *Ordinal definability* assign periods for the successive layers of $D_\infty=\bigcup_n D_n$ in blocks of indices below $\kappa^+$, putting a fresh index for the endpoint $r_n$ after each block. Every block, and the union of the blocks, has size at most $\kappa$. The endpoint at an index $\eta$ is $t_\eta$. Put $r=\sup_n r_n$. Each period $t$ satisfies $tr=r$ by continuity. In $[r\xi,r\xi+r_n]$ the services up to the endpoint are just those for $D_n$ and are cofinal for each of them. Endpoints $r\xi+r_n$ and $r\omega_1$ have uncountable cofinality. The proof uses only metric completion at $r\xi$ for $0<\xi<\omega_1$. The countable limit does not require a new regular cardinal. Delayed releases are legitimate because each period in the next block has its first service after the scheduled release and the retained parameters are present in every required meet rectangle.
3. **The matrix in the transport proof.** Use horizontal cuts $r_\xi=\chi(\xi+1)$ with $\chi=\kappa^+$. For the vertical milestones choose $s_\alpha=t_{\eta+\alpha}$, $\alpha<\omega_1$, where $\eta$ exceeds every index used by the fixed background diagram. This is possible since the background is small. For $\beta<\alpha$, $s_\beta s_\alpha=s_\alpha$. The vertical successor multiples for each earlier layer are therefore cofinal below $s_\alpha$, which has uncountable cofinality. No answer of the current or a later layer has been supplied by that cut. The vertical prefixes identify the same completed stages as in the regular-cardinal presentation. The horizontal and vertical arguments for the matrix use the same countable-position test for each rectangle as in §1.

   Where the transport proof needs to complete the background and matrix after a specified $\zeta<\Lambda$ and before adding a tag, use $\rho(\zeta+1)$. It is above $\zeta$, below $\Lambda$, has cofinality $\rho>\chi$, and is absorbed on the left by all the indicated periods including $\chi$. The earlier services, including horizontal service at the $\chi$-multiples, are therefore cofinal there.
   If the interval presentation for cycling through layers needs an ordinal horizon above $\Lambda$, its cardinality is at most $\Lambda$. Use a separate order of this size, as allowed in the construction. See also [the separate check of service periods](ad-classifier-large-calendar.md) for the version where both horizontal and vertical periods use the short sequence.

4. **Small forcing.** Ccc forcing by an algebra of size at most $\kappa$ preserves the cardinals and cofinalities used here, preserves $2^\rho$ by counting names, and does not change ordinal exponentiation. Thus the same choice of periods works in the reference experiment after the change of ground. The smaller width alters none of the operations used to test the universal sentence. Its tests use only the small descriptions and their extension rule.

## 3. Well-orders in place of ordinals

We specify how to state the existence assertion over a weak base. This step matters when the ordinals of the base stop far below its well-orderable cardinalities.

Let a **coded presentation** mean that each required ordinal comes with a well-ordered carrier. It suffices to give a well-order of the ultimate horizon with a last index appended and use its initial segments and suborders, or to give a family of well-orders with explicit comparisons. For ordinal parameters outside that horizon one may use additional carriers. Cardinal operations, ordinal calculations and recursion histories are witnessed by the relevant graphs, isomorphisms, order sums or lexicographic products, and by the tables of earlier results. Minimality of a cardinal is tested against its initial segments. The test of well-foundedness quantifies over all subsets of the carrier in the ground. The algebra, action and filter themselves are ordinary sets in the ground. The verification of the construction uses operations on finite types over this information.

Here is the bound needed to apply the lemma of the preceding note to **existence**, with starting carrier $\omega$ rather than an already supplied system. Use the convention that a fixed finite type over $\omega$ can be raised finitely many times as needed. The integers, $\kappa,\kappa^+,\rho,\Lambda$, and all calendars inject into such types by §1. In the local theory choose isomorphic copies on those carriers from the beginning. Histories on the full array use at most $\Lambda$ bits. The probability algebra has size at most $\Lambda$ by countable terms and metric completion. Terms, functions, their Boolean graphs, all subsets of the carriers, supports and diagrams are fixed finite types. The entire history of recursive choices is a relation indexed on these carriers, since a memory of any height lists previous indices. In particular no tag must contain recursively nested earlier tags in its encoding. All possible auxiliary declarations on the scheduled carriers are bounded by the powersets of these same sets.

Consequently the assertion of existence with all the indicated construction data has a bounded form, after adding finitely many finite-type operations. Apply §2 of the preceding note with $a=\omega+1$. In the coded structure with Collection the well-orders have ordinal order types. The construction just described produces a coded presentation on the fixed finite types. Reading that bounded conclusion back gives a presentation in the original Zermelo ground. This argument only needs existence of the algebra with its action and support filter and the construction data. It does not ask the ground to contain its own generic.

Conversely, for any such supplied coded presentation, apply that lemma again with a transitive container large enough for the given data. Well-foundedness in the coded structure is the correct *internal* assertion because it has every ground subset of each copied carrier. The internal order types recover the ordinal computation in the local choice theory. Use the bounded classifier arguments of the preceding note there. The only conclusions returned to the original ground are the Boolean identities on the named finite domains. Apply the external genericity argument on those domains over the transitive ground. At no point does the interpretation require the coded schedule to be well founded in the external universe. Only the actual ground names require external induction.

In this coded convention there is therefore a version where $\mathrm{ZC}+\mathrm{Ranks}$ both supplies the system and suffices for its Boolean calculations, relative to the classifier proofs. For the exact original schedule the safe statement remains the [conditional one](scfa-bounded-zermelo-and-local-collection.md).

For a single convention covering both applications, one may allow any ground cardinal $\rho\ge\kappa^{++}$ and $\Lambda=(2^\rho)^+$ in the coded presentation. The proof of the Boolean identities works with $\rho$ and its data supplied, by including them in the transitive container. The existence argument uses the least permitted $\rho$. In the original ZFC application the ordinary longer schedule witnesses the same construction requirements, since both sorts of schedules give the same free law at fixed width. This gives a common weakening of the presentation axioms. Equivalence of differently specified presentation axioms in arbitrary ZF models has not been shown.
