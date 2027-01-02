# New maps by comparison at bounded constructible levels

29 December 2026. This supplies (W) of [the ordinary lifting note](mitchell-transfer-ordinary-lifts-and-the-padded-charts.md). In fact it gives elementary maps for **all new increasing maps** of countable jump orders. We use the ordinary Mitchell charts lifted through the [two forcing steps](mitchell-transfer-a-local-choice-ground.md) and the two-sided extension lemma, §7 (earlier study outside this selection). No extension of Mitchell's theorem to an extra predicate is required.

## 1. Setup

Work in the actual outer extension where the charts \(Y_\beta\) of §§1–2 of the lifting note have been constructed. Use the ordinary term and fragment conclusions of [Mitchell, §§3.2–3.3](https://arxiv.org/pdf/1705.00208#page=12), including the finite-generator calculation in his linear iterate. “Old” refers to orders and maps in the original choice ground. Its \(\omega_1\) is still the current \(\omega_1\). This holds after the preparation and probability forcing, and after the collapse adding no countable sequences.

We recall the data. The charts \(Y_\beta\) for countable ordinals \(\beta\) are transitive models of ZF, with all countable ambient ordinal words below their respective heights \(m_\beta\), the same reals and the same board family \(B\). They are relative Chang models at these heights, so with transitive bases
\[
           Y_\beta=\bigcup_{\xi,\eta<m_\beta} L_\eta(B,{}^\omega\xi).
           \tag{1}
\]
Indeed the word spaces and the individual constructible levels are computed correctly. Initial inclusions are elementary. Every old increasing injection \(f:\beta\to\gamma\) gives an elementary embedding \(Y_\beta\to Y_\gamma\) fixing the common base pointwise. The maps compose.

The skeleton has blocks \(i\le\beta\) of length \(\omega_1\) after a common initial interval. A jump label \(x<\beta\) names the block at \(x+1\). The block map is
\[
        h_f(0)=0,\quad h_f(x+1)=f(x)+1,\quad
        h_f(j)=\sup_{i<j}h_f(i)\quad(j\text{ a nonzero limit}).
\]
Leave the offset in each block unchanged. The ordinal height \(m_\beta=\kappa_{k+\omega_1\cdot(\beta+1)}\) is the first critical point in the next block, available as a jump label in every longer chart.

Every ordinal in a chart is a term on finitely many positions. Equality and order are preserved and reflected upon any increasing placement of the finitely many positions, transporting the generator indices. This is just the finite iteration calculation. Even for a new map, each particular finite placement in an old ordinal is old.

For an increasing bijection \(u:A\to A'\) of arbitrary subsets of two jump orders pair the jumps in its graph and take the induced map on
\[
       S(A)=\operatorname{cl}(\{0\}\cup\{a+1:a\in A\}),\qquad S(A')
\]
by continuity, pairing zero with zero. Every new limit point is the supremum of a cofinal sequence of paired jumps. A jump after such a limit is strictly above it on its side since its block number is a successor ordinal. Thus the two closures are order isomorphic. Extending the pairing preserves every previous closure match. Applying old chart arrows carries the pairs to the closure matches of the transported correspondence. Pair values of the same finite ordinal term on corresponding positions, and pair words on these ordinals entry by entry. This is well-defined by the finite calculation and countable closure. Pair each real, each board and \(B\) with itself.

**Claim.** For any such \(u\), including a new one, first-order truth in the two charts agrees for finite tuples of these paired ordinals, words and common base parameters.

## 2. The two-sided construction

We recall the gap argument (earlier study outside this selection) in this notation. In a play of length at most \(\omega\), at each finite step we may ask to pair all current jump labels on either chosen side, using old elementary enlargements of the charts and retaining all previous pairings on their images. Along an infinite play the direct limits of the **whole** jump orders on both sides can be made wellordered.

Always use the original jump pairs, transported by the transitions, to index the gaps. For \(x\in A\cup\{\infty\}\) take
\[
          J_x=[\,\sup\{a+1:a\in A,\ a<x\},\ x\,)
\]
with right endpoint the end of the chart in the terminal case. Use the corresponding interval on the opposite side. Each individual interval is old by its ordinal endpoints. Within each such pair of intervals maintain an individually old increasing partial bijection, starting empty. Their union over all gaps may be new.

Schedule one original gap pair to be frozen at each step until all have been frozen. Amalgamate the two current intervals over their old partial correspondence by putting unmatched portions of the first before unmatched portions of the second in each common cut. Replace both intervals by the common order, pair it entirely and preserve it thereafter. These are old maps on the two whole orders since one interval and the two old local embeddings suffice to specify the change.

To pair all the first side, insert a block of length at least the first order type before every second-side jump and at the terminal end, with the following exceptions. At frozen intervals omit insertion before each member **and before the right endpoint**, or omit the tail if terminal. These finitely many interval exceptions are old, so the global enlargement is old. In each unfrozen original gap extend its old partial match by sending each unmatched block of the first side into the new space before the next matched point or before the original right endpoint, using the tail in the terminal case. Each of these local matches is old. Use the opposite construction on a reverse request.

The original points and intervals form a wellordered sequence of pieces unchanged in order throughout play. Every element of the whole limit is in one of these pieces. In a descending sequence the piece eventually stabilizes. A point gives no descent, and an interval is frozen as a whole at some finite step, excluding descent there too.

Consequently there cannot be a sequence of ordinal terms on one side nonincreasing after the old transitions and strictly decreasing infinitely often. The countable wellordered jump limit has a countable ordinal type \(\zeta\), old as an ordinal. For the canonical maps into it use the maps \(h\) of §1, leaving offsets unchanged. They compose even for new maps by continuity. They therefore carry the finite terms coherently into the actual ordinal terms of the chart of type \(\zeta\), preserving equality and order on each pair by the finite calculation. This would give descending actual ordinals. **No elementary map into the limit chart is used here.**

## 3. Bounded comparison

Take paired ordinal bounds \(m,\ell\) in the charts with \(m>\omega_1\) on each side. They need not be chart heights. We compare
\[
        L_\ell(D),\qquad D=\operatorname{tc}(\{B,\omega,m,{}^\omega m\})
        \tag{2}
\]
with its counterpart. Here \(L_0(D)=D\), successors take definable subsets with finite parameters and limits take unions. Include all four displayed objects in the transitive base.

Primitive labels for \(D\) are the members of the common low base, the ordinals at most \(m\), the word space, its words and the graph pieces of those words down to their ordinal entries. Use matched ordinal and word labels. Atomic membership and equality between paired primitives agree. To check coincidences, objects of rank below \(\omega_1\) in this description are fixed, since the common interval fixes all countable ordinals and the board data. A high ordinal is distinguished from the finite graph pieces, graphs and word space. The finite high pieces are \(\{n,\xi\}\) and \(\{\{n\},\{n,\xi\}\}\) for \(\xi\ge\omega_1\) under the Kuratowski convention. Their tests reduce to ordinal tests. A high graph is countably infinite, with membership by the indicated pairs, and is not an ordinal. The full word space is uncountable and is not an ordinal. It contains exactly the graphs of the right type and bound. For fixed low objects this last test is absolute, and for high graphs it is the coordinate test. These observations cover membership against the common base too.

For a member of \(L_\tau(D)\), \(\tau\le\ell\), use a finite recipe. It is either primitive or of the form
\[
          \{z\in L_\rho(D):L_\rho(D)\models\theta(z,\vec r)\}
          \qquad(\rho<\tau)
          \tag{3}
\]
with recipes for \(\vec r\) over \(L_\rho(D)\). Finite branching and descending stages give finiteness. Its ordinal data, including coordinates of the primitive words, use countably many generators. A paired recipe has the same formulas, paired ordinal stages and paired primitive objects. Stage inequalities agree. This is a prescription for an object on each side. We do not yet assume independence of such prescriptions across the comparison.

Suppose a formula differs in truth over \(L_\tau(D)\) on paired recipes. The initial case is \(\tau=\ell\). At every step first freeze the scheduled original gap as in §2. Old chart arrows transport each disagreement to the image bounds and recipes by elementarity, since (2)–(3) and satisfaction for set structures are definable. In particular a word is carried pointwise. We can continue as follows.

* A Boolean connective gives disagreement on a smaller subformula. For an existential choose a witness on the true side and a recipe for it. Demand pairing of the entire current jump order on that side as in §2. All its skeleton blocks now have partners, including limits. Transport the witness recipe by the paired positions. On the false side it cannot satisfy the matrix. Continue on the smaller formula at the same image bound.
* For equality of two recipes, two primitives cannot disagree. Otherwise let \(\rho\) be the greatest of the nonprimitive outer stages in (3). Both objects are subsets of \(L_\rho(D)\) by transitivity. For an object defined at stage \(\rho\) use its defining predicate from (3), and for an earlier object or a primitive use membership in that object as a parameter. Equality is the equivalence of the two predicates for all \(z\in L_\rho(D)\). Continue on this formula at the strictly smaller bound \(\rho\).
* For \(x\in y\) again the two-primitive case is impossible. If \(y\) has a defining stage \(\rho\) greater than the stage of \(x\), or \(y\) is defined at \(\rho\) and \(x\) is primitive, use the defining formula of \(y\) with argument \(x\) at the smaller bound \(\rho\). Otherwise \(x\) has defining stage \(\rho\) at least as large as any stage of \(y\). Then \(y\subseteq L_\rho(D)\). On the true side choose a recipe \(z\) for \(x\) as a member of \(L_\rho(D)\). Pair the whole true side as before so this recipe has a partner. If \(x=z\) fails on the other side, the equality step immediately gives a disagreement at bound \(\rho\). If it holds, \(z\in y\) differs. Use the defining predicate of \(y\) if its stage is \(\rho\), and otherwise the atomic formula on the two parameters \(z,y\) in \(L_\rho(D)\).

At bound zero only the primitive case of an atomic test is possible. Each move either strictly lowers the bound after the old transitions, or keeps its image and strictly decreases the finite logical complexity. The only extra equality test in the last bullet is reduced within that move. Infinite continuation would give infinitely many strict ordinal decreases, contrary to §2. This proves the bounded comparison for arbitrary partial jump correspondences.

## 4. From the bounded levels to the whole chart

Use two spare jump labels. Include the original charts by initial inclusions into one chart \(Y_\delta\), for a countable \(\delta\) larger than both jump orders. The parameter tuples are now in this common chart and the original truths are unchanged. Work for comparison in two copies of \(Y_{\delta+2}\) and pair also the new jump labels \(\delta,\delta+1\) above all protected positions. They name
\[
                       m=m_\delta,\qquad \ell=m_{\delta+1}.
\]
In either copy of the larger chart, the level \(L_\ell(D)\) in (2) is precisely the full \(L(D)\) computed inside \(Y_{\delta+1}\). Indeed that smaller chart has all the words on \(m\), contains \(D\), has height \(\ell\), and computes its constructible levels correctly. In particular the displayed level as an external set is a transitive model of ZF, by the usual constructible model over a transitive set in ZF.

Inside \(L_\ell(D)\), form the set
\[
                  Z=\bigcup_{\xi,\eta<m} L_\eta(B,{}^\omega\xi).
\]
The word spaces are correct by Separation from the full word space on \(m\). All the individual levels are absolute, so \(Z=Y_\delta\) by (1). Any fixed first-order formula over \(Y_\delta\) on the given parameters therefore becomes a formula over \(L_\ell(D)\), by restricting its quantifiers to \(Z\). The initial parameters are primitive in (2). The result of §3 applies. This proves the claim of §1. During that comparison the images of \(m,\ell\) need not remain the heights of charts. Only the initial reduction used their particular values.

## 5. Consequences

For any new increasing injection \(f:\beta\to\gamma\) use the full first jump order and its image. Send the ordinals by the finite term map, words entrywise, and keep the base data fixed. Each element of \(Y_\beta\) is uniquely definable there from a finite tuple of these parameters. This follows from (1) using a finite recipe over the appropriate word space, with the level and word bound as ordinal parameters. The claim transfers existence, uniqueness, equality between presentations, and truth of any given formula. Hence the prescription extends uniquely to an elementary embedding into \(Y_\gamma\). The actions on the parameters compose, so the full maps compose. The arrows fix every real and board, and every ambient countable list of ordinals at the source already belongs to it.

In particular for \(A\subseteq\beta\) take \(f\) enumerating \(A\) in order. The ordinal part of its image consists precisely of terms on the blocks in \(S(A)\) and the fixed interval, by lifting back the finitely many positions in any such term. Every word of these ordinals belongs to the image, since its list of preimages is present in the source. This proves (W) and gives the elementary submodel described in §4 of the lifting note.

The direct certificate is simpler. Use all countable jump orders and **all** increasing maps, with an ordinal label at each jump and common external real and board labels. Require elementarity, functoriality, the full \(\mathsf{ZF}+\Phi\) diagrams, wellfoundedness, preservation of labels and availability of all countable ordinal lists at each chart. Require all ambient countable board lists too, as holds by tagging. After the size reduction of §5 of the lifting note these are real-labelled structures and all the tests use only real and integer quantifiers. The maps exist simultaneously by the term prescription just proved. This gives a \(\Sigma^2_1\) assertion without a predicate for the old reals.

For decoding use the directed system over all countable subsets of \(\mathfrak c^+\), using their increasing enumerations and the inclusion maps of orders. Every countable family is bounded by the union. The direct limit is well founded, satisfies \(\mathsf{ZF}+\Phi\), has height at least \(\mathfrak c^+\), the same actual reals and boards, and contains every ambient countable list of its ordinals and of its boards after transitive collapse. The prescribed board family has size at most \(\mathfrak c\). The [bounded-test argument](strong-coin-flipping-and-the-relative-chang-model.md) now gives the actual closed inner \(C(B)\). This conclusion uses the universal form of \(\Phi\) over the board sort. It is independent of the means of transferring the existential certificate to the intended universe.

The reduct to (1) matters. A distinguished predicate for all old ordinal words would enter the construction as an additional basic test. The primitive comparison for its values on new paired labels is unavailable. Thus this proof does not transfer arbitrary predicates on ordinal words or arbitrary choiceless elementary chart systems.
