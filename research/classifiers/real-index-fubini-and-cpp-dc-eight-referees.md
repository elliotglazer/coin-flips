# Independent audit of the fourth draft

11 December 2026 · Manuscript (earlier study outside this selection) · Markdown with the line numbering used here (earlier study outside this selection) · TeX (earlier study outside this selection) · Author's earlier dependency review (earlier study outside this selection)

## Scope

Eight GPT-6.2 Astra agents received separate fresh contexts and the same fourth draft. Each was asked to try to refute the argument, especially Lemma 1 at a countable limit, and to check an additional part of the proof. They were asked to work without previous reviews, earlier drafts or consultation with each other. The reports below are condensed. They are runs of one model with overlapping mathematical assumptions. They do not constitute external peer review or a formal verification.

**Finding.** All eight reviewers completed their audits. None identified a fatal flaw in the countable-limit argument or elsewhere in the parts examined. The most substantial request for detail concerns the cardinal estimate in the use of Lemma 4. The argument below supplies the estimate. All verdicts on Lemma 1 depend on the shorter-list results.

## The point at issue in Lemma 1

**A single table, lines 120–128.** A proposed counterexample would need a literal realization of an earlier segment which cannot be extended to realize the next segment. Mere failure of countable intersections of positive Boolean values would not suffice. For the notation of the paper the assertion to check is
\[
 \forall p\in P_{D_n}\ \bigl(p\le e_n\ \Longrightarrow\
   \exists q\in P_{D_{n+1}}\ (q\supseteq p\ \wedge\ q\le e_{n+1})\bigr).
\]

Here \(\le\) is Boolean refinement and \(\supseteq\) refers to actual entries. Prepare the prefix below \(p\) retaining \(E_n\). The required invariant at every intermediate closed prefix \(F\), including prefixes strictly between the two cuts, is that the enlarged table extends the restriction of the **original** \(E\) to \(F\). Its pin refines the old pin on every designated memory there. Its pin on the prepared prefix still refines \(p\). At a new tag, the old memory can reach past \(D_n\). It lies within \(F\), so the invariant and shorter decision give injective transfer. Take the new width above the number of old bookings on the entire list, the captured data and the block algebra. This leaves the full new width of unused dummy and output endpoints. Smaller order type gives positivity up to and including \(D_{n+1}\). The literal meet property at line 67 allows retention of every entry of \(p\). Only now does countable closure apply. The old enlarged hosts need not form a nested sequence. The literal conditions do.

**A diagram, lines 130–132.** Two issues need to be kept separate.

1. After renumbering the common array, re-encode each host's graphs using its induced ordering and the common positional data. Given those data and a subblock \(C\), use \(h|C\) as generator and reconstruct the inventories recursively. Line 185 allows recomputation. Reusing old ordinal indices after silently changing the generator order would be unjustified. The host subsets and index graphs are coded by one subset of \(\chi\) in \(W\). This avoids bounding the original sequence of definition ranks.
2. The selected joint code can introduce dependence between the hosts. Fix an original host pair. By comparison over the original coordinate intersection, the meet of their memory pins decides the equality of the two keys. The new positive memory pin is below both. It therefore inherits that decision. If the keys transfer to the same key, the original decision had to be affirmative, so descent supplies the key on the intersection. For equal outputs use the inverse there. This uses no conditional independence given the joint code. All these memory pins have shorter length. Only the final combined table invokes single-table positivity at the current length.

**Failure test, lines 488–490.** The example of a zero meet for individually compatible exterior bookings is a genuine failure of a stronger statement. It uses an exterior sequence of requirements built from blocks with sizes cofinal in \(\Lambda\). To refute Lemma 1 one would have to give the specified bounded hosts, complete tables and intersection restrictions. None of the reviews produced these for that example.

## Expanded estimate for the witness restriction

The most substantial request for additional detail concerns lines 104–108 and 224, using lines 185–198. The point is to keep a whole host of size \(\chi\) even if the shorter list has no last tag. The following is a proposed insertion in the argument, leaving the manuscript unchanged.

Work in \(L\) with an infinite \(\delta\) bounding the earlier locality bounds, the widths of the protected parameters and \(\aleph_0\), as in the statement of the diagram assertion. Suppose \(\chi^\delta=\chi\). Put \(\rho=2^\delta\). We have
\[
 \delta^+\le\rho\le\chi,\qquad
 \rho^{b_j}\le\rho^\delta=\rho
\]
for every preceding matching \(j\). Keep the small indexing bound \(\rho\) for the inventory on a queried block \(A\) of size at most \(\delta\). The earlier counting assertion with \(\kappa=\rho\) supplies it. Increase the bound on the **total retained positions** to \(\chi\).

Start with the entire old host, the supports of the guards and fixed parameter packet, and a countable support of the selected witness real. In one round there are at most \(\chi^\delta=\chi\) ground subsets \(A\) to query, at most \(\rho\) indices per subset, and at most \(\chi^{\aleph_0}=\chi\) Baire real names. The countable tag factor does not increase this bound. A forward reading adds countably many supporting positions. For an inverse class a countable maximal antichain gives countably many candidate source blocks of size at most \(\delta\). Thus a round preserves the bound \(\chi\). Use a single ground family of readings indexed by positions in the list and query labels, obtained from fixed raw names for the entire system and parameter packet. Individual locality of the answers would not establish locality of the family.

Iterate for \(\delta^+\) rounds. Each final query uses at most \(\delta\) positions, so regularity of \(\delta^+\) puts them together at an earlier round. The union has size at most \(\chi\). Reconstruct the restricted table as in lines 196–198. Its pin decides \(U(x)\) since the original host and \(x\) were retained. The original larger nonzero extension refines this pin and forces membership, fixing the decision's sign. This argument invokes the earlier inventory estimates. It does not require a new locality conclusion about the matching currently being added.

## Individual findings

| Review | Main attempted failure | Outcome and scope |
|---|---|---|
| 1 | An earlier literal commits to incompatible extra data, lines 120–128. | Prefix preparation and the original-table invariant give the displayed extension property. The old memory at a new tag need not be contained in the preceding cut. The later slab identifications were not fully checked. |
| 2 | A diagram selected in \(W\) conditions on the hosts and may involve unbounded definition ranks, lines 130–132. | Comparisons precede capture. Recomputing the indices with the induced host ordering is essential. Local verdict conditional on shorter-list results. |
| 3 | The passage from \(\rho\) to \(\chi\) could invoke a count on a list without a last tag, lines 106, 185–198, 224. | The expanded estimate above separates the local enumeration bound from the size of the retained positions. No circular induction found. Later probability arguments were outside the detailed check. |
| 4 | Shrinking a witness could reverse the decision, or gluing dependent realizations could fail, lines 104–116 and 144–164. | The restricted pin decides the membership test. A fresh right realization rules out a disagreement of two overlapping left realizations. Relies on earlier diagram amalgamation. |
| 5 | Uncontrolled ground parameters or a nontrivial kernel in random factorization, lines 51–65, 120–132. | The kernel yields a principal restriction. The prescribed generator and common positional data let the code recover inventories. The later grid laws were not independently established. |
| 6 | Infinitely interleaved classifier memories could defeat the symmetry extension, lines 315–352. | The real label encodes the interleaving pattern. Pullback recovers the original normalized table. The reverse injection uses all full-memory copies. The selection of names for DC is from one ground set. |
| 7 | Addresses can first occur at limits of small cofinality, or a first reply can be stale after conditioning on an axis, lines 250–270 and 445–451. | Only coordinates with sufficiently large cofinality are lowered. The reply at \((r^+,1)\) is fresh over the completed horizontal axis. The check relies on locality and the full schedule comparisons. |
| 8 | A high-rank event may not descend to a small base, lines 348–350, 414–418 and 451–461. A classifier for eventual equality might also contradict a zero–one law. | The proof localizes the membership Boolean and its rational section tests. The direct contradiction fails because invariance under finite flips gives independence from Borel events, with no established Borel approximation for the classifier's bit events. This review assumes the sampling lemmas. |

## What remains open to review

The limit argument has passed the stated attacks conditional on the shorter induction. The assessments do not certify the full consistency claim. In particular the use of uniform raw names throughout restriction and reconstruction, the identification of whole banks in the two schedule comparisons, and the interaction of these two arguments in the conditional experiment merit detailed independent verification. A proof that only checks individual coordinates of a reassignment without its whole graph in the preceding model would be insufficient.

The audit left the fourth draft unchanged. The following SHA-256 digests identify the version reviewed.

| File | SHA-256 |
|---|---|
| real-index-fubini-and-cpp-dc.md | `DE522728DA4F16ACBFDE2868D4BD7BF029053DA2F0EDDA57C31F21D17D9E3DD5` |
| real-index-fubini-and-cpp-dc.tex | `3D132BC98EFD03601C0CA47E7F111739AAF59C497BE9B2321D1B1C3D6E6D0421` |
| real-index-fubini-and-cpp-dc.pdf | `469677FF7D3A5BF2201EC89F20A618187CDF6C4A18E3DA9EBACF6F7333F6DDAF` |
