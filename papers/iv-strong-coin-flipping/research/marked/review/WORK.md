# Working note on old parameters and simultaneous readings

This note records the change from a single-law obstruction to a size lower bound and the distinction between two kinds of uniformity. The accompanying [claim ledger](INVENTORY.md) gives the dependencies and application checks. The [marked construction review](REVIEW.md) records the separate source argument. The new section is marked-laws.tex, SHA-256 a202657e615dc18b68d9eee9f966eb1d77a62e189e0ca3f2c91638a16e7ffa0e.

## Preserved antecedents

In the shared source inventory the two source files are under research/canonical-n/vp-symmetric/.

* scfa-homogeneity-transfer-the-marked-extension-excludes-the-prescribed-law.md, SHA-256 398e6262ddf1bf5a2161f03e2c63d2e046f900f56386a579d459556e0b42c264. Sections 1–3 supply finite packings and the distinction between symmetry of a name and the action of actual permutations of the forcing. Section 4 identifies the intended application to the prescription.
* scfa-homogeneity-transfer-singular-marked-laws-with-the-same-one-bit-witness.md, SHA-256 7dedf84c0cabafa93b546ee7da9ef0f76c3f6b31685249a33920ba77c63d9cd6. Section 1 supplies both obstructions on \(B\), section 2 the addresses outside the readout of a mark, and section 3 the old function family, mutual singularity and failure of the unrestricted joint reading. The section in Paper IV proves the required facts rather than taking either note as a theorem.

The earlier stages of the construction itself are preserved in research/orderable-images/development/. Files rr-mark-model-1.md through rr-mark-model-3.md are candidate arguments. The TeX fragments rr-inventory.tex, rr-reindexing.tex, rr-schedules.tex, rr-law.tex and rr-auc.tex treat separate components. The assembled version and checking evidence are pinned in the review. The December 30 application notes use that particular construction.

## Why a specified law is impossible

Below a closed condition \(p\), write \(L\) for its domain. The event \(b(x)\in L\) has arbitrarily many pairwise disjoint translates by the old finite packing. Thus it has mass zero simultaneously for every invariant mean. Given a finite prefix \(s\) of a fixed stream of a mark field, let \(E_s\) require \(b(x)\notin L\) and prefix \(s\) at that mark. A closed condition supporting a putative old-parameter definition of a unique law decides every rational threshold for that law on each of these events. Any nonempty proper prefix cell can be sent onto any other by a bijection of mark fields, moving the complement onto the complement. Acting only outside \(L\) fixes \(p\). The generic extension and the defining parameters are the same, so every such cell must have the same value. The two prefixes \(0,1\) partition a mass-one event, whereas \(00,01\) partition the first of these two pieces. No finitely additive probability has these values.

This argument treats one identified law. For a definable set of laws an individual law can be permuted. In particular comparing two separately realized rational cuts need not give an equality for any fixed member. The following replacement avoids selecting any member invariant under the forcing automorphisms.

## The strict threshold

Let three disjoint mark-field cells exhaust the field space. One may take \(0,10,11\) as prefix codes. Write \(D_j\) for the complement of the \(j\)-th cell. Every mark field lies in two of the \(D_j\). Hence for every mean \(v\) the three events \(E_{D_j}\) off the domain of \(p\) have masses summing to 2. One of these masses exceeds \(1/2\). This strict bound is important. A partition into two equal cells only gives a weak inequality, under which a measure could identify two distinct requested indices at once.

Decide only the three assertions that a witness exists in the family for such a strict bound. The same closed \(p\) decides them, hence forces at least one of them positively. Under any relabelling of mark fields off the domain of \(p\), that assertion supplies a possibly different witness in the very same family. No comparison of two individual witnesses is necessary.

Use the first half of a mark field as the index \(y\in K\), and its remaining half as a free field. The fibre at \(y\) and its complement are each equinumerous with \(K\) in the old model. Any such fibre can be carried to the fixed successful \(D_j\) by an old bijection. For each \(y\) some law witnesses strict mass above \(1/2\) at that fibre. Conversely one law can do this for at most one index. The resulting map is onto \(K\) after assigning zero to the laws with no successful fibre. This yields a cardinal comparison in the surjective direction without asserting an injection of the board space into the family. The lower bound applies in particular to families defined using any fixed boards or ordinals as parameters. Their new members may use the generic marks.

## Two simultaneous quantifiers

The old row exchange uses a set of positions disjoint from the countable positions determining the one-bit involution. For an address \(t\), a bit from a singular test records whether a specified infinite subsequence is zero. A prescribed old board can be added to this readout by a bijection of mark fields preserving every designated stream. This exchange is allowed because conditions prescribe arbitrary mark fields. It generally changes the probability of a singular test. Treating it as a measure-preserving permutation of the old raw sample would invalidate the argument.

After packing \(a\in B\) and \(b(x)\) into one key, apply the exchange given by \(f(a)\), for an old \(f:B\to K\). A fixed old real image of possible \(a\)'s is contained in the frozen inventory. Its keys are all new at the first physical trial, and their seed rows are disjoint. Old autonomous completeness acts once, over all pairs of a code and an address. The resulting law in the transformed generic therefore reads \(f\) simultaneously on each specified image. Distinct functions can be separated on a singleton, so the law family cannot inject into \(K\) because even \(B\) cannot.

Allowing any image of an ordinal times the reals requires the range lemma. It gives an old real-image cover for that whole image, avoiding an assumption of ordinal null completeness in the new law. Allowing all of \(B\) would give a false result. With \(x\) and \(f\) fixed, every condition has an extension setting a contrary reading at a key missed by its domain. The family of conull events has empty intersection when all indices are imposed. This also distinguishes pairwise mutual singularity of the laws from the existence of a single partition separating the full family, which this proof does not assert.
