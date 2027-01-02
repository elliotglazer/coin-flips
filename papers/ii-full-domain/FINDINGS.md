# Findings and resolutions for Part II

Part II · 2 January 2027 · 75 pages · Public version 2.0.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Public release check

**II-P1. Historical coverage.** The two predecessors have different application sections. The new paper incorporates the later public developments, including full outer measure and simultaneous vertical-section conclusions. The [D13 record](history/D13/SOURCES.sha256) and the [D3–D13 map](history/VERSIONS.tsv) preserve those inputs. The D10 bibliographic edit is carried forward with both original and distributed hashes [as before](history/EDITIONS.tsv).

## Findings for version 2

- **II-F20, random forcing.** Names for the digits give an embedding below a condition. [The tail lemma](random-extension.tex) identifies the remaining extension by reweighting and extending the embedding in both directions. See the [author record](review/v2/random-extension.md) and [separate check](review/v2/random-independent.md).
- **II-F21, scope of the spectrum.** An ordinal obstruction leaves sites incomparable with $\kappa$. The [site check](review/v2/random-sites-independent.md) handles these by a well-ordered family of partial readings, a common local model and identification by a cylinder. The law proves nullity but never appears as a parameter of the exceptional event. Corollary 6.5 is an author deduction from that calculation.
- **II-F22, collision and stopping.** Choosing an identical pair could depend on a missing column. Use eventual equality throughout. For countably many tables the common pair reduces the thresholds to a finitely supported family. Increasing finite time bounds cover every terminal record. See the [games review](review/v2/games-size-check.md).
- **II-F23, cardinal bound.** A Fubini measure on one arbitrary site does not automatically supply laws on its quotients. The abstract, §1 and §9 state the family hypotheses. No simultaneous choice of laws is needed.
- **II-F24, expanded schemes.** A proper class of boards cannot serve as a set parameter. Use definable rules on each orbit and induction on actual formulas. The first draft omitted common binder data in the converse with all ambient predicates. The corrected §11 codes them on one set. The earlier countable example and Example 11.7 are documented in [the coherence record](review/v2/coherence.md).
- **II-F25, isomorphism.** Requiring a new report for each instance would be vacuous. The report must be fixed across parameters. The swap argument gives fullness before agreement of the integers, and induction on the represented image gives surjectivity without external standardness. Averaging translates of a fixed frequency test identifies the probabilities even though individual reports can be biased. The [independent review](review/v2/rigidity-independent.md) covers this order of proof.
- **II-F26, quotients.** Pulling back by a quotient map can concentrate on a null class of coded boards. No identification of laws on arbitrary quotient sites from that coding is claimed. Theorem 12.2 gives the exact additional report criterion, and 12.8–12.12 give partial substitutes. Full preservation from the single report without further hypotheses remains open. This is a restriction of scope.
- **II-F27, notation.** In the final assembly the zero class of a comparator is $\mathcal Z$ and the null ideal of a probability is $\mathcal N_\nu$. Only the notation changed in the retained comparison proofs. All conclusions use the same definitions as before.

See the dated [working record](WORK.md) and [reviews](review/v2/) for the affected inputs, their hashes, the alternatives tested and the stated qualifications. The current text supersedes provisional assertions in the drafts.

## Previous record

The following is the [public 1.4.0 record](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md), including its earlier history. Numeric references and verdicts apply to those inputs. Links to superseded components refer to the saved sources or to the immutable earlier release.

[Proof inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [D13 inputs](history/D13/SOURCES.sha256) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

**F29. A conull event for every line.** Applying Theorem 14.1 to each vertical separately leaves a real-indexed union of exceptions. The common witness and disjoint blocks in [Lemma 12.5](history/public-1.4.0/applications.tex#L681) handle the simultaneous quantifier. A witness is used only for a single section of a specified event. Resolved in D13.

**F30. Which height law?** Reversal of integrals requires the actual law of an array of samples, with commutation. [Theorem 12.6](history/public-1.4.0/applications.tex#L711) assumes a point-null pushforward of the same board law. [Corollary 12.7](history/public-1.4.0/applications.tex#L769) uses the associated binary pushforward. Theorem 14.1 continues to allow any fixed total extension of length for its single-board conclusion.

**F31. Conditional distributions.** For fixed heights the summands can have different laws. Their means are zero after pointwise centering. The variance calculation needs only pairwise independence and the uniform bound. In the other order, one witness at a fixed bad board gives a common nonzero mean. [SQ3–SQ4](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) check the reversal and extension from dyadic tests. Allowing the whole test family to depend on the sample would fail by the graph example on page 38. The [additional review](research/sections/ROW-AVERAGING-CHECK.md) reported no outstanding gap for the fixed-family statement.

---

# Part II · Findings for version 1.3.0

[Proof inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [D12 inputs](history/D12/SOURCES.sha256) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

**F26. Uniformity in the cover.** Proving the miss probability zero for one positive test would leave an unjustified real-indexed union. The [row construction](research/outer-measure/range.md) instead considers a single event on the product with $2^\kappa$. When the rows in $A$ have been fixed, the witness is needed only to bound the probability on the complementary rows. The existential event is measurable before selecting any witness. The author checked the order of the integrations and the use of Lemma 4.1 in OZ1–OZ3.

**F27. Which part of Theorem 12.2 is used?** The [first proof](research/outer-measure/first-proof.tex) cited the disjoint translates calculation. Applying the whole theorem with $Y=T$ would require a law on the larger board. The final proof spells out the calculation for the given law on $\kappa$. The abstract now explicitly specifies a well-ordered cardinal. See OZ1–OZ2.

**F28. Two meanings of size.** The distribution of a single coordinate is a total extension of length. Every realization of the range is a well-orderable set and has zero probability for this extension. Theorem 12.4 concerns Lebesgue outer measure via interval covers. The tests in its second assertion are fixed in advance. If tests could be chosen after sampling, the complement of the range would be a positive test that is missed. The author checked the endpoints, rational coding, and arbitrary small enlargements in OZ4–OZ5.

These were author checks of the new proof. The earlier reviews retain their original scopes.

---

# Part II · Findings for version 1.2.1

[Proof inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Current source list](history/D11/SOURCES.sha256) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

**F24. Access to the comparison on page 44.** D10 gave a pointer to the finite-tuples lemma of Part III. That manuscript is outside this release. The proof of the two-row case in the SP4 record suffices. D11 includes the argument in the text and retains a bibliographic reference for attribution. The author checked the support issue, the two full-law integrations and the last countable union in P2. No input from Part III remains necessary.

**F25. Historical references.** Some earlier links pointed outside the distribution. The public package includes the relevant mathematical studies or extracts, with an [input ledger](research/antecedents/ORIGINS.tsv). The [version map](history/VERSIONS.tsv) gives the exact TeX sources here. The [edition map](history/EDITIONS.tsv) records URL removal in D6–D10. The D10 findings header originally linked the D9 list. The link below now identifies the D10 inputs. Earlier objections remain with the versions they concern. No mathematical conclusion was changed by these editorial repairs.

---

# Part II · Findings for version 1.2.0

[Inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Research](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RESEARCH.md) · [D10 source list](history/D10/SOURCES.sha256)

**F19. Width and uniformity.** The exploratory question asked for the least regular width whose power set escapes surjection from the reals. This alone does not provide the well-ordered family of masks used here. The [initial reduction](research/patterns/stationary-patterns.md) also needed a stationary partition. In D6–D9, (25) is one simultaneous family indexed below the surjective bound. Lemma 15.1 derives the cofinality width and the separating functions directly. The construction uses neither a stationary partition nor a choice of representatives. No leastness is claimed. See SP1–SP2 and the [ordinal note](research/patterns/uniform-injections.md).

**F20. Simultaneity.** A separate null exception for each tuple would leave an arbitrary real-indexed union. The [D6 and D7 review](research/patterns/PATTERNS-D6-CHECK.md) checks the finite limit on bad shifts per tuple, regularity, the supremum of successors, and the order of the almost sure and universal quantifiers. D7 adds the comparison with Theorem 12.2. The initial finite-mask suggestion and its review came from the same contributor. Theorem 15.3 is proved using the earlier parts of Paper II. The comparison with Paper III uses autonomous completeness only for the countable rows. See SP3–SP4.

**F21. Circularity risk in the LM example.** Taking a sequence of unrelated covers or invoking countable additivity while proving it would leave a gap in ZF. D8 uses clopen exhaustion for one open set at a time and strictly defined finite level sums. Compact and open approximation of a general set at one tolerance suffices. The two finite integral identities then supply countable additivity by CH1. The [D8 review](research/patterns/LEBESGUE-D8-CHECK.md) confirms this argument. D9 spells out that the interleaved probability at this point is finitely additive. The reference to the model from the finite support paper is separate from the proof of Proposition 5.6. See LM1–LM4.

**F22. Chain closure and use of the ideal.** D8 strengthened Lemma 4.1 from well-ordered null unions to continuity along all inclusion chains. Its introduction to §15 still said the lemma only allowed well-ordered unions. The reviewer flagged this wording. D9 corrects it and retains the precise limitation on arbitrary real-indexed unions. The original well-ordered assertion follows by induction. D9 also states explicitly how the ideal recovers the measure, by (5) and Proposition 2.4. These changes are checked in CH1–CH2.

The D9 author check covers the entire revision. A [focused follow-up](research/patterns/LEBESGUE-D9-CHECK.md) confirmed the last changes after the D8 review.

**F23. Natural hypotheses in D10.** The simultaneous family in (25) ranges over all ordinals below the Hartogs number. The quotient convention handles finite quotients by using countably many copies. The proof of SP0 supplies the equality with the surjective bound by considering a single putative ordinal quotient. The preceding version's sufficient assumption remains stated at the end of §15. The author checked the final formulation, the unchanged translation proof and its consumers in the abstract and introduction.

The [source history](history/VERSIONS.tsv) records which file supplied each version. No unresolved proof issue remains for the claims in this version.

---

## Earlier findings at D5 and before

Read version-specific references in the record below alongside [the D5 source list](history/D5/SOURCES.sha256).

# Part II · Findings for version 1.1.0

[Inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Handoff](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RESEARCH.md) · [Final source list](history/D5/SOURCES.sha256)

The D3 source list hashes to `6cae46f9bff143ade2efb5b0d272b119c2ea9a06f816a5de46fcb3fd709fb788`. The first integrated PDF hashed to `8d4ca658eaa17a8f334ede2faa2cbdc2d88ff3dcac6e440a7b927d9a0be365d5`. Its seven additions or changed sources survive in [history/D3](history/D3/). Use D2 for the other six inputs. The [D4 source list](history/D4/SOURCES.sha256) hashes to `1f4b5980487dfd9969372ed6921e2cdb3cd4ec550d6cdc555ff0e2ed11dde5df` and the 42-page D4 PDF to `ab92a8121423229393cfa0db3736369b8f21bd9442b6fbea4e7a195fbabd9bad`. The [release record](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md) binds D5.

**F13. Totality at general biases.** The earlier F07 reduction did not imply that general totality was insufficient. The [new proof](totality.tex) in D3 and D4 uses totality to order the centered functions, reflect multiplication by an integer, and sample bounds on both sides. The first test for use of the theorem being proved is Proposition 4.2, which was proved without the new equivalence. D4 also makes the immediate converse (v) to (iv) explicit. The argument does not infer comparability from trial-null reflection alone. See [the sign argument check](research/extensions/TOTALITY-TEX-CHECK.md) and [the assembly check](research/extensions/II-1.1-CHECK.md).

**F14. Choice and geometry.** D2 only gave the circle illustration. [WP0](research/extensions/WEAK-PARTITION-CHECK.md) checks simultaneous choice. [VE0](research/extensions/VOLUME-CHECK.md) checks the three direct prohibitions. D4 clarifies that the duplication citations are background. No arbitrary invariant cube law is assumed to satisfy Fubini.

**F15. Quantifiers.** One exception per target would not give Theorem 14.1. Corollary 10.2 fixes a board using binary digits. Each outer bound then applies deterministically. Doubling the restriction shows why the extension must be fixed first. See [AP0](research/extensions/THREE-APPLICATIONS.md).

**F16. Stationary splitting.** D4 eliminates a simultaneous selection of clubs. An atom would yield a free ultrafilter via first mismatch, contradicting 13.3. Regularity gives binary club intersection. This works at every regular uncountable cardinal.

**F17. Definability.** Arbitrary unions over nonstandard lengths need not preserve nullity. Translate the one event of having a nonstandard coded segment. D4 adds the remainder decoder and corrects display punctuation. The bounded maximum proof works for both decoders.

**F18. Category and cardinal notation.** D5 adds 13.4 and 14.4, with both conclusions in the abstract. A single meager set is fixed before choosing any well-orderable set. A single probability-one event handles all intervals. The notation for both beth numbers was inserted in 12.3. The quotient hypothesis and the proof are unchanged. See C1 and C2 and the [D5 review](research/extensions/CATEGORY-CHECK.md).

**Author recheck.** D4 passes the [focused §14 check](research/extensions/SUBSETS-CHECK.md). I also checked the revised title, abstract, labels, references and proofs through Appendix A against [the updated inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md). The D3 reviews apply at their stated hashes. The final source has no unresolved premise within the claimed scope.

---

## Original findings through version 1.0.0

The next ledger records the D2 verdict at its original scope. F13 above updates F07 for totality.

# Part II. Findings and final checks

[Author inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Independent mathematical review](review/FINDINGS.md) · [Review history](review/HISTORY.md) · [Application findings](research/laws/FINDINGS.md) · [Research notes](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/WORK.md)

1 January 2027. The full issue records II-A01 through II-A27 in the linked review and LA01 through LA09 in the linked application findings form part of this ledger. They are preserved at the versions they describe. The crosswalk below gives the dispositions in the assembled paper. Earlier arguments and alternatives have different scopes. Where a stronger result replaces an earlier one, the earlier review is not taken to establish the improvement.

## Versions

The following SHA-256 digests identify the source lists and the PDF builds at the indicated checkpoints. Each source list binds all ten TeX files, with standalone reproductions in the corresponding directory. The PDF digests for the earlier builds are observations, not claims that those superseded binary files are included. The last PDF is the supplied author build. A release build with different TeX metadata can have another digest.

| Checkpoint | TeX manifest SHA-256 | PDF SHA-256 | Scope |
|---|---|---|---|
| [D0](history/D0/SHA256SUMS) | 8334e891c238140be2819257a4871c98d3730c0450bf0d624d825d509bcc312c | 3f523635d249a24e3717264429d812b1a6cf98033e014371c11f2a68bfcb371a | First full assembly, 32 pages |
| [D1](history/D1/SHA256SUMS) | c5e7246f16f2419feb699208e656cf288e014f029d80b9f0c2ec86a64bc64b29 | 04e5ef7d95bd713e656eb82954c6c779fc967193c7fa3ad24f79773bf37c9280 | Strengthened representation, reflection, commutation and cardinal bounds, 33 pages |
| [D2](history/D2/SHA256SUMS) | 13d6b7c0d30562cec73a3c2e959446df527c8f0b15e11a80e74c795a44131fe2 | 1ea0fca15833eaf25d89ca36fad4280bc2d52dcb9b17814a91878fe62f34663c | Full author text, 34 pages |

The [component inventory](research/laws/INVENTORY.md) binds the N1, A1 and A2 texts. A2 appears verbatim in D0. N1 is unchanged in D0, D1 and D2. The [review inventory](review/INVENTORY.md) identifies the older source labels, intermediate inputs, assembled texts and final comparison. The review manifest had SHA-256 6fc1103ec193a06b043b67aea53e9216604cb6d8287024ad31631bc0a8d7d742 before the source locations in the inventory were updated. The [public review manifest](review/SHA256SUMS) has SHA-256 d2b1499f6528dfe803f6ad9e45d6cd7be999f6beb1141fc6b2947d8a1a81b683. All fourteen files were checked as raw bytes. Earlier prefix versions are described in [review history](review/HISTORY.md).

## Dispositions

**F01. Definition and abstract, II-A01, II-A16, II-A18.** The abstract in D0 could have suggested that the two section identities for a single splitting alone were the hypotheses on a board law. D1 names position permutation invariance there as well. In §2 the common enumeration on both halves makes success sequences literal interleavings, as required for Paper I. Rechecked even for a constant success indicator. The cardinality of the inverse image and any existence of a section selector play no role. Closed in D1. See I1 and T1–T2.

**F02. Countable additivity, II-A02, II-A17–18.** A compression result for the binary alphabet alone would not justify the countably many partition labels. The first large label argument is included beginning in D0 and the two track comparisons are proved for arbitrary rows. The independent quota argument in [direct inputs](review/DIRECT-INPUTS.md) remains an alternative. Checked the strict slack at zero limiting frequencies, the inherited quotas for noneligible classes, deterministic matching of new targets, and the lift to entire label fibers. Closed. See T3–T5 and [the original finite-orbit note](history/finite-orbit-and-gap.md).

**F03. Finite expansion and matching, II-A07, II-A17, II-A19.** The final proof uses a finite calculation for each pair of the three specified subgroups and constructs the invariant projection directly. No outside spectral theorem, group property, selection of ergodic components or choice of a matching for each probability is assumed. D1 makes the central commutator and path orientation explicit. It uses [the marker estimate](review/MARKERS.md) to derive small conditional cylinder weights from separation alone. Rechecked separation separately in the row, affine and column actions. The conditional masses of the two events still require the independent averaging arguments there. Closed. See M1–M4, R3 and K4.

**F04. Uniqueness and singularity, II-A08, II-A20, II-A27.** Concentration of frequencies proves uniqueness among board laws with nested null ideals. It does not apply to a numerical competitor of unknown section behavior. D1 uses equal finite partitions and rational cuts to prove uniqueness even among those competitors. D2 explicitly restricts the conclusion to the comparison order of a board law. Two unrelated probabilities on a two-point space giving the first point different weights below one half illustrate why arbitrary orders would not suffice. Distinct board laws are singular by a frequency test. The addition test and comparison pullback prove the separate commutation dichotomy. Closed. See T5, M4, S4 and [the commutation note](review/COMMUTATION.md).

**F05. Reflection, II-A09, II-A11, II-A21.** The D0 countable obstruction was strengthened in D1. An inclusion embedding below one trial-null event works for each specified well-ordered family fitting the address set. The null-union lemma applies to the given probability and the fixed reindexings before the array is chosen. The test of a first successful section uses the other batches, so selection of the first hit does not insert a dependence into the comparison. The well-ordered intersection of total preorders is handled separately. Different rows may dominate for different preorders, since their common union is above each row in every preorder. Closed. See R1–R2 and [the assembled check](review/ASSEMBLED.md).

**F06. Coded and full laws, II-A03–05, II-A22, II-A26.** Right invariance of the random tree map uses relabelling of inputs. Inversion and uniqueness use two pushforwards from the same given total law. A comparison between unrelated stream laws would not justify that integration. The direct sampler proof in §5 uses extra bits to force shrinking conditional prefix lengths, so external disintegration is unnecessary. D2 details why the Bernoulli calculus of Paper I applies to given Borel kernels, including approximation under the sum of two laws. This supplements the full-law proof and does not replace it. Endpoint concentration and simultaneous lack of ties are used freely only on a countable list. D1 specified tie and expansion defaults and gave an exact large-board recovery under the column test. Closed in the stated scope. See R4 and S1–S4.

**F07. Random involutions and the exact coupling, II-A06, II-A10, II-A12–14, II-A22.** A marked partner must remain in the transition history. The count ratio vanishes when the reference block has no occurrence, allowing the fallback mark there. The inverse moments are obtained only after mixing. Consecutive block inputs may overlap, which the two edge colors and Cauchy–Schwarz handle. Tied positive maxima in the coupling must be counted in the discarded-coordinate tail bound. The order is fixed output count, then cutoff, then sufficiently large shift. In D1 the block errors have an explicit summable square-root bound and the final fourth-root estimate is stated. The step from ordinary column laws to arbitrary array tests needs two applications of the column test. D0–D2 isolate this condition on a general board. On countably many positions Lemma 5.3 gives it. No unrestricted positive answer on arbitrary boards is claimed. Closed by proof and explicit scope. See K1–K4.

**F08. Observations and noise, II-A15, II-A23, LA01–02.** Priority ties are excluded only at the countably many visited entries, and transition errors are averaged along the actual predecessors. Empirical variation does not extend this result to atomless entire-row reports. The noise proof retains the top parity term and uses independent powers to remove the constant factor. Tail conditioning and raised exponents handle binary endpoints without deleting a large union of exceptional columns. The covariance estimate concerns pairs of functions. It does not itself identify an entire joint law. Closed. See O1–O2, N and [the component notes](research/laws/WORK.md).

**F09. General probability consequences, II-A24, LA03–06.** D1 separates the translation assumption in Theorem 9.1 from the distinct hypotheses of Proposition 9.2. The proof of the positive-hit statement exchanges integrations only for laws derived from the same law at each use. Approximation in the sign argument needs one fine partition at a time. The finite-pattern packing argument uses intrinsic finite index sets, so no countable sequence of approximating witnesses is selected. The single-stream result gives independence on coded Borel tests and checks finite overlaps before passing to countable lists. Closed. See L1–L4.

**F10. Cardinal obstruction, II-A25, LA07.** A2 and D0 required an extra choice principle to lift an arbitrary well-ordered list of classes. D1 changes the actual arguments to saturated well-orderable subsets and uses the array outputs already sampled as representatives on that run. It proves the obstruction for all well-orderable subsets in ZF. This supersedes C1–C2 and the corresponding paragraph of the component working notes. It does not assert general simultaneous choice of representatives. Checked the invariant choice of the first collision and the consumer in Corollary 12.3. Closed. See L5–L6 and [the strengthened proof](review/CARDINAL-ZF.md).

**F11. Other limits, LA08–09.** Simultaneous splitting of all perfect sets from the bare law was an exploratory target. Conull coverage of a projection does not give coverage of every label. The [component notes](research/laws/WORK.md) retain the obstruction. No unconditional assertion of that form is in this paper. The component build was a layout check, separate from the assembled proof review.

**F12. Half-open interval, II-A27.** Ternary digits 0 and 2 without a leading zero can give 1. The D2 map has first possible nonzero place at $3^{-2}$, hence range in $[0,1/3]$. At first difference $n$, the leading difference is $2\cdot3^{-n-2}$ and the whole possible tail difference is at most $3^{-n-2}$. Closed. See E2 and the final entry A3 in [the independent review](review/FINDINGS.md).

## Final author examination

D1 to D2 changes only the statement and stream files. The former changes are F04 and F12. The added explanation in the latter is F06. Rechecked the reported consumers of I2, including ordinary ingredients of the star construction and the full transfer step, and compared all remaining files to D1. The author checks in [the inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) cover the assembled results and abstract. The additional review covers the earlier sources, D0, D1 and the two final changed files at the hashes stated in [the review inventory](review/INVENTORY.md). Its [D1 report](review/ASSEMBLED.md) retains the two wording issues and the [appendix A3](review/FINDINGS.md) records their closure.

Each checkpoint was built with two passes of pdfTeX 3.141592653-2.6-1.40.27, MiKTeX 25.3, using the flags in [PROJECT.md](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/PROJECT.md) and a separate output directory. The final log had no unresolved references or overfull boxes. The package notice about disabled shell escape is expected. The title, coupling and bibliography pages were inspected on D1 and the closing pages again on D2. No computational result enters the mathematical proof.

The author check found no unresolved required input for the assertions as stated. The conditional scope of Theorem 1.5 remains as recorded in F07. This is tracked author verification with additional mathematical review, without formal verification or a claim of freedom from error.
