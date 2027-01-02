# Findings and resolutions for Part III

Part III · 2 January 2027 · 69 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Changes from assembly E

- **III-FC1. A law as an extra object.** Merely postulating a law before an argument does not specify the complexity of its existence. The new [§1](main.tex) codes the entire graph at type four, including a test for malformed entries. The [finite-type study](review/v21/cfa-types.md) distinguishes the basic upper bound from the shorter incidence prefix.
- **III-FC2. Quantification over autonomous families.** Encoding only families already indexed by streams could lose arbitrary disjoint families. Repeat nonempty blocks over their own sites, discard empty null supports and in the reverse direction use the actual quotient. For nested section tests a failed purported computation is challenged at an erroneous graph entry. See [III-C2–C4](INVENTORY.md).
- **III-FC3. Overlap.** The [final reading](review/v21/final-cfa.md) flagged the abstract's compressed sentence about joint laws. Two copies of the same fair bit and two independent bits have identical one-site probabilities. The revised sentence says explicitly that the blocks are disjoint. No proof uses substitution for overlapping reports.

## Findings for version 2

- **III-F20, degrees and exceptional ends.** A partial matching on conull domains need not preserve projections of the original relation without a control on exceptional ends. Proposition 2.3 uses robustness to control them. In 2.4 infinite degrees are allowed and the games compare expectations directly. The final null-section application requires every exterior. See [the axioms review](review/v2/axioms.md).
- **III-F21, law versus null tests.** A change to one nondegenerate coordinate generally changes its probability. Square-summable differences alone do not give equality of laws. Theorem 25.3 separates total variation, uniform absolute continuity and mutual nullity, retaining the support and countable-subset assumptions. The agreement of finite restrictions by itself does not establish agreement on an arbitrary test. The proof uses substitution.
- **III-F22, uniformity.** A sequence of finite witnesses approaching a supremum is not supplied by ZF. The unrestricted assertion is about the supremum. The singularity conclusion uses the stated hypothesis on infinite subsets of the disagreement set. The internal analogues quantify over definable tests.
- **III-F23, graph codes.** The earlier proof treated $y\mapsto\{y,j(y)\}$ as injective. A two-cycle of $j$ invalidates the assertion. In [§26](internal.tex) tag the source and streams in one injection on their union. Sort the distinct component codes for a set of size one or two and encode the size. This accounts for all elements in the transitive closure of the graph. The [recheck](review/v2/iii-comparison-check.md) includes the correction. The original wording is recoverable from the assemblies preceding D.
- **III-F24, dependence.** The relation between different strong axioms is now established in §2 for a given law. No forcing principle supplies an implicit hypothesis here. Deleting the unused preliminary ideal macro in assembly E left the compiled PDF byte-for-byte unchanged.

See the dated [working record](WORK.md) and [reviews](review/v2/) for the affected inputs, their hashes, the alternatives tested and the stated qualifications. The current text supersedes provisional assertions in the drafts.


## Previous record

The text below records v1.1.0 and its predecessors. Its numbering, notation, scope, file references and verdicts are historical. See [the predecessor source map](history/V1-SOURCES.tsv). Current claims and corrections appear above. Earlier identifiers retain their original meanings.

<details><summary>Earlier ledger</summary>

# Part III · Findings for version 1.1.0

[Inventory](INVENTORY.md) · [Working proof](history/STREAMS.md) · [Focused review](review/MUTUAL-D4.md)

**D16. Model and sampling quantifiers.** A fixed tuple need not stay random when the model is chosen from the observed rows. Both D4 and D5 put the model first and explicitly give the singleton obstruction. MR1–MR3 check that the parameter controlling the exception set can be reduced to one well-orderable family of codes. In particular this is a set-theoretic assertion in ZF. The real tuple itself is evaluated outside the inner model.

**D17. Scope of the introduction.** D4 made the AuC assumption explicit in §17 but left it implicit in its introductory paragraph before the standing assumption. D5 names it in both places. The [additional review](review/MUTUAL-D4.md) confirms the correction and checks the new proof and model convention. No additional hypothesis is used elsewhere.

**D18. Source states.** The [source guide](RESEARCH.md) gives exact inputs for D3, D4 and D5. The applications input of D4 and D5 is A4. The [D4 build](history/D4/SOURCES.sha256) had PDF digest ebfe99bdafdbd1a7b7a71322a9e7bf823db1aea38b919ea4eaf1cb4e8e94e059. The [release record](RELEASE.md) binds D5. Read the historical D3/A3 references below against [the source at version 1.0.0](history/V1-SOURCES.tsv). Numbered statements have the same numbers in both releases.

---

# Findings and dispositions for Paper III, v1.0.0

The completed manuscript has **Protocol_A tracked author verification**. This is a mathematical check of the stated claims and dependencies. Additional reviews and their scope are linked below. The [inventory](INVENTORY.md) uses the final numbering. The [work record](WORK.md) links the mathematical predecessors and additional derivations.

## Source states

All digests in the tables are SHA-256. An assembly uses a main source containing §§1–15 and the indicated included files. The current assembly is D3 with the accepted bias and A3. Earlier checks remain bound to their actual versions.

| State | Source | SHA-256 | Other TeX inputs and status |
|---|---|---|---|
| D0 | [history/D0-main.tex](history/D0-main.tex) | ee55ee5277ed992fec7fe095a6b1f1fa3e0b900f5fb0e6763ce02fb15957fa30 | Bias, no applications. Superseded, with substantive issues D07–D09 below. |
| Bias | [bias.tex](bias.tex) | 11ca4a9e7138c51ea3f5eed470cd3d9cf1c3bc6efd370db4a5f3df0b7a5b7b58 | All assemblies. [D0 copy](history/D0-bias.tex) is identical. The [review proposal](review/bias.tex) is an earlier version. |
| D1 | [history/D1-main.tex](history/D1-main.tex) | e649a2b4785e0000a95d4e3d50a141e4c05f767c5c30352a6cba41da87b3b1fb | Bias, A2. Revised finite, adaptive, continuation and domination arguments. |
| D2 | [history/D2-main.tex](history/D2-main.tex) | 54ab00396062c4dd7cd69fbfa8743491eb99de284a695c34c715f94bfaa8c102 | Bias, A2. Explicit application to trichotomy. |
| D3 | [main.tex](main.tex) | af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5 | First read with A2, then with A3. Adds the well-orderable case in 15.4 and cites two additional inputs in II. |
| A0 | [applications/history/A0.tex](applications/history/A0.tex) | f4085e1fcf6bc90c065f41cafcd9351173e3f5cc6bc9f0443f4d0389b2a5c18d | Applications initial source. |
| A1 | [applications/history/A1.tex](applications/history/A1.tex) | 0a6a4922bdf30d76d3ed127cc5d815150b2cdc4c0acb196c10db69c3ec2a3563 | Applications first revision including commutation. |
| A2 | [applications/history/A2.tex](applications/history/A2.tex) | 876eab3ae26dc5b3e61a0dc83f49e0a13797dedeb13fa2d83d9305646481905b | Small covers and the product variant. Included in D1, D2 and the first D3 build. |
| A3 | [applications.tex](applications.tex) | 55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c | [Archived copy](applications/history/A3.tex). Replaces the latter part of the commutation argument and adds 21.4. |

Historical included-file names are relative to the original working directory. To read an earlier assembly as a source unit, place copies of the indicated main, bias and applications files under their short names in a separate directory. D0 needs no applications file. These are the original substantive drafts with their original limitations.

## Core findings

The initial mathematical [review findings](review/FINDINGS.md) give evidence for Q1–Q6. The [D0 review](review/REVIEW-D0.md) adds Q7–Q11, and the [D1 review](review/REVIEW-D1.md) checks the repairs. D01–D11 identify the same issues at release level.

| ID | Affected argument | Resolution and downstream check |
|---|---|---|
| D01 | Q1, predecessor of 3.1 and 3.2 | A succession of one-bit words can leave no infinite data stream. D0 and later require each new word to have length at least two. Refining cylinders retains every dyadic demand. The augmenting-path proof now proves the finite matching step. The coupling and its inverse in 8.1 retain their prescribed data streams. |
| D02 | Q2, zero masses in 7.1 | Sampling on an interval of length zero has no meaning. Give each impossible answer a default in the positive support before forming packets. The discrepancy event is null in each row, with a simultaneous null union. This makes the changes used in 8.1 total. |
| D03 | Q3, reversal scope and signed groups | The choice of packets after an arbitrary inspection already entails a replacement principle. Theorem 12.4 fixes the rows in advance and states reversal invariance of the stop. The stronger equivalence 12.6 and Proposition 12.7 quantify over all boards, including the whole board for amplification. Lemma 2.1 allows signed finite groups as needed in 15.1. |
| D04 | Q4, 14.1–14.3 | Two independent arbitrary bounds yield the minimum. Each frozen value caps the other report. A maximum would lack this property. The split flags give precisely the needed minimum. No unrestricted countable substitution follows. |
| D05 | Q5, 7.3 and 15.3 | Biased copies are permuted, with translations implemented by swaps only on extracted fair digits. Countably many positions per stream suffice since starting with raw streams omits the real-addressed stage of 13.1. Separating measurable bits avoid choosing measurable inverses. Rechecked with II in D2 and D3. |
| D06 | Q6, retained trials in §§20–21 | One prescribed retained row suffices. A failure of the desired equality supplies a single row to retain. The [A2 review](review/REVIEW-A2.md) and component F02 check the order of freezing masks and integrating outside a row. |
| D07 | Q7, D0 lines 1008–1012 and 1055–1067 | On a constant shift configuration both groups fix the point, so unequal assigned averages cannot both hold there. D1 and later assert the flow and projection identities almost surely. The pointwise inequalities and antisymmetry still give a probability vector everywhere. The averaging lemma and reconstruction discard exactly the permitted exceptional events. |
| D08 | Q8, D0 lines 2439–2446 | Truncation by the original bound does not imply that a decoder applied to a nominal label \(l_j\) returns an input with that bound. Lemma 14.1 explicitly uses \(\min\{l_j,M_j(G_j(l_j,r_j))\}\). This is finite even on a failed decode. Equation (8) proves agreement in the generated joint law. Rechecked 14.2–15.3 with this formulation. |
| D09 | Q9, D0 lines 1857–1941 | A positive section at a later zero-probability record need not force positivity of earlier sections. Proposition 11.3 starts at the root or a prefix positive at each earlier length. These prefixes occur almost surely on the required positive event. The basic construction in 11.1 only needs positivity at the current prefix. |
| D10 | Q10, A0 lines 692–695 and 768–775 | A1 specifies nonempty perfect sets and requires potential addresses to be supplied by the sampling field and history, or by the fixed small potential set. Arbitrary dependence on the additional observation is excluded. A2 and A3 preserve this correction. |
| D11 | Q11, D0 finite targets | In ZF one may not enumerate arbitrary finite sets simultaneously. Corollary 7.2 enumerates the positive labels by first appearances in countably many copies. The simultaneous witnessing array exists by autonomous completeness. This also works on the biased board. |
| D12 | D1 finite branching, integer censoring and abstract | Discard unsupported entries on the complete address table. Use a final overflow interval, forced also when an earlier overflow occurred. This identifies the overflow probabilities exactly. Numbered active supports use first-rank events determined by lower inputs alone, with distinctness needed in only one system. M14–M15 give the checks. The D2 abstract adds the autonomy, enumeration and simultaneous hypotheses explicitly. |
| D13 | D2 transfer of the criterion from II | Equality from cylinders only applies on the generated measurable domain initially. Descending code ranks make the finite Boolean argument well-founded, and the auxiliary law avoids the all-ones column simultaneously. The [D2 review](review/REVIEW-D2.md) checks both points and distinguishes the numerical equivalence from automatic null reflection. |
| D14 | D3, arbitrary well-orderable positions | The existence of a fair law on a general given board cannot be assumed. Self-commutation of the trial board law permits the well-ordered null union argument using support minima. At interior bias manufacture the fair law by 7.3. The endpoints use simultaneous constancy only. The [D3 review](review/REVIEW-D3.md) and [bridge review](review/BRIDGE.md) verify these hypotheses. |
| D15 | A3, §§21.3–21.4 | An expected increment on two independent arrays forces equality of their random hit sets modulo the second measure. This gives the one/zero obstruction on all positive parts of one positive set without interchanging unrelated measures. Only two-cycles and loops need exclusion. The repeated-cover proof uses disjoint copies indexed by finite lists and bounded convergence at a fixed array, never an infinite interchange. M28a–M28c, the [incorporation check](review/REVIEW-A3.md) and the original [positive-piece](review/COMMUTATION.md) and [finite-power](review/COMMUTATION-POWERS.md) notes record the checks. |

The [applications findings F01–F08](applications/FINDINGS.md) are part of this ledger. F02–F03 overlap D06 and D10. F05–F06 refer to the earlier finite-sample proof in A2. A3 uses the new obstruction to replace that proof and keeps its conclusions. F01, F04 and F07–F08 concern unchanged parts of A2. The applications contributor also checked the A3 changes to the expected-increment argument, overlapping covers and finite powers. The author of the [core review](review/INVENTORY.md) supplied the earlier biased-board corollary and later commutation notes. Those checks on incorporated contributions are author-side checks. The [bridge review](review/BRIDGE.md) §§1–2 supplies a separate reading of the bias and column transfer. Its later sections are further research outside the scope of this version.

## Provenance and reproduction

The application source states A0–A3 and the D0–D3 main texts are actual TeX drafts. No mathematical passage has been reconstructed to fill a source gap. Two record links were localized for this archive. In the [A2 inventory](applications/INVENTORY.md) the component name points at its historical A2 copy. Its original digest was b13fa90162cb9d89c17dc4e80023412a8e11b405886583bf9fde15a6e8c4497e. In the bridge review a link to the historical trichotomy manuscript now uses a relative path in the same project. Its original review digest was 6c5fb8338a2aff863fb899adfbee11673e0162695d289fa5abb8a2b2bb56e593. Both changes concern navigation only.

The following are identification hashes of local **review builds** only. TeX output metadata can depend on the build environment. The [release record](RELEASE.md) identifies the distributed file and the series build.

| Assembly | Pages | SHA-256 of the review PDF |
|---|---:|---|
| D2 + A2 | 53 | 5f9585d5707fb84a79f1ebddbd21e1133dd33224aee47b14e7a482534ad86486 |
| D3 + A2 | 53 | 7511248c152b042f8cd6ee9edbcde2e4c4ebea5cfb692938f53ddfafc184a359 |
| D3 + A3 | 54 | 710940ea5e2f1443a44173efe4bb1a708013ad7689a9db3f463cf0b6251529a6 |

The last review build used three passes of `pdflatex -disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=scratch main.tex` from the paper directory with an empty output directory available for the first build. The installer flag is specific to MiKTeX. The final pass had no unresolved references or overfull boxes. Shell escape remained disabled. All 54 pages were rendered with `pdftoppm -scale-to 970 -png`. Visual spot checks included the new §21 and concluding pages and the earlier D3 rendering of 15.4. Neither typesetting nor sampling of rendered pages is a proof check.

The assembled title, abstract, main result, cited corollaries, qualifications on replacement and concluding questions were checked after the last substantive edit. The A3 change preserves the number and relevant assertion of 21.3 for its use in Paper IV. I found no outstanding required input for the stated results. The stated assumptions, open questions and limitations in [PROJECT.md](PROJECT.md) remain in force.

</details>
