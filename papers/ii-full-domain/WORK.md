# Source history for Part II

Part II · 2 January 2027 · 75 pages · Public version 2.0.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Public edition

For provenance and any link edits see the [shared inventory](../../research/series/ORIGINS.tsv). Earlier papers, sections and working names are identified as at the time of review. Where a source has since changed, use the recorded source map rather than its current basename.

The random model, games, size bound, three internal presentations, coherent systems and simulation theorems make this a new edition. The application chapters and appendices follow them.

## Source sets

- [Earlier editions](history/V1-SOURCES.tsv) lists the filenames, locations and hashes needed to recover the preceding manuscripts. In Part II the working predecessor was [the public v1.4.0](https://github.com/elliotglazer/coin-flips/tree/0d37fb0d28f9173a7ef0271d851462b01563cf40/papers/ii-full-domain). The table also maps D10, with the original link edit recorded in [EDITIONS.tsv](history/EDITIONS.tsv). The earlier published tags are unchanged.
- [Working assemblies](history/V2-SOURCES.tsv) records each file in five snapshots. A gives the first collection of the new sections. B and C retain later integration work. D incorporates the last mathematical changes. E fixes the notation of the series. For any snapshot place the bytes at the indicated path under the name in the file column in an empty directory.
- [Earlier fragments](history/v2/earlier/) predate or supplement these snapshots. The drafts are not necessarily standalone TeX documents.
- [Review inputs](review/INPUTS.tsv) records all 64 pairs of a new review and a cited 64-digit source digest. The last field is relative to the repository root at the release tag. [The checker](history/revisions.py) verifies the bytes, accounts for the cited digests, follows the TeX inputs, and compares the final sources with the release. The individual reviews retain their original numbering and file labels.
- [Earlier development](https://github.com/elliotglazer/coin-flips/blob/0d37fb0d28f9173a7ef0271d851462b01563cf40/papers/ii-full-domain/WORK.md) is reproduced in the historical section below. Earlier verdicts cover their inputs only.

## Additional mathematical readings

- [Independent check of the three CFP presentations](review/v2/cfp-independent.md)
- [Coin flipping as part of the language](review/v2/cfp.md)
- [Paper II. Cardinal bounds and coherent systems](review/v2/coherence-size-check.md)
- [Paper II. Coherent systems and hereditary size](review/v2/coherence.md)
- [Independent check of the box games and internal cardinal bounds](review/v2/games-size-check.md)
- [Box games in Paper II](review/v2/games.md)
- [Paper II. Random forcing over the constructible universe](review/v2/random-extension.md)
- [Independent mathematical check of the random extension example](review/v2/random-independent.md)
- [Independent audit of the classification of sites in the small random extension](review/v2/random-sites-independent.md)
- [Independent audit of quasi-categoricity and simultaneous integration](review/v2/rigidity-independent.md)
- [Quasi-categoricity under simulation](review/v2/rigidity.md)
- [Chain ideals and the cardinal bound in Paper II](review/v2/size.md)

See [findings](FINDINGS.md) for the changes made after the reviews and [the verification inventory](INVENTORY.md) for their effect on downstream statements.

## Previous record

The following is the [public 1.4.0 record](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/WORK.md), including its earlier history. Numeric references and verdicts apply to those inputs. Links to superseded components refer to the saved sources or to the immutable earlier release.

[Part II](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/main.tex) · [Findings](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md) · [Mathematical inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Review calculations](review/WORK.md) · [Applications](research/laws/WORK.md)

These are mathematical working notes for the first release of Part II. The [antecedents](research/antecedents/README.md) and [provenance table](research/antecedents/ORIGINS.tsv) identify source versions and selected passages. No assertion is made that every intermediate text from that project survives. The arguments available here include the actual working texts, earlier manuscript versions and a separate mathematical review.

## 1. Which probability does the order determine?

The [earlier countable proof](research/antecedents/spreadability.tex) and [trichotomy manuscript](research/antecedents/comparability.tex) already contain the balanced-copy construction. The problem has two layers. A balanced copy can be put inside a variable block with enough unused positions to preserve the status of its sections. An original event occupying the whole space has no such spare positions. For example, if $N$ is trial-null, its event on row zero is null for the original preorder, but an inference back to $N$ at this stage would simply assume the null-reflection issue.

For the copied order, the most economical source of numbers is the one fixed experiment with output sequence $(\mathbf1_E(x_n))_n$. Its comparison on coded Borel sets is precisely a binary prognostic. This step does not test whether $E$ itself has a code. Paper I produces the frequency $d(E)$ before the order supplies any integration rule. For two disjoint events the three good frequency assertions have a common point, which suffices for finite additivity. Trying instead to integrate the limiting frequencies along a countable partition would use convergence for a merely finitely additive set function.

The [finite-orbit working note](history/finite-orbit-and-gap.md) gives a way around this problem. Partition a sequence by the first position and precise label outside a sufficiently large finite alphabet. The total *limiting* weight of these classes can be below one quarter even though they cover the entire frequency set. Thus two disjoint copies fit in every orbit by increasing finite allocations with strict slack. The [independent allocation](review/DIRECT-INPUTS.md) instead uses initial words of a fixed length $k$ with $2s^k<1$ for a proposed total $s<1$. Both use the countable alphabet as it stands. The first construction was used throughout the assembled drafts.

It is useful to keep apart three uniqueness statements.

* Frequencies force singularity of different board laws, so inclusion between their null ideals forces equality.
* Rational cuts by equimass partitions force uniqueness even among competing numerical representations without a section identity. One needs a probability already known to divide events. If all events have probability zero or one, there is no need to cut.
* Commutation can force equality even when the null ideals have not been compared. For fair laws the test $x+y\in A$ carries over any singularity separator. The [commutation note](review/COMMUTATION.md) also gives a simultaneous separation statement for a well-ordered family with *supplied* pairwise tests. The existence of a distinguishing test separately for each pair does not specify them simultaneously.

## 2. The finite group calculation and the matching

The [null-reflection reduction](research/antecedents/reflection.tex) and [older countable matching proof](research/antecedents/spreadability.tex) use expansion to convert equality of masses into qualitative equivalence. The obstacle is a large event space with no assumed countable generating family. The new approach works on the original space and uses a conditional mass function for the specific action. Full component probabilities are unnecessary.

The three finite groups and the choice of $h$ are given in [the working calculation](history/finite-orbit-and-gap.md) and [the separate gap proof](review/SPECTRAL-GAP.md). Looking only at pairs of groups makes all representation calculations finite dimensional. The choice of eight elements makes $2/\sqrt8<1$. With four elements the lower bound produced by this calculation would be zero, so it would give no contraction. The letter $t$ is also doing real work. For the affine action, a difference of distinct powers of $h$ has nonzero determinant in the polynomial ring. It therefore acts surjectively on bilateral sequences after applying the adjugate and solving a scalar recurrence. This property would be lost by taking a single finite matrix group in place of the polynomial one.

There are two uses for an orbit marker. A path in a bounded-length search conflicts with only finitely many other paths. Distinguishing it from them by the shortest prefix of its marker code gives a usable countable coloring. In addition one wants to divide an event inside each invariant part. The first working estimate used the correct conditional probabilities of ordinary marker cylinders in each application. The [separation argument](review/MARKERS.md) eliminates this calculation. The projection of the collision indicator bounds the conditional prefix error uniformly at that depth. Consequently any marker separating all orbit points suffices for both tasks. The *two events being compared* must still have equal projected masses. This last requirement is checked by independent rows, random affine conjugation or random permutations, respectively.

The matching itself is used through a fixed finite list of group elements after a countable construction. A countably piecewise permutation would require a different pasting axiom. In [the assembled proof](matching.tex), all eventual matched pairs use one fixed finite list, so cancellation and finite pasting suffice.

## 3. How a defect gives a whole ordered family

The [original attempt](research/antecedents/spreadability.txt), the [recorded reconstruction of review arguments](research/antecedents/reflection-reviews.md), and [the earlier incomparable-pairs argument](research/antecedents/comparability.tex) concern how trial nullity might reflect back to original nullity. The middle link is explicitly a reconstruction in the earlier collection. The present strengthening is a direct argument.

Suppose an event is trial-null but not qualitatively null. Almost every section has trial mass zero. If almost every section were dominated with positive probability by a random union of many sections, independent repeated unions would cover the domination requirement almost everywhere. Their fixed combined union would still have trial mass zero, and its balanced cylinder would contradict the defect. Taking the test against an *entire* random union is the key change from a test against one section. It gives events $H_i$ with
\[
 H_i\not\preccurlyeq \bigcup_{j\ne i} H_j.
\]
A successful coordinate must be selected on its own batch. In proving that its section is not dominated, first freeze the tested value and bound the union of all other batches. Only then substitute the random successful value. See [the first development](review/WORK.md), [the final check](review/ASSEMBLED.md) and [§4](history/preceding/reflection.tex).

A useful contrast is the [well-ordered family of total extensions](research/antecedents/spreadability.tex). The winning row can depend on the extension. Their common countable union simultaneously dominates all of them. The parameter order uses only trial-null sections and their trial-null unions. It never presumes closure of the original null ideal under arbitrary countable unions.

## 4. Transport, density and the column test

The [single-stream development](research/antecedents/spreadability.tex) and [rotation calculations](research/antecedents/rotation.tex) lead to a full-law extension operator for each specified fair law. Alternating finite prefix predictions for a Borel automorphism and its inverse make two tree changes agree except at an arbitrarily small cost. Comparing two arbitrary reports instead needs a common reversible enlargement. Interleave unused bits and condition each prefix by the successive finite output partitions. The resulting conditional prefix lengths at depth $n$ are at most $2^{-\lfloor n/2\rfloor}$, even for atomic report distributions. This is enough to get an inverse by nested interval endpoints. The [independent direct construction](review/DIRECT-INPUTS.md) records the same idea.

For variation and absolute continuity one can avoid a separate maximal coupling input. Relative to the average of two ordinary laws take the two bounded densities $a,2-a$. Retain a first sample of the average with probability $a/2$ and otherwise output an independent fresh sample of the first target. Its ordinary distribution is the first target, so the transport theorem specifies its full law too. On an arbitrary event $E$ the retained part contributes $\int_E a/2$ under the extended average and the replacement contributes one half of the extended target mass. This proves the full density identity, including its assertion about arbitrary null events. It is used at fixed ordinary inputs to the random permutation experiment.

For more than countably many columns, error $\epsilon$ at a single column is not a sufficient metric. If two one-column laws differ even on a Borel test, countably many independent copies already distinguish them with probability one by frequencies. The [multi-output coupling and mixing argument](research/antecedents/comparability.tex) is therefore retained in [§6](columns.tex), including the correction formula, the marked random involutions and the shift calculation. The revised text supplies the elementary density-limit argument, the exact fixed-input absolute continuity implication, the explicit block error schedule and the full-array transfer requirements. The [calculation record](review/COLUMNS-OBSERVATIONS.md) checks the estimates independently.

In the corrected density $w$, each repair for an incorrect marginal is supported where all discarded variables have level zero. Thus on that support the largest retained level is the largest level in the whole tuple. This makes a *relative* lower bound possible. An estimate on the absolute total correction alone would not imply positivity. When the independent outputs are lifted, every pair with the common input and the joint tuple of the outputs must be transferred exactly. These two uses of the column test are why Proposition 6.4 states that condition.

Here are two useful boundary checks.

* If a fair law passes the column test, a single fixed coded Borel null set of streams is avoided simultaneously at every prescribed column. Compare its membership indicator, encoded by a constant stream, with the constant zero experiment. This consequence alone has no family of arbitrary position-dependent reports in its statement.
* On a well-orderable set of positions a trial law satisfies the disjoint-support null-union condition automatically. Assign each nonempty event with nonempty specified support the least position of that support. These labels are distinct for disjoint supports. A null event supported on the empty set is empty. Lemma 4.1 therefore applies. In the earlier [substitution route](research/antecedents/comparability.tex) the remaining substantial input is simultaneous transport on the whole array. In the series this belongs to the separate treatment of autonomous completeness. Part II proves its criterion without invoking the later result.

## 5. Observations and applications

The [countable reports argument](research/antecedents/countable-reports.tex) is retained in [§7](observations.tex) with the explicit address alternative. The priority tables need one entry for each possible assignment of predecessor words. With finitely many predecessors per entry a countable supply suffices, whereas for an arbitrary explicitly countable predecessor set the coding here uses one address per possible real. On the other hand, only visited entries must avoid a tie. This distinction permits fixed tables without any simultaneous null-set assertion over all possible histories. The empirical argument is confined to countable-valued reports. A finite empirical measure on an atomless report space has distance one from the target, so the same proof cannot simply be used for entire rows.

The [applications working notes](research/laws/WORK.md) preserve the two-exponent calculation, the top parity correction, the argument with positive hits for unrelated probabilities, finite-pattern packing, the single-stream dichotomy, the cardinal attempt and the limitation concerning perfect sets. The earlier [noise text](research/laws/history/noise-v1.tex), [shorter application text](research/laws/history/applications-v1.tex) and [longer precursor](research/laws/history/applications-v2.tex) are actual sources. See the [earlier mathematical notes](research/antecedents/README.md) for the selected notebook sections. The [older cardinal manuscript](research/antecedents/cardinal.tex) records the earlier bounds.

One significant improvement supersedes the lifting requirement in the longer application precursor. Given an arbitrary well-ordered list of countable classes, assigning representatives simultaneously would need further justification. The [revised recursion](review/CARDINAL-ZF.md) asks only for the classes visited on a given run. The sequence of outputs of the actual array supplies their representatives, before any quotient is taken. The finite changes of those outputs enumerate each next argument from a well-ordered set. The recursion itself remembers only the saturated set, so it remains invariant under finite-column changes. This gives the stronger ZF result of Theorem 12.1.

## 6. Source sequence and remaining work

The complete standalone drafts [D0](history/D0/main.tex), [D1](history/D1/main.tex) and [D2](history/D2/main.tex) include their actual section files. The [findings ledger](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md) records revised claims and the earlier verdicts. The [review inventory](review/INVENTORY.md) gives the source bindings for the mathematical reviews and the [history](review/HISTORY.md) preserves their successive versions. The original earlier drafts are linked rather than duplicated. None of those older texts is an unverified input to a claim of this paper.

For a further attack on trichotomy, the unresolved general-board step is pinpointed in Theorem 1.5. At an endpoint one needs simultaneous agreement of all coordinates with the specified constant. At an interior bias a sufficient goal is a fair law producing the trial law and passing the column test. It would also suffice for the mixing argument to transfer the particular pair and product samplers in Proposition 6.4. A statement only about individual columns, or even about arbitrary finite lists of column laws, does not yet do this. The result on countable observations and the sharp estimate for paired tests address different restrictions on what is observed. Neither proves the required array identities.
