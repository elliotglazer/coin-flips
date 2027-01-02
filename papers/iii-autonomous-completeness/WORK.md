# Source history for Part III

Part III · 2 January 2027 · 69 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Public edition

For provenance and any link edits see the [shared inventory](../../research/series/ORIGINS.tsv). Earlier papers, sections and working names are identified as at the time of review. Where a source has since changed, use the recorded source map rather than its current basename.

### Version 2.1 working records

[Inputs and intervening revisions](history/V21-SOURCES.tsv) · [Candidate components](history/v21/working/) · [Review inputs](review/INPUTS.tsv)

- [CFA and finite types](review/v21/cfa-types.md)
- [Paper III. The coin-flipping axiom](review/v21/cfa.md)
- [Referee check of the coin-flipping axiom](review/v21/final-cfa.md)

The reviews cover the inputs identified in each file. Their names describe separate mathematical checks by agents. The [findings](FINDINGS.md) explain how they affected the final manuscript.

The new axiom comparison precedes substitution. The final chapters now compare unequal laws and prove internal results about sets of streams.

## Source sets

- [Earlier editions](history/V1-SOURCES.tsv) lists the filenames, locations and hashes needed to recover the preceding manuscripts. The enlarged comparison section treats general finite answers. Compare especially the proofs of 25.3 and 26.4 with the historical inputs.
- [Working assemblies](history/V2-SOURCES.tsv) records each file in five snapshots. A gives the first collection of the new sections. B and C retain later integration work. D incorporates the last mathematical changes of the 2.0 series. E is the last 2.0 assembly. [Assemblies F–I](history/V21-SOURCES.tsv) follow the revision through the present text. Read the last assembly I to obtain the files of this release. For any snapshot place the bytes at the indicated path under the name in the file column in an empty directory.
- [Earlier fragments](history/v2/earlier/) predate or supplement these snapshots. The drafts are not necessarily standalone TeX documents.
- [Review inputs](review/INPUTS.tsv) records the 35 pairs of a review and a cited 64-digit source digest. The last field is relative to the repository root at the release tag. [The checker](history/revisions.py) verifies the bytes, accounts for the cited digests, follows the TeX inputs, and compares the final sources with the release. The individual reviews retain their original numbering and file labels.
- [Earlier development](WORK.md#previous-record) is reproduced in the historical section below. Earlier verdicts cover their inputs only.

## Additional mathematical readings

- [Paper III. Robustness, pasting and mass transport](review/v2/axioms.md)
- [Paper III. Comparison of full laws and internal coin flipping](review/v2/iii-comparison-check.md)
- [Paper III. Strong axioms for coin flipping](review/v2/iii.md)

See [findings](FINDINGS.md) for the changes made after the reviews and [the verification inventory](INVENTORY.md) for their effect on downstream statements.


## Previous record

The text below records v1.1.0 and its predecessors. Its numbering, notation, scope, file references and verdicts are historical. See [the predecessor source map](history/V1-SOURCES.tsv). Current claims and corrections appear above. Earlier identifiers retain their original meanings.

<details><summary>Earlier ledger</summary>

# Autonomous completeness and substitution

## Scope and records

This is the mathematical development record for Paper III. Original manuscript and proof sources live in the same project. The base for all historical paths below is the shared source inventory of earlier working material. Unless explicitly indicated, this document is new mathematical work on the proofs, and the paper adapts the historical TeX. The primary source is research/orderable-images/generalized-autonomous-substitution.tex, SHA-256 70cfafa5ef25739be9d632964c25852c0564ddb85bf67e68ee425eb1dfcdceb7. Earlier approaches are preserved at research/orderable-images/development/gas-notes-1.md and gas-notes-2.md, and in research/prognostics-revisions/substitution-16pp.tex. Their status and theorem numbers are historical.

### New argument on the distinction between labels and supports

A disjoint family (B_j) supplied as subsets of T does not come with points b_j in B_j. The map (j,t) ↦ t on the disjoint union exists nevertheless. For A_j of interior probability use countably many trials on copies of B_j, indexed independently of j. Extract the first bit of the first unequal pair in a sequence of fresh pairs. Failure has probability 0 because for a given p in (0,1) the failure probability after n pairs is (p²+(1−p)²)^n. All the streams can be extracted at once, and for any fixed j their entire law is identified by adding an independent raw stream. The preceding statement is stronger than their cylinder probabilities being fair. The latter do not suffice for the random-cut proof of injectivity.

Let C be a fixed cut of the interior indices. By autonomous completeness, for each fixed t, no stream on C equals t, almost surely. The set of values in C is thus null for the stream law for almost every realization on C, by Fubini. Conditional on those coordinates, autonomy on the other side gives no cross-collision. Using the first-bit cut of a fresh copy of the array excludes all collisions, since a colliding pair is separated with probability one half. The array witnessing no collisions gives the embedding into T. This avoids the unlicensed selection of a point per block and also makes clear why null or deterministic reports are treated separately.

On a general coordinate set S with S×ω equipotent to S the same argument of extraction works even without an embedding of all real priorities into S. All new fair digits of the basic substitution proof have countable addresses per index, including the priority tables over words of finite length. An independently extracted fair array for each of two rival experiments can be added, comparing the laws at once. This shows why a common set of coordinates representing J itself is unnecessary in that part of the result. A different issue arises for real-addressed adaptive tables. We keep those on T, and handle the stream theorem on S by a finite triangular coding of the rare flags.

### Scope of a stopped-reversal equivalence

Fix the rows before any sampling. Assume the stopping time depends on finite-alphabet packet reports and is invariant under the stopped reversal. Rows with an almost surely constant report have a prescribed finite stopping time on that constant report sequence. The discrepancies from those sequences form a null union by AuC. Thus on these rows the map is a fixed permutation, modulo a simultaneous exception. The other rows admit the embedding above. For the converse, stop at the first return of the difference between an indicator of a null event and the zero indicator. Each row stops after one packet almost surely. If the null event occurs at the first trial, that row never stops. Requiring all rows to stop almost surely gives AuC directly. Even a conull-set intersection criterion suffices by running countably many copies. The separate axiom allowing an earlier arbitrary inspection to determine the packets also entails unrestricted replacement, already by reversing two packets. This distinction rules out importing that earlier axiom as a conclusion.

### A failed shortcut for countable reports

The two finite group averages use a positive lower bound for the post-coupling conditional probabilities of every answer in a row. An unrestricted countable distribution need not have one. A relative bound c p_i ≤ v_i ≤ C p_i would suffice for the pairwise part alone, since one can divide its two capacities by p_i p_k before applying the mixing inequality. But with only a finite list of representatives at a given realization some labels of positive mass must be missing. Nor does taking a larger truncation per row settle the problem when the labels range over a continuum. Arbitrarily small positive errors in individual rows need not have a null union. We use exact reconstruction for countable observations under specified hypotheses and claim no general truncation argument.

## From a finite transition to a varying finite support

Suppose \(j\) has a well-founded, explicitly enumerated countable past and can consult all its earlier raw inputs. A single identity of transition probabilities outside one exceptional set suffices for the whole construction. With only individual identities take a constant answer in a first row containing a stream \(x\). At each later real \(t\) answer \(1_{\{x=t\}}\). Each proposed transition is the constant zero almost everywhere separately. The event that no later row answers one distinguishes the full laws. Thus the word “simultaneously” in (6) is required even for finite answers.

Once the finite reconstruction on fresh input is available, the obstacle is that its distribution depends on the **whole** earlier input, whereas only the address made from earlier answers is public. First keep earlier raw coordinates fixed and compare the answers on the whole table of fresh inputs, one cell for each possible public history. At invalid cells insert the sampler with the stipulated distribution. At valid cells map the answer to its consecutive index in the specified finite support. Any raw answer outside that support gets the first index as its default. Every such change is on a null cell event at fixed earlier parameters. For all cells at the same rank these changes concern disjoint packets. Find one exceptional set by autonomous completeness, integrate in the lower inputs, and unite the exceptional ranks by well-ordered completeness. Transition failures on the actual path are a separate simultaneous exception from (6). Giving every cell its own alphabet size before the substitution is important. A single row need not have a bound on these sizes as its history varies.

### Censor first, then compare the probabilities of overflow

There are two arrays, the raw reports \(Y\) and the recursion \(Z\) on public histories and fresh streams. For a deterministic rule giving a finite cutoff \(b_j(s)\) at every uncensored history, put a terminal symbol after the retained integers. A previous terminal symbol forces that symbol on every successor. The first terminal value at a minimal overflowing index is exactly the original tail there. This is also true in the public recursion using its original streams, because the tail occupies the last interval. A predecessor set is downward closed. Thus before a first overflow all relevant earlier history is unchanged. An induction on rank does not require any first **global** choice of an overflowing index.

The censored systems have the same law by finite branching. Their common probability \(r\) of containing a terminal symbol is the overflow probability of either original system. The two probabilities assigned to any test on \(\omega^J\) off overflow are identical. The parts on overflow lie in \([0,r]\). Their difference in absolute value is at most \(r\), without a factor of two. This is why no coupling of the *uncensored* systems is needed.

For a conditional support which is infinite, let its assigned number \(m\) depend on its own history, and choose a cutoff with tail at most \(\epsilon 2^{-m-1}\). Take the maximum of a finite support at the other cells. Assume that in one of the systems the assigned numbers among the actually infinite supports are distinct almost surely. For fixed \(m\) and rank \(\rho\), the event of no earlier active occurrence of \(m\) and precisely one at \(\rho\) depends on strictly lower inputs. The uniquely determined index at \(\rho\) can therefore be used at fixed lower inputs without testing whether a successor will use \(m\). Integrating over the current rank bounds its joint chance of overflow by \(\epsilon 2^{-m-1}\) times the event probability. These events are disjoint over the ranks. There are only countably many positive terms, since at each positive threshold there are finitely many ranks, in their ordinal order. The union of the other terms is null by well-ordered completeness. The stipulated almost sure uniqueness covers any remaining collisions. Sum over \(m\) and use the equality of overflow probabilities to finish the argument in *both* systems.

### Why the cutoff criterion can give the trivial bound

Take one independent stream for every \(t\in T\) and count the initial zeros before its first one. Use a default on all zeros. Every row has an unbounded geometric law. A deterministic cutoff function \(b:T\to\omega\) must have an infinite fiber. Otherwise each finite fiber has its lexicographic order and its rank map, yielding an injection of \(T\) into \(\omega^2\). For a fiber at \(k\), take any \(n\) distinct points from it. The chance of no overflow is bounded above by \((1-2^{-k-1})^n\) for every \(n\), hence is zero. No simultaneous selection of countably many points from the fiber is needed. In this example the bound is useless although the individual integers are finitely decided almost surely and the later resampling theorem works. A failure of the method is not a counterexample to integer substitution.

## Checking the passage to general boards

Only the general column test, not the adaptive address lemma, is needed for Paper II. Fair streams obtained by comparing disjoint streams of a biased board admit all fixed masks by swapping the pairs, outside the single exceptional union of ties. For a measurable output with the supplied sequence of separating tests, membership in the tests gives an injection into countably many bits. There is no need to select representatives for an image or to prove an inverse map measurable in order to test all sets of arrays. The countable streams already consist of finite fair reports, so the first stage of conditional resampling that uses a full table of real histories can be omitted on this input. Marking rare errors by triangular permutations of finite words uses only countably many positions per row.

One small ZF issue is that a proof for a *given code* should not require assembling witnesses for countably many different Borel sets. For ordinary approximation of one set of bits, the finite prefix tables have a fixed enumeration. Use the least table within each error tolerance. To compare measures of Boolean combinations in the coded test of Paper II, order the finite multiset of syntax ranks decreasingly and use the ordinal sum of the corresponding powers of \(\omega\). Replacing an occurrence of rank \(\alpha\) by finitely many of smaller rank decreases the coefficient at \(\alpha\), even when \(\alpha\) is a limit. Increasing finite unions followed by continuity from below handle a countable union. The binary expansion convention at the single all-ones stream differs between some versions. The union of these exceptions over the separate columns is autonomous for the fair law. The resulting threshold arrays agree almost surely on all columns.

## Earlier mathematical sources

These are historical sources for the specific arguments, kept in the same repository. The hashes identify the material consulted, independently of changes to the surrounding directories. The [applications notes](applications/WORK.md) and [review notes](review/WORK.md) contain further developments. Manuscript predecessors in [history](history/) and [applications/history](applications/history/) are actual source states, including superseded claims. There is no reconstruction of a missing proof in this file.

| Source and role | SHA-256 |
|---|---|
| [First short substitution manuscript](../../research/prognostics-revisions/substitution-16pp.tex), recovered predecessor of the finite argument | 4d7f0a987952591fd80d85e642dc69c988e4eb3dcd18ad40606b6dbdbc2bae6e |
| [Finite observations](../../research/orderable-images/substitution-and-finite-observations.tex), earlier finite formulation | dc982523bb6222b9523e50fb31728b2650454488f172a6d72ddd77acdb58d120 |
| [Development I](../../research/orderable-images/development/gas-notes-1.md), working comparisons | 3607c1ed0704ef7b5799cf3b8a21ff195a4c85e91ea15697192c32f58a89f7ac |
| [Development II](../../research/orderable-images/development/gas-notes-2.md), extensions and limitations | 51ec3dd22900d169ce04f02d7b94bddf9a0f670eaf159135183d22f98079aeb1 |
| [Generalized substitution](../../research/orderable-images/generalized-autonomous-substitution.tex), lines 62–888 on the finite theorem, 889–1227 on reconstruction and adaptation, 1228–1479 on dates and reversal, 1481–1926 on integer observations, 1927–2258 on streams | 70cfafa5ef25739be9d632964c25852c0564ddb85bf67e68ee425eb1dfcdceb7 |
| [Reversing stopped experiments](../../research/orderable-images/reversing-stopped-experiments.tex), lines 75–305 on inspection-dependent rules and hidden bits | 21034aee4775a81a5b1be3b2cf7dff7c445426ae434a9043c3cd3beb6cea6e2a |
| [Adaptive block predictions](../../research/orderable-images/adaptive-block-predictions.tex), lines 1154–1404 on dates and control bits | a121e24129279be53663a49c958db7e2df0865dfca2b8bdd1e9dc6e40f201f3e |
| [Replacement and hidden branches](../../research/orderable-images/replacement-and-hidden-branches.tex), lines 155–289 on the thin continuation criterion | 2fc008cb03760df771a9773edc635306f474cbe3ffbee1bc8a3a3b104de0fd9f |
| [Trichotomy and spreadability](../../research/orderable-images/trichotomy-and-spreadability.tex), lines 306–455 on the transfer to an arbitrary board | 74eb26968f2043b8b56214a2fd6d1ef9895c7f84a4f6f9db008a7b5e1fc2bc1c |

</details>
