# Working arguments for the contrasting model

## Provenance and scope

These mathematical notes accompany [C1](history/counterexample-v1.tex) and [C2](history/counterexample-v2.tex) in Part IV. See the [application checks](INVENTORY.md) and [objections](FINDINGS.md). The earlier material is retained in this same project in the shared source inventory. Paths in this table start at the repository root. The entries are working material. Proofs used for the new claims appear in C2.

|ID|Path|SHA-256|Contribution|
|---|---|---|---|
|S|`research/orderable-images/development/colored-probe-sketch.md`|71dfc48410c4d9dc69c089cf0159945623b37d54ff1223ce31b9707e56dc95fd|Original binary sketch. A single distinguished predicate, coloring forcing, simultaneous action and recovery after conditioning.|
|D|`research/orderable-images/permutation-invariance-does-not-imply-spreadability.tex`|e604cc8c275e1b3d790295d21fcf27609bc71839b95741599485a18e26d908c2|Standalone manuscript. Board-valued colors, ordinary laws, special tests, generator tests, omission hierarchy and range of well-ordered position sets. C1 reuses the actual proofs with the changes recorded below.|
|R|`research/prognostics-review-notes.md`|1f3a27e8eb53172846fe6de1cb4fe6c4f3b5d16d8c8b0423072a0d1445de29a9|Edited reconstruction dated 29 December of checks from 28 December. Lines 52 and 89 identify the pertinent issues.|
|H|`research/prognostics-revisions/revisions.json`|0a6bf1f997a52c70f6bcb916b0f2ff5883fc6ceba7fdad949014ad5d4f20213a|Source reconstruction ledger. The companion files in its directory are indicated below.|

The folder of H contains `tex-edits.json` (SHA-256 `b0fb1271d3eba73a24f65811f8f7ed5cae3f235aff32d89f40b758212c611e07`) and `recover.py` (`8694c091ec1d945416bc1593e0162606971c0994e4df4f4393fd492010da9ca3`). The saved checker, run in memory by calling its check function with Python 3.14.7, verified the 57 reconstructed states and rejected its altered-context sample. The equivalent no-output-directory command from the pinned root is `python -B research/prognostics-revisions/recover.py`. This is an archival check. It supplies no premise for the mathematical argument.

The three relevant reversible sources under the stem of D are, in chronological order,

* `back-03.tex`, 53,027 bytes, SHA-256 `ace16f445730291f86f070b93b6095ae7bd7c07b8090f50e9c628d18057b237c`, before the one-bit example and the simultaneous cardinal result.
* `back-02.tex`, 65,012 bytes, SHA-256 `a77476ec396cbd58a9abed1e0f5725f6a1d28c4ed0abbdaa03a2145078988d34`, with the generator argument and simultaneous construction.
* `back-01.tex`, 68,681 bytes, SHA-256 `2432497be2dd182301da04044c9e8467d40a68ab1293a58a5e19f842556b855e`, with the two fixed-bit sections and finite hierarchy. D then adds the inclusion order at each finite level.

These are reconstructions from source changes, with digests assigned during recovery. They do not establish a complete earlier history. S, D and the substantive manuscript states above remain available in the project. Nothing in this handoff requires missing intermediate drafts. The new arguments below are working notes for the current appendix.

## Why the two color rules separate

Let the bit of a fresh sample that was discarded be $d$. A rule allowing recovery by arbitrary partial agreement cannot detect its loss. For any witness identifying the retained sample and the old memory, append $0$ and $1$ at that coordinate in turn. The two Boolean agreement parts together recover the original witness. This proves the finite-guess obstruction for every finite set of omitted coordinates. An independent countable stream behaves differently, since the agreement of any fixed prediction with the stream has mass bounded by $2^{-n}$ at every finite depth.

For one bit ask for a generator $v$ of the entire algebra over the old background, with the same fair product law as the retained board $z$. Allowing a separate independent bank in the background is useful for stability. The substitution $v\mapsto z$ fixes that background and sends the full algebra isomorphically into the retained algebra. Write $e$ for the agreement part of $v,z$. Every Boolean $a$ satisfies $e\wedge h(a)=e\wedge a$ because a countable expression for $a$ permits substitution one step at a time. Taking $a=e$ gives inclusion, and preservation of mass gives $h(e)=e$. Without that equality it would be illegitimate to invoke independence of the missing bit after restriction to $e$. Now $e$ and $h(d)$ are in the retained algebra, so the inconsistent part has mass $m(e)/2$, forcing $e=0$.

A fixed section has a complementary behavior. Put a fresh single bit in the remembered information over the original frame. Both inserting that bit and inserting its complement give honest generators. The fixed inserted value agrees with one of these two boards everywhere. This is a finite cover by generator agreements, and gives a positive test in the exact forcing criterion. It explains how both fixed sections survive although the lift of the same event is null.

## Avoiding conditional kernels

For the independent-algebra gluing step, the relevant diagonal agreement is already witnessed by countably many bits. Write $p_s$ for the base conditional probability of the first word $s$, using the bit list padded if finite, and $q_s$ for the other list. Conditional independence gives the product $p_s q_s$. Put the $p_s$ intervals in lexicographic order, refining the parents. A deterministic grid of $N$ points chooses $N$ coherent names over the base without a selection theorem. The prefixes missed by the grid satisfy $p_s\le 1/N$, hence contribute at most $1/N$ in total. Prefix disagreement with all $N$ branches increases to disagreement with them on the entire list. Taking every $N$ produces the desired countable list of common names on the selected coordinates.

The extension from a countable list to all coordinates must be on the same agreement piece. If $U_i$ are the two agreements with a chosen branch, take as the $s$-th bit the positivity part of the conditional mass of $U_1$ with the first $s$-th bit equal to one. On its complement that first bit vanishes on $U_1$. On it the other bit cannot vanish on $U_2$, by conditional independence and absence of disagreements inside $U_1\wedge U_2$. The resulting name works on that entire meet for every coordinate at once. This deals with uncountable boards and with nonseparable base algebras.

## What local names give beyond the old subsequence argument

The ordinary $b$-probe has a decisive extra property. The membership of the fresh board in any supported event has a single Boolean reading in the algebra generated by the base $D$ and the fresh bits. Approximate this reading by finitely many bits and finitely many base parameters. On each cell of the base partition it is just a finite-coordinate description. A claimed uniform lower bound $\varepsilon$ for the distance to every such description on some forced part $a$ implies, summing over the cells, an error at least $\varepsilon m(a)$ in the underlying algebra. The approximation can be made strictly better than this. Thus the finite-coordinate algebra is dense in the probability metric of each ordinary law, including on arbitrary events.

This does not imply equality of all the ordinary laws. The approximants can depend on $b$ and the event. For $\chi^{-1}(\{b\})$ the full and empty events already give two different choices for its own law and another color's law. The measures are mutually singular while agreeing on every finite-coordinate event.

For a marginal on $J$, approximate a pullback event. Average the approximant's errors over fixing all assignments on its finite outside support $H$. At a given board these are precisely the errors obtained by flipping all subsets of $H$. Translation invariance makes the integrated mean equal to the original error. One assignment is therefore sufficient, even when $J$ is not from the ground. This is the refinement added in C2.

Now fix the marginal $\nu$ on one countable stream. Any proposed translation-invariant probability on every subset of the real-indexed cube measures the signed integral $X_U(g)$ on every clopen $U$. The disjoint pieces at level $n$ have pairwise zero mixed moments since one can flip all the signs on just one cylinder. Their sum has second moment at most $2^{-n}$. Thus a single $g$ has zero integral on every clopen. Its set of ones has distance $1/2$ from every clopen. This contradicts density for $\nu$ without ever reversing the integrations. In fact the same proof rules out invariance just under translations by the indicators of cylinders. This extra observation requires all the levels of the binary tree but only countably many translations.

## Ordinal lengths of dependent choice

The proof of ce:lem:raw gives a useful refinement. For each ordinal $\eta<\kappa^+$ choose a ground bijection between $\eta$ and an ordinal at most $\kappa$. Reindex any full-extension $\eta$-sequence from a fixed internal set by this ground bijection. The ordinary closure and antichain argument places that sequence in the model, and the inverse reindexing belongs to the model as well. Recursion in the full extension along an internal serial rule of length $\eta$ is therefore legitimate at every initial segment. The resulting branch is internal by the same reindexing. This proves $\mathsf{DC}_\eta$ for each such ordinal. In the simultaneous model $\mathsf{DC}_{\kappa^+}$ fails by the nonempty fibers of the surjection in ce:thm:simultaneous. Thus this extension argument reaches the entire half-open interval of ordinal lengths below $\kappa^+$.

A remaining direction is to determine which weaker hypotheses on an unrelated real-indexed law yield the uniqueness result of Part IV. These examples cannot decide that question because even an invariant law under the countable cylinder-translation group is absent.
