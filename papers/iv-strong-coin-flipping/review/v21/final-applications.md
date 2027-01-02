# Paper IV. Application preflight for Zermelo grounds

2 January 2027. This review covers the revised bounded interpretation, the ground-law results, and the uses of the new transfer theorem from §§14–27 through the obstructions in the later models. I compared the changed passages of the inspection, ideal, calibration and coset arguments with the preceding edition. I checked the interfaces to the earlier classifier, the prescription and the indicated results in Papers II and III. I take the substantive earlier algebra and pure-formula lemmas as inputs. This is a mathematical source review, with no build or formal verification claim.

**Disposition.** I found no missing implication requiring a new hypothesis. The finite local calculation suffices for the listed applications conditional on the inputs above. The results about arbitrary ranks and full transitive grounds have separate hypotheses. I have no outstanding patch request on the source states listed below.

## Three points rechecked after revision

The initial version of bounded.tex in this review had SHA-256 `0c3e67c58fbdcd22853ab68fb6a7f9603d751ca81868a4b087225396fd23cd3a`. I checked the following clarifications in the new version.

* Lines 700–711 now take the coordinate tables of the one supported enumeration. This matters because arbitrarily chosen names for positions of a long well-order could have too large a union of supports. Below the deciding condition use coefficients given by membership in the unique board at position $\xi$. Intersect each coefficient with the condition to default to the empty board. All tables have the same support by equivariance, since the position is a check name.
* Lines 725–745 now describe the quotient coding after appending the mask coordinates. The verification is given below.
* Lines 747–759 now distinguish the list of at most $\kappa$ decision tables from the possibly $\lambda$ real-name arguments of a single table. The argument at a given batch is the single real name for a site. The earlier fields are parameters for its table.

## Local calculations

**Interpretation.** In zc:hull, the graph comparison takes values in two elements. The recursion and choice of representatives are on fixed sets in the presenting ground. Putting copies of at most $D$ such graphs below a fresh root gives all subsets of $U$ of that size. Relativized Separation and a well-order of $U$ therefore give the instances of Collection. The comparison with actual objects is needed on the supplied ordinals and the typed data, including identification of a table when it is later used as an argument. Bare Boolean labels have no additional set membership tests. The argument only reads the four domains and their atomic Boolean recursions externally. No inference from the internal well-foundedness of an arbitrary diagram to its external well-foundedness is used.

**Boolean interpretation.** For each fixed formula, one may form the set of attained Boolean values by Separation and collect witnesses. The existence of names for arbitrary witnesses needs no power set over their ranks. The least-rank argument for Foundation at lines 239–245 uses subnames at every positive finite depth, as required. For the local power set argument, below a condition forcing a full enumeration, the choices in lines 283–289 are dense for each entry. Closing under the stabilizer of the original name adds at most $\mu$ entries and preserves the inclusion. Membership tables on the restricted domain therefore exhaust the subsets on the condition. The orbit may move that condition. Every extra entry remains an entry of the original name. Sequence closure instead uses countable antichains at each of at most $\kappa$ coordinates and the stated completeness of the filter.

**Size estimates.** In the choice calculation the term and real-name bounds follow from $\lambda^\omega=\lambda$. The four domains thus have bounds $b_0,b_0,b_1,b_2$ in order. The corresponding bounds on interpreted sorts are in the full extension. They supply no well-order of the boards in the symmetric model. Graphs and families over these sorts, the frequency law, sets of possible reports, the relation coding a prewellorder, and the tables of the ideal tests each cost a fixed finite number of further powers. The order type of a well-order of a subset of the boards is less than the ground successor of $|N_2|$ by evaluation and ccc. Its existence in the symmetric calculation follows by set recursion. In the lower test for a well-order on a subset of the boards, ruling out descending sequences suffices by the supplied dependent choice.

The fixed local theory uses separate powers of $S$. Any given proof uses a finite list. The renaming into the graph model needs a further finite list for the construction checks. The orders of cuts, insertions, continuations and reindexings can be coded by relations on the fixed carriers. In particular, in the insertion argument each auxiliary descendant has strictly lower rank than its parent. With the original schedules of size at most $\lambda$, indexing descendants by finite paths still costs at most $\lambda$ indices. No powers are taken successively along this order. The same fixed-sort calculation applies when the reference classifier is built in a small intermediate ground. Its group may be taken within the power set of a square of its Boolean carrier and the filter within two more powers.

## Applications checked

1. **Sampling and the point-null obstruction.** The array, centrality, uniqueness and the implication from closure under unions of length $\kappa$ to sampling use short lists in the classifier. The maximizers for absolute continuity are subsets of the stream space, so their simultaneous selection uses board choice. The density calculation and acceptance procedure require countable choices on this same scale. The other implications hold in ambient ZF by composing the sampler and by comparing first witnessing indices in a positive union of null events. An injection of a given ordinal below $\Theta$ into $T$ suffices in c:weak. The argument does not choose all such injections at once.

   In ground.tex the descent averages the readings on the positive condition, and the lift uses the conditional densities of the membership tuples. A support of the sequence name fixes all digitwise tables for a disjoint sequence of subsets of a ground set. Testing on every subcondition where disjointness holds gives countable additivity for new sequences too. The lifting argument takes place in a full choice ground. Paper III, Theorem 22.3(2), applies to $T$ covered by its singleton sets with the commutation supplied by c:lem:central. It is compatible with failure of self-commutation of a second probability.

   At lines 178–197 the class of hereditarily definable sets uses exactly $q,r,i$ and ordinals as parameters. It contains $i$ because $i(\xi)$ is a stream definable from $i,\xi$. The law $q$ need not be a member. The restriction to the class is a member because each mass has a definable rational cut and the restricted graph is definable with hereditary entries. Its pushforward along $i$ is point-null on the class's reals. Reflect the fixed finite list and assertion about this law to a sufficiently high limit level in the class. That level has all its internal subsets of each member and room for the hierarchy through each earlier rank. Its countable elementary collapse fixes $r$. The result is for each externally fixed finite list. The argument at lines 199–213 for full ZFC correctly requires the stronger presentation.

2. **Resampling, (J) and quotients.** In bounded.tex 725–745 the added list space $S'=\{\varnothing\}\cup T^\kappa$ has a first-difference order with a separate blank. The ranges exhaust all well-orderable masks. One injection of $\kappa$ into $T$ embeds $S'$ into $K$ by address coding. Thus $L\times S'$ embeds in $K$ for $L\subseteq K$. For the quotient case, map a board onto $S'$ by decoding with blank default. Split one board into two and apply the given projection and this decoding on the two halves. Consequently $(K/D)\times S'$ is again a quotient of $K$, oriented by the first unequal coordinate. This justifies the binary-target test with the enlarged indices without choosing representatives.

   In ideals.tex 179–301 an individual report is an $\eta$-list of streams. A maximal antichain of witness pieces and mixing on digits take place in the choice ground. After forgetting to the support and one fresh sample, move the extra raw positions into the original array. This keeps the remaining parameters independent of the choice of sample in the precise sense of support. The $\eta$ countable term trees need at most $\eta$ sites even for singular $\eta$. The report survives refilling the unopened bits. Joining its prescription to the queried bits outside the prescription leaves an allowed overwrite. Thus (J) requires only the universal implication, with the inspection used internally. The subsequent maximality and well-ordered-union deductions take place in ambient ZF.

3. **Adaptive tests.** The prewellorder and its initial-segment agreement condition in adaptive.tex 489–517 determine all nonempty batches on the zero completion, including at limits. The order of nonempty batches is below $\delta$ on each board by the absence of a surjection from $T$ onto $\delta$. The stopping events form a $\delta$-list obtained by Replacement. Lemma m:ord reduces their union modulo null sets to countably many terms. The full extension preserves regularity of $\delta$, so one bound below it suffices. The pointwise agreement of the truncated replacement for every second board on the conull first-coordinate set justifies the doubled-law equation. The arbitrary-strategy and many-error conclusions then follow in ambient ZF by replay and the product coding in item 2.

4. **Calibration and later models.** The stationary argument applies the finite-answer substitution theorem of Paper III to the fixed disjoint blocks, followed by the stationary splitting theorem of Paper II at regular uncountable $\rho$. For a fixed short overwrite, read its domain first and simulate the old play on the prescribed board. Discarding the blocks meeting the overwrite preserves stationarity in the regular case and the size conclusion even at singular cardinals. The marginal uniqueness proof needs precisely the simultaneous average theorem for the oriented set $2^S$ embedded in $K$. The equality $\mathcal I_{\omega_2}=\mathcal I_{\mathbb R}$ is equivalent to $\Theta=\omega_2$. Both ground CH and its failure are allowed because the forward presentation works in either classifier.

   For co:short the $\delta$ representatives are selected in the choice ground by countable mixtures. Their supports leave a fresh stream since $\delta\cdot\kappa<\lambda$. The comparison is between two small diagrams at a time. The common history handles shared requests using the original memory parameters and spares. The intersection and scalar restriction put each membership Boolean at that stream in one algebra of size at most $\kappa$. Two coincide, and permutations and fresh-row frequency contradict distinct classes. In co:syntax the prewellorder comparison is a relation total on both domains. No simultaneous assignment of codes for ordinal lengths or representatives of output classes is needed. This is a fixed universal event sentence, so it transfers independently of the inner-measure obstruction.

   The old-list extension argument in stability.tex applies the forward presentation theorem in a choice reference classifier. The rank preservation and unrestricted surjective covering in labels.tex and consequences.tex use full choice grounds. The separate large-cardinal constructions continue to specify full ZFC presentations. The marked-model obstruction uses only failure of the prescription. None of these applications extends zc:transfer to arbitrary theorems provable over ZFC.

## Checked source states

SHA-256 values below identify the mathematical inputs, including sections consulted only for the stated interfaces. Paths are relative to the paper directories.

| File | SHA-256 |
| --- | --- |
| `IV/adaptive.tex` | `5423ad6e9ef2b471ab46e5adbf7e737676ea42ddee2c276a564ed05c498a073f` |
| `IV/bounded.tex` | `096a5f6263f835c7828bce013fe7f8733b4e7d5a5131bf1e6a0d51a0c158fc5d` |
| `IV/calibration.tex` | `272815b7b80432f8f80b6c695477ff8240f03a3b4ed50304ab0bb72a7109e98a` |
| `IV/consequences.tex` | `e488501b81db97c146c0150a52e965e7f8578257d251e8200f00277d6fff503c` |
| `IV/coset-obstruction.tex` | `a9461b1f7c4f028cd34aefec6126adc77116f8fe4a219d2b328d94b8fa475ab4` |
| `IV/coset.tex` | `91456a9ce639bf30291eeb90caff793b487c1c5ecd19b0889dc5a418900c9d34` |
| `IV/ground.tex` | `303f0f427e50aa4ed16df8c649c29172b8822fa56d6dcf3fdb3faa183f148c50` |
| `IV/ideals.tex` | `6a22ce04e52a9290a9a434b02590446002ec22837a60c9968ac60883f4aded58` |
| `IV/intro.tex` | `32f063a116598ef294da8c9cdeabb431606dc786c600e666c02b8b15148ba527` |
| `IV/labels.tex` | `256aa13013b605e2630e827de367c7192e9d408d426dc2c04efdfce7b8ab3482` |
| `IV/main.tex` | `deab2d64ae4137ba873b3219e0655e7ee4c23dfa105bfceaf1f011a8dd190089` |
| `IV/marginals.tex` | `be76f8c3a3da6bb52d965d75685399bf80b193c2061021aeb446ffe81df18f5b` |
| `IV/marked.tex` | `0e7275b4cb7c2021e7cc8242aa7285036843836dec1981841c55c32285cdca7a` |
| `IV/model.tex` | `af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a` |
| `IV/prescription.tex` | `cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8` |
| `IV/presentations.tex` | `a9b8504a1dc1f5afc4509f45d7dc4f0969668801f0dda43d205e350757665be8` |
| `IV/pure.tex` | `61cb2785950e748f072bd31756efa561ed1fa5f417d4a9a0b02157c64a49fd28` |
| `IV/stability.tex` | `77b8fe1b35c6e589190c8079116ec23ab2bd8fdcc8253223208030795e849737` |
| `IV/testing.tex` | `d132d825b445bbe728f509e147b7d3941eae9a578e594afabb10cd642ad7b813` |
| `III/main.tex` | `2edeb715b8c4140645af0ee5033459c81880a8ff107476b1fdd7eda15fc8ad99` |
| `III/applications.tex` | `ecfc60d0d37d7bd51e10a20b18c38ef7921ca75c673b962d62ee57d7428bd5a4` |
| `III/internal.tex` | `2b804610bbb77f9b8a3f978c1dd3f794220bc35d8a9da3cdae6c74874d09f447` |
| `II/subsets.tex` | `eac1c7d9b2815a50f4df8b17569ca690a8a062a9458baa49acb250585f983424` |
| `II/statements.tex` | `1b226b57afe37b2547d47c1975c5628a29a36a5ce7ef493c07b54adcb7e67f36` |
