# What the Lean project proves

[Original ZIP](../../BorelPrognostics.zip) · [Source](../../BorelPrognostics/Prognostics/Borel/Characterization.lean) · [Statement anchors](anchors.json) · [Expanded binder table](binders.tsv) · [Reproduction program](reproduce.py) · [Recorded results](checks.txt) · [Main proof ledger](../ARGUMENT.md)

**Coverage.** The two characterization theorems for ordinary Borel events on the countable binary cube are the subject of this audit. The released project is written in Lean 4.30.0 with Mathlib. It uses classical choice. It does not formalize the metatheoretic assertion that the argument works in ZF for codable Borel events, every subsidiary assertion in the new paper, the historical commentary, or an order on all subsets. The choice-free part is addressed by the mathematical proof and the checks in C1–R6.

## Fixed inputs

The import commit [dec6eab](https://github.com/elliotglazer/coin-flips/commit/dec6eabc6c0957007829085147e3ecc49484bb9e) contains the unmodified [project](../../BorelPrognostics/README.md), its [102 original interior hashes](../../BorelPrognostics/SHA256SUMS) and the original ZIP. The ZIP binds the remaining file, the interior manifest itself. Each of the 97 Lean files has exactly one entry in that manifest. All are identical to their counterparts in the [earlier build snapshot](../../research/lean/README.md). The root [release manifest](../../SHA256SUMS) also binds the proof development outside the original project. Only the 95 modules reachable from [Prognostics.lean](../../BorelPrognostics/Prognostics.lean) are part of the library. The other two Lean files in the original distribution are the [example](../../BorelPrognostics/Example.lean) and [audit](../../BorelPrognostics/AuditBorel.lean).

[anchors.json](anchors.json) identifies the two theorem surfaces, maps and linked characterizations by file, fully qualified name, declaration kind and exact byte digest of the indicated lines, including their line endings. It also gives the corresponding ranges in the [TeX file](../../borel-prognostics.tex) and both input digests. These are local review identifiers for the existing declarations. No proof or type in the ZIP was replaced to make a check pass.

## Binders and carriers

The [machine-readable table](binders.tsv) records one row per expanded binder or condition. Reused structures are expanded once and referenced by their IDs. Arrow hypotheses have descriptive names where Lean has no explicit identifier. The four main exports have just one outer ranking binder each. The property to its left is one side of a biconditional, not an additional assumption of the entire biconditional. The internal universals on event comparisons appear **inside** the unique existential.

| Reference | Statement or expansion | Article |
|---|---|---|
| L40 and L53 | Explicit ranking in the first route, implicit ranking in the second. SectionOrder expands to L17. There is exactly one set of biases with the L22 representation. | Theorem 1.3 |
| L41 and L54 | Same ranking conventions. Prognostic expands to L19, L17 and L18. The unique real bias is chosen before both events and their measurability proofs. | Theorem 1.2 |
| L38 and L31 | Product measurable space agrees with the Borel space. The pullback test is equivalent to the support formulation for measurable events. | Definition 1.1 |
| L35–L36 and L44 | The actual inverse uses comparisons to the empty event. Inclusion of bias sets reverses inclusion of comparisons. | Theorem 1.3, Corollary 8.4 |
| L47–L50 | Bijectivity and both evaluation formulas on literal relations restricted to Borel events. | Theorem 1.2 |
| L42–L43 | Indiscriminate extra order, the nonnull singleton test, conullity, and the zero-mass equivalence. | Proposition 8.6, Corollary 8.7 |

Table totals are 89 SOURCE, 76 TYPING, 0 STANDING, 0 RULED and 0 EXCESS. No free typeclass instance parameter on either characterization permits choosing a different law or sigma algebra. L01–L04, L38, L44 and L48 are closed declarations. L47's injectivity and surjectivity clauses have their own rows. The internal L37 is excluded from these target totals and checked at the application below. A conditional helper on its own cannot establish Theorem 1.3.

### Literal definitions

- [Basic.lean](../../BorelPrognostics/Prognostics/Borel/Basic.lean), L01–L08. The board is a function from the naturals to Bool. True receives mass $p$, false receives $1-p$. The subtype includes **both endpoints**. The coefficients are nonnegative, their extended nonnegative sum is one and the countable product is a probability. The comparisons use the usual order of these finite masses. No change of normalization occurs.
- L09–L16. The reindexing function is precomposition, which is defined on all index maps. The symmetry axiom uses only permutations and the separately proved selection result uses injections. Interleaving uses the even input first, fixing the odd input for sections. Agreement on the indicated support determines membership. A comparison to the empty event is equivalent to a tie by positivity, also checked directly in the probes.
- L17–L19. Reflexivity and transitivity are required only on measurable events. The cancellation field requires disjointness of the common summand from each of the other two, with an equivalence in both directions. The permutation field is an eventwise tie for every permutation. The section field has one unchanged ranking and **all** fixed odd inputs. L18 quantifies over pullbacks. [SelectionSupport.lean](../../BorelPrognostics/Prognostics/Borel/SelectionSupport.lean) uses measurable factorization on a support and the converse pullback identity. The two directions require no axioms about the ranking. L19 adds exactly (P1) and this equivalent form of (P5).
- L20–L24. The comparison predicate for an arbitrary set of parameters is universal membership testing. There is no measurability, closure or nonemptiness guard. The representation predicate quantifies over all measurable pairs. Universal comparison and universal nullity are proved properties of section orders at L39 and L51–L52.
- [Frequency.lean](../../BorelPrognostics/Prognostics/Borel/Frequency.lean), L25–L28. Frequency uses the initial segment of length $n$ and division by $n$. The value at $n=0$ is immaterial for convergence at infinity. The singleton event asserts convergence to the given real. The test for a set of biases requires an actual limit in that set. The auxiliary estimator outside the convergence set is not used to define the inverse.
- [Selection.lean](../../BorelPrognostics/Prognostics/Borel/Selection.lean), L29–L30, [RepresentationReconstruction.lean](../../BorelPrognostics/Prognostics/Borel/RepresentationReconstruction.lean), L32–L34, and [Characterization.lean](../../BorelPrognostics/Prognostics/Borel/Characterization.lean), L45–L46. A ranking is a predicate on all events, but only its restriction to the Borel subtype survives in the two carriers. Any relation on that subtype can be extended by existentially quantifying the two measurability proofs. On measurable arguments proof irrelevance recovers exactly the given relation. In either direction off-domain values have no effect. L33 and L46 give the stated restriction maps and L34 tests nonnullity at each individual bias.

Literal definitions L01–L05, L07, L09–L30 where applicable, L32–L34 and L45–L46, for the classical Borel convention

```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### Discharging internal assumptions and checking the maps

| Internal construction | Input beyond the endpoint statement | Where it is supplied |
|---|---|---|
| L37, sectionOrderAntiIso | Explicit hc, a universal comparison proof for every section order. This would be EXCESS on an unconditional endpoint. Its internal binders are the ranking s, the proof of L17 for s, then L23. | L44 applies the construction to L39. No hc binder remains. The inverse is the literal L34 test. L35 and the right inverse at lines 97–101 check both round trips. |
| SectionOrder.universalComparison | UniversalNullity for this ranking. | [NullComplete](../../BorelPrognostics/Prognostics/Borel/NullComplete.lean) proves it by the quota method. [Matching](../../BorelPrognostics/Prognostics/Borel/Matching.lean) then applies splitting, expansion and augmentation. [MassRoute](../../BorelPrognostics/Prognostics/Borel/MassRoute.lean) supplies a second proof using its two proved inputs. |
| SectionOrder.existsUnique_represents and Prognostic.bernoulli_characterization | UniversalComparison for that same ranking. | L39 or L52, with no additional parameter, supplies it in L40–L41 and L53–L54. For the inverse use SectionOrder.represents_frequency and Represents.recovered_set. |
| L48, bernoulliEquiv | Bijectivity of the concrete forward map. | L47 uses injectivity on the restricted order and the existence and uniqueness in L41. L49 computes the forward map. L50 identifies its inverse on every measurable pair. |

The inverse in L48 is defined by the equivalence obtained from the bijection, so any preimages selected by choice agree by injectivity. L44 has an explicit inverse, and L40 proves uniqueness. The membership of both endpoints and the empty representing set in the relevant quantifier domains prevents any implicit restriction to a generic case.

Maps L44 and L48 with their proved inverses, for the same convention

```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK
CHARACTERIZATION: OK
CHOICE_INDEPENDENCE: OK
DEFINITION_VERDICT: PASS
```


## Repeating the statement audit

From the repository root use Python 3.10 or later, Git and the pinned Lean installation.

```sh
python -B verification/lean/reproduce.py
python -B verification/lean/reproduce.py --imports
python -B verification/lean/reproduce.py --cache
python -B verification/lean/reproduce.py --build
python -B verification/lean/reproduce.py --audit
python -B verification/lean/reproduce.py --history
python -B verification/lean/reproduce.py --kernel
```

The first command works offline. The second lists the 34 direct Mathlib imports. The third delegates to `lake exe cache get` for their dependency closure. The first build may also need network access for the exact revisions in [lake-manifest.json](../../BorelPrognostics/lake-manifest.json). The fourth command runs `lake build` in the unpacked distribution. The fifth command runs the [example](../../BorelPrognostics/Example.lean), the [supplied checks](../../BorelPrognostics/AuditBorel.lean) and the additional expressions in `SUITE` in [reproduce.py](reproduce.py). The sixth command reruns the two [historical check programs](original/README.md). The seventh asks Lean's own checker to replay `Prognostics` **including** its transitive imports from a fresh environment. It can require substantial memory.

### What each check detects

1. The byte comparison uses the original ZIP digest, upstream Git blob ID, complete member list and member hashes. The import walk fixes both entry points and all 93 proof modules. A textual scan for possible proof gaps and unsafe constructs is only a preliminary check.
2. The anchor check uses the full indicated lines. In memory the negative controls insert 65 additional binders, a conjunction of 65 premises, an empty fallback for the recovery map and an edit marking the equivalence as deferred. All four must fail the digest test. The test detects changed source, even harmless comments. It cannot tell which edits would change the theorem.
3. The expanded Lean checks give the carrier, product, section, support, frequency, nullity and recovery equations and compose the published results with a direct statement of the hypotheses. The proofs of `base_check` and `six_check` go both ways. In particular, weakening an order by supplying hidden universal comparison or a preferred parameter set would leave the composition missing an argument.
4. `#print axioms` computes dependencies of each named declaration. The historical check expects precisely `propext`, `Classical.choice` and `Quot.sound` for each of its 15 results. The larger check rejects any dependency outside this set. Some definitions need fewer axioms. A passing check cannot justify reading `Classical.choice` as a theorem of ZF.

5. [LibraryCheck.lean](LibraryCheck.lean) reads every constant table in the 95 imported project modules. It counts the theorem entries, refuses a newly declared axiom and applies Lean's transitive axiom collector to each entry. It tests the collector on a reflexivity proof and a reflexive equality mentioning classical choice. The test declarations are outside the library. The older [AuditAll.lean](original/AuditAll.lean) makes a separate traversal by module index and constant name.
6. [ReplayLibrary.lean](original/ReplayLibrary.lean) asks the kernel to check the project again over its external imports. It distinguishes repeated theorem names from distinct statements and replays any additional proof terms separately. The full fresh replay uses Lean's own `leanchecker` on the root module. The software skips unsafe and partial code according to Lean's replay rules. This is a second kernel pass using the same Lean implementation, not a check by an independent proof assistant.

See the [computational record](../COMPUTATIONS.md) for the observed runs and [release record](../../RELEASE.md) for the division between mathematical and formal verification. The [additional research sources](../../research/lean/README.md) are not imported by these tests.
