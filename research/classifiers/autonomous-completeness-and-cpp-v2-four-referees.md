# Four readings of the second draft of Autonomous completeness and real classifiers

11 December 2026 · [PDF](autonomous-completeness-and-cpp-v2.pdf) · [TeX](autonomous-completeness-and-cpp-v2.tex) · [Numbered by lines of this Markdown source](autonomous-completeness-and-cpp-v2.md)

**Verdict.** None of the four readers identified a fatal flaw in the second draft. None found a residual use of an inaccessible cardinal, regularity of the continuum or GCH. The new argument claims equiconsistency with ZF for ZF + DC + CPP + a Fubini measure on the real index set satisfying autonomous completeness. This is a claim about the consistency of that theory. It does not assert existence of the measure in every model of ZF.

**Scope of the review.** The four agents who independently considered the [first draft](autonomous-completeness-and-cpp-v1-four-referees.md) each returned for a separate reading of the revised proof. The older report describes their work before the revision. The reports below summarize four follow-up reviews by the same readers. The [cardinal argument](../working/auc-no-inaccessible-agent-20261211.md) was developed separately. Agreement among agents using the same model can miss a common error. This review is neither a formal verification nor an external referee report. It covers the construction through §10. There is a separate proof and review of [finite-change transport](finite-change-mass-transport-and-cpp-v1.md).

## Reader 1. Size bounds and physical embeddings

Lines 16–43, 63–69 and 119–121 use \(\kappa=2^{\aleph_0}\), \(\rho=\aleph_{\kappa^+}\) and \(\lambda=(2^\rho)^+\). A support of size at most \(\kappa\) can include \(\kappa\) sets of that size. Countable terms still number at most \(\kappa\), and the total number of candidate memories and types is at most \(\lambda\) by \(\lambda^\kappa=\lambda\). Ranks use regularity of \(\kappa^+\). The latter gives room to put any small batch of periods below a new regular cut and still schedule all later ranks.

At lines 75–95 the raw set \(W_C\) for a memory rectangle consists of initial positions in the rectangle and the response positions *outside* the retained memory. The same retained services see the same past and use the same enumeration in nested histories. Cofinality identifies the restrictions of their graphs. The term embeddings thus agree with physical inclusions before the proof invokes the intersection calculation. At lines 166–168 an early request needs spare positions beyond its own supports. The late services have the whole original array. The bound on physical bits through \(h\) follows from generation by terms, independently of the ordinal size of \(h\).

At lines 125–155 the target enumeration is chosen at each service before the new bits are sampled. Corresponding requests then use identical additional ordinals. The maps on the enlarged base algebras have to preserve the earlier outside service histories. They can change internal cuts in the base experiment.

## Reader 2. The two orders in Lemma 6

Lines 129–145 and 184–201 address an apparent conflict. There is an exact supply of auxiliary copies over memories containing \(J\), but the prescribed map initially acts only over \(D\). First put two abstract branches over the protected part on each side. Transport one branch forward and the other backward with the same base action. At this stage the branches have no dependencies across them. Only then realize each side in its own original diagram, enlarging each additional memory to include the entire actual \(J\) and the earlier additional tags. Lines 113–115 show that enlargement preserves the joint term law. The orders used to obtain the two realizations can differ. No actual tag has to lose a predecessor.

At line 180 the stabilizer used to show admissibility fixes the old history \(H\) pointwise. At line 188 the map extending \(\tau\) can move its bits. It preserves the named set \(T_H\) and the protected graphs on that set. For an old class, its old value is recovered on the join over possible witnesses in \(T_H\), with agreement on overlaps. The proof uses precisely this representative test to transport old requests. Fresh label slots do not collide with old labels. At the matching cut in lines 143–147 both the base with extra raw bits and the enlarged matched memory must be read on the same physical history. The previous slot identifications and cofinality for the earlier memory give the two readings.

## Reader 3. Coherence and countable limits

At lines 125–137 one may spell out the conjugation. Write \(U=A\setminus P\), \(U'=A'\setminus P'\) and let \(\pi:U\to U'\) be the old position correspondence. Given a compression \(h:U\sqcup Z\to U\), use on the target
\[
                       \pi h(\pi^{-1}\sqcup{\rm id}_Z).
\]
The conjugated isomorphism fixes the new physical ordinals and has the old prescribed action on the original inputs. The table and inverse table formulas determine it on every term. This proves coherence without having to find nested compressions.

At lines 139–155, a fixed matching is realized on the entire diagram at a limit. The new queries that can appear from a real using cofinally many old stages are handled by the construction on this diagram. Taking only a completed union of the earlier maps would leave this step unjustified. The abstract two-branch argument works because either branch sees the other's earlier response slots as exactly the extra inputs of this same coherent map.

## Reader 4. Coverage and consequences

The first bank may face a deletion list as large as the continuum of the history. Permuting disjoint spare streams over the listed name makes the probability of agreement with its first projection zero for each individual stream. In the Boolean algebra the join of the resulting zero values over the ground list is zero. This handles the equality case without a strict cardinal gap.

Lines 159–203 correctly confine the exact supply to memories containing \(J\). At line 215, iterating the closure for \(\omega_1\) stages bounds every countable term at some stage. After each individual tag's parameters are added, a fresh set of \(\kappa\) positions is still supplied, even if the union of the eventual parameter sets exhausts the early raw array. The reader also checked the delay and gate in lines 228–240, the use of fresh lists in §9 and the restriction of the witness predicate in §10.

**Clarification to line 151.** If a statement of the general matching lemma permits only a partial pairing of distinguished samples, the final bijection for each memory and semantic type must include *all* remaining tags, including any unpaired distinguished samples. The \(\lambda\) auxiliary copies in each class keep both cardinalities equal to \(\lambda\). In the applications at lines 201 and 240 every outside distinguished sample is prepaired, so the stated matching of remaining auxiliary copies suffices there.

## Dependency checks

| Conclusion | Essential earlier steps | Failure tested |
| --- | --- | --- |
| Schedule independence | Lower-height local tables, simultaneous induction, strip comparison | Using a memory before its law is proved |
| Extension on full diagrams | Lemmas 1, 3 and 4, coherent base maps, exact type supply | Assuming continuity of the chain of closed diagrams |
| Extension on a small experiment | Lemmas 4 and 5, old-class reconstruction, two transported branches | Treating \(\tau\) as a pointwise stabilizer or shortening an actual memory |
| Strong support and CPP | Lemma 6, closure under images and inverse images, full set of real names | Exhausting all spare positions at a common stage |
| Probability and autonomous completeness | Lemmas 7 and 8, frequency and section calculations, first-occurrence exchange | Conditioning the exchange on an event known only after the bit is read |

The forward consistency implication combines the construction from a choice ground with the passage from consistency of ZF to consistency of ZFC via the constructible universe. The converse is immediate by taking the ZF reduct. The [symmetric-model theorem used by the draft](https://arxiv.org/pdf/1606.06718) is Theorem 2.8. The finite-change companion is downstream of this argument.

## File identification

The 17-page PDF has 44 link annotations. The checked Markdown, TeX and PDF have the following SHA-256 digests.

- Markdown `04665662D4075346505ABD631719AF908F30D5E947EA17C7FF2D138D0EE651C0`
- TeX `01F6F01C0872B1AF7F8BF9AB9B8394604A758BDC66E397AD7F52F096842A98B7`
- PDF `D119ED9785C92703D7F1D900B7AFDE06C1BE74FA67A810D9FAA74C3F32E72C04`
