# Four independent readings of Autonomous completeness and real classifiers

11 December 2026 · [First draft](autonomous-completeness-and-cpp-v1.pdf) · [Source with the line numbers used here](autonomous-completeness-and-cpp-v1.md) · [TeX](autonomous-completeness-and-cpp-v1.tex)

The four reviewers were fresh GPT-6.2 Astra agents. Each received just the manuscript, a request to seek a fatal flaw anywhere, and a special assignment concerning Lemma 6. Each was told to avoid earlier drafts, reviews and consultation with the other agents. These are separate runs of the same model. Their agreement can miss a shared error. This document summarizes their reports. None of them audited the later change in consistency strength.

**Overall verdict.** All four read the proof and reported no fatal flaw. The main requests were to justify that the physical inclusions in the rectangular construction really are the embeddings on terms and to separate the two changes of memory in the matching argument.

## First reader. Comparing two schedules

The reader checked the simultaneous induction in lines 28–82. With height given by the supremum of tag ranks plus one, each memory has strictly smaller height. At a fixed height the order of proof is Lemma 3, Lemma 4, Lemma 1, Lemma 2. Forgetting to a subdiagram of the same height in Lemma 4 uses the actual physical experiment.

At lines 62–70 the suggested addition is the compatibility of nested complete lower rectangles. If \(C\subset C'\), write \(W_C\) for the raw positions and all physical slots outside \(R_i\) in \(C\). The retained services see exactly the same physical past and enumeration in either reading. Inside \(C\), cofinality ensures that all its real names have already received their required answers. The lower-height law on \(C'\) preserves those answers. Induction on terms then identifies physical inclusion with the canonical map from \(F_{R_i}(W_C)\) into \(F_{R_i}(W_{C'})\). The two incomparable rectangles have a meet whose raw set is exactly the intersection. The resulting common representative argument may freely move an outside position that originally belonged to \(i\), since only the memory graphs must be preserved.

At lines 108–112, put \(S\) at \((1,1)\) and \(A\setminus S\) at \((h+1,1)\). Every outside tag has its first cut past \(h\) on that axis. Earlier services need only the parameters and spare positions of the individual tag with its memory. A smaller memory inherits the same schedule with early part \(R\cap J\).

## Second reader. Extending an arbitrary small symmetry

This reader tested whether a new argument can force a new label for an already represented class. At lines 114–126 the deletion is made on the join over all old representatives. The old values agree on overlaps by the old classification. A choice of witness depending on later randomness cannot create an additional case. Conversely, equality between a specified old real and a specified later random label has Boolean value zero, and the join of those zero values is zero.

The reader distinguished two invariance arguments. In line 124 an automorphism fixing \(H\) pointwise and fixing the remaining memory graphs fixes the reconstructed original graphs. In line 132 the proposed automorphism of \(H\) need only preserve the protected original graphs and their parameters. It may scramble the pre-cut order. It still takes \(T_H\) to itself, which is all that is required to recognize the old classes. At later services it transports the individual subsequent histories. The reader found no circular use of a symmetry of the full diagram to establish this continuation.

The reader regarded the simultaneous changes of memory at lines 128–130 as the argument most in need of a more explicit induction invariant. A suitable record includes the physical tapes at each complete history, the predecessor graphs they specify, and the two request tables on that history.

## Third reader. Supply and limits

The reader checked lines 88–104 and 128–146. For a currently matched set \(R\) the original closure \(U\) of \(R\cup J\) contains all its members. The original supply has auxiliary copies with memory exactly \(U\). Their remaining graphs are their original graphs, since the copies are outside \(J\). Equality on the full algebra restricts to equality of the two tables on \(U\).

The reader emphasized two operations. The presentation at line 100 enlarges dependencies temporarily to verify a map. A permanent reassignment in line 130 replaces \(U\) by \(R\subset U\) for one newly chosen mate. The declarations of all the members of \(R\) have already been settled. The original periods therefore work through simultaneous shortenings. Induction on the original ranks preserves the comparison lifted from the settled smaller node. At limits of countable cofinality one must replay the common schedule, since unions of node algebras need not be dense in the final one.

The image-support calculation works in both directions by adding the supports of predecessor images, the physical data of \(H\) and the matched remaining graph. The reader recommended explicitly identifying the two operations on memories and citing both Lemmas 1 and 4 at line 124.

## Fourth reader. Consequences of the extension

This reader checked the extension, the \(\omega_1\)-closure in line 146 and the downstream conclusions. Agreement of the small lift on the test argument and one Boolean coefficient suffices for strong support. The lifting argument does not need to fix the whole table in advance. Once the equivalence has strong support, forgetting and restricting recover the actual relation on every real name in the full extension.

At lines 175–194, finite second moments control overlapping and disjoint averages. Interpolation from square lengths gives almost sure convergence. For disjoint events the nonnegative difference between union frequency and the sum has expectation zero. The two integral identities use separate exchangeability on a rectangle. They do not presume independent membership indicators.

The reader checked the delay at lines 159–171 and 204–220. The new sample has empty memory and no dependents in the initial two-sample node. Deleting its initial service cuts leaves the remaining pairs closed under coordinatewise minimum and cofinal at the horizon. No general delay principle for a tag with dependents is needed. At the first occurrence the gate for the swap belongs to the request history. The whole success event need not belong there. An address from an earlier request history would have brought its label with it, so the two bits actually exchanged are both fresh. The witness term uses no second sample.
