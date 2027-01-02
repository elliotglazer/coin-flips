# How a mark selects one exceptional bit

These working notes accompany [Appendix B](../../marked.tex). They were written for this edition. The [earlier proof](../../../../research/orderable-images/autonomous-completeness-and-one-bit-changes.tex), [candidate](../../../../research/orderable-images/development/rr-mark-model-1.md), [second trial](../../../../research/orderable-images/development/rr-mark-model-2.md), [third trial](../../../../research/orderable-images/development/rr-mark-model-3.md) and [source history](history/) preserve the underlying work.

## 1. Choosing an address

Write \(T=2^\omega\). An input \(x\) is both a board and a subset of \(T\). Suppose the address of the inspected bit factors through \([x]\) modulo a diffuse probability on \(T\). Flipping this bit cannot change the address. A prediction attached to that class therefore gets exactly one answer right on each resulting pair. If a probability on boards can make the prediction correct almost surely, the involution exchanges an error of mass zero and a success of mass one. This refutes even the consequence of finite mass transport concerning saturation of null events under one-bit changes.

A fixed address cannot work. A mark for each class carries a board that yields a real from specified bits, together with a prediction. In a trial the address for a fresh class is read from its own stream, and the answer is read on a representative at that address. A different representative disagrees only on a null set of addresses. This last argument works only if the representative was fixed **before** that stream. It is the reason for recording a time of birth and a domain of prior assignments. See the early [inventory](../../../../research/orderable-images/development/rr-inventory.tex) and [order of sampling](../../../../research/orderable-images/development/rr-schedules.tex).

## 2. Keeping boards fixed while enlarging the event algebra

Countable closure and dependent choice keep the reals fixed. They do not decide all the bits of an arbitrary new board in one descending sequence. The extra argument is a uniform scalar decision over the frozen inventory. Include the Boolean coefficient in the support and transport outside that support. A well-orderable change cannot affect the structural test. Applying the argument to membership and nonmembership allows the terminal assignment to decide all the real-indexed instances together. In particular there is no need to well-order the real indices to close a condition. An event is a collection of boards and can still be new.

For a new event name take the test that a further compatible condition puts the trial in that event. This produces an old measurable test even off the intended domain. At a native trial it is a decision. Testing it over every coefficient of the frozen support identifies the old conditional probability. To compare a joint trial with successive trials, keep the same physical fields, transport matched keys and couple their assignments. Birth times need not agree. Fix the pair of times before testing the seed exceptions and take the well-ordered union afterwards. The projection on the full first history yields the section integral. Reverse the order in a second comparison. See [reindexing](../../../../research/orderable-images/development/rr-reindexing.tex) and the [early law calculation](../../../../research/orderable-images/development/rr-law.tex).

## 3. Why autonomous completeness survives

In the splicing argument assigning a fresh row to two distinct blocks would make the corresponding class invariant almost surely under two independent replacements. It would then be constant almost surely and already accounted for. This gives disjoint assignments of the relevant rows to blocks. The three-donor comparison aligns the codes on overlaps. The old event that a fixed splice has positive filler probability is null and supported on the rows assigned to that block. These old events form one autonomous family. Old autonomous completeness avoids them all simultaneously. There is no requirement to select good fillers simultaneously for all blocks. A stronger condition witnessing membership in the union would already give a single block for which the scalar test and the comparison contradict avoidance of the autonomous tests. See [the splicing draft](../../../../research/orderable-images/development/rr-auc.tex).

The resulting law preserves every fixed translation. The choice of which translation to apply varies with the input. This distinction is essential to the example.

## 4. Alternatives and scope

The unary construction uses the ground continuum for the support bound and its successor for the full family. The time at which a countable list of queries has appeared is bounded by the first uncountable ordinal. The construction separates these parameters, so it needs no ground continuum hypothesis. The two-wave comparison uses two copies of that same ordinal.

For the last section, the [additional proof](review/marked-laws.tex) and its [derivation](review/WORK.md) describe the old-parameter obstruction and the simultaneous singular examples. These examples prevent extending assertions about a common stream to uniqueness on the full event algebra. See the [checks](INVENTORY.md) and [revision record](FINDINGS.md) before reusing the argument.
