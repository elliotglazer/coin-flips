# Mathematical notes on transfinite inspection

These notes accompany `ad:section` of Paper IV. They include the working argument for coding the inspection in the transfer theorem, a finite test of its necessity and details of the change of schedule. See also the [first integration](history/adaptive-v1.tex), [changes](history/adaptive-v1-v2.patch), [application ledger](INVENTORY.md) and [findings](FINDINGS.md).

## Development and scope

The following earlier mathematical files in this project's `research/orderable-images/` were checked byte for byte against the shared source inventory. These are the relevant earlier texts, retained in place. H3 is an edited extract as labeled in that file.

| ID | Path within that directory | SHA-256 |
| --- | --- | --- |
| H1 | `adaptive-block-predictions.tex` | `a121e24129279be53663a49c958db7e2df0865dfca2b8bdd1e9dc6e40f201f3e` |
| H2 | `development/adaptive-partial.tex` | `0163cb0866750dbbbaa8e88e4e4073b5c247c5e851617f1fca0a0b589a9950e6` |
| H3 | `development/omega-notes-1.md` | `65df053e9b92fd6eb2e23d81228bc9c8ec23a57768858c60d0b4c17b304db968` |
| H4 | `random-boards-and-ordered-strategies.tex` | `81cc3326336b8367cd5297403ffa664814a406f7de7bd6748b3f5ab1fd02b8aa` |

H2's last section asks how to handle arbitrary memories when an early change can affect a later equivalence relation. H1 gives the construction adopted here. In H1, lines 44–217 cover the game and the many-errors reduction, 219–682 the change of schedule, 684–843 the full-board identity, and 845 onward consequences. H4's ordered union argument is available in the present paper as `c:th:union`. Paper III treats the finite-round result and related applications. The transfinite classifier result and many-errors argument are adapted from H1, with the universal transfer argument here for the finite-fragment axiom. This is a statement of development within the project, with no claim of priority.

The question in H3 of a proof based only on the two-order Fubini law, symmetries and autonomous completeness should be kept distinct. The proof below uses the graph construction to test arbitrary final events. It would be necessary to replace that step to derive the same conclusion directly from those axioms. The historical state of that inquiry in H3 is not a claim about every subsequent draft. The present handoff contains the actual integrated drafts and the mathematical work on this extension. It does not reconstruct missing intermediate scratch states.

## 1. Why code a sequence of whole classes?

Take a board with three special sites in order $0,1,2$. Partition its three-bit strings into the following subcubes, using $*$ for a free bit.

$$
*00,\qquad 0*1,\qquad 11*,\qquad 010,\qquad 101 .
$$

The three two-point cells are disjoint by the conflicts in coordinates $2,1,0$ respectively. They contain six points. The last two cells contain exactly the remaining points. Report the fixed sites of the cell and their values. On a larger board leave all sites outside the three free. Every completion of the reported values gives precisely the same report. But none of the three sites is always inspected, and no other site is ever inspected. Thus a first nonempty batch common to all boards cannot exist. Empty rounds give no replies and cannot help. An empty inspection cannot supply these different reports. This tests realizability alone. Uniform finite counting even preserves the law if each cell is refilled uniformly. H1, last section, discusses a stronger obstruction for static assignments. That result is unnecessary here.

For a positive criterion record the relation $P(x,t,u)$ meaning that $t,u$ are read and the date of $t$ is at most that of $u$. The reflexive domain is $D_x$. For fixed $x$, require a prewellorder there with no pairs outside the domain. With $I$ a union of whole initial classes, the next class consists of those $t\in D_x\setminus I$ with

$$
\forall u\in D_x\setminus I\quad P(x,t,u).
$$

This formula already returns the empty set on exhaustion. Test all $I$ simultaneously. If $I$ is such a prefix for $x,y$, the relations agree on $I^2$ and the boards agree on $I$, require equality of the displayed next classes. In particular the test at the empty prefix forces a common first batch, ruling out the example.

Construct the inspection from a record of ordered batches covering $I$ and their answers. Take the zero completion $x_0$. If the record fails to agree with the prefix of $x_0$ on $I$, stop. Otherwise read the formula above on $x_0$ and ask for that class, stopping if it is empty. Induct on the length of a reached record. Every board extending the replies has the recorded prefix. This is true at the empty prefix. At a successor compare each such board to $x_0$ at the preceding prefix. At a limit the union of increasing whole-class prefixes is itself a whole-class prefix. Every comparison on its domain belongs to one earlier prefix and all recorded bits persist. This proves the assertion and handles a class immediately after a limit. For each board the rule terminates when the quotient order is exhausted. Replacement applied to the unique order types bounds them as a set.

All these tests are on $K$, the sites and their lower sorts. The well-foundedness quantifier over subsets of $D_x$ is a board quantifier. For example, code $(x,t,u)$ in a board $w$ by setting

$$
w(0r)=x(r),\qquad w(10r)=[r=t],\qquad w(11r)=[r=u].
$$

Then a single event supplies the relation, ignoring its values on unused codes. A further event $E$ suffices for the test. For $w$ split into $w^0,w^1$ at its first digit, membership of the mixed board in $E$ is a lower formula with these predicates supplied. In the probability prescription use this formula wherever event membership is tested. The compared probability on $E$ uses the same correct record. All the event data are supplied universally. Thus one sentence suffices for the additional finite-fragment transfer. In particular no uniform choice of real codes for potentially long ordinals occurs.

## 2. Moving answers earlier

The unhelpful approach is to flip one old answer and hope every later tag still labels the same classes. A comparison in the later tag can ask about that very answer. Instead pose one new request on an argument already present at the current cut. As long as its equality to an old request can be read just before that old request answers, the new bit has the law of a bit retrieved at a first recognizable service. For a list of $k$ requests write $D$ for the event they are fresh, distinct and pending. Split $D$ by first meeting bank $j$ and the subset $S$ answered there. On the part $D_{j,S}$ the remaining tests stay pending after $j$. For a cut event $b$ and prescribed word $e$ this gives

$$
m(b\wedge D_{j,S}\wedge e)
=2^{-(k-|S|)}2^{-|S|}m(b\wedge D_{j,S}).
$$

The first factor is the shorter-list calculation after the service, and the second is the fresh law of the service itself. In particular only the recognition of the meeting is needed before that bank. It is unnecessary to decide the ultimate serving bank at the starting cut. For a later test, advanced positions that it now repeats are removed on the relevant parts, and positions still pending have the shorter conditional law after that later test. This verifies the conditional law of the remaining fresh list.

There are two distinct passages to limits. At a retained bank one proves a probability identity against each fixed earlier Boolean event by taking the meet of the shrinking freshness events and using metric density. New real arguments require separate attention. Even the increasing algebras generated by the first $n$ bits of one fresh stream produce at the limit the entire stream as a new real name. Agreement with any particular earlier name has probability zero by arbitrarily long independent tails. To obtain a bank seeing the full graph on all its present arguments, use an uncountable-cofinality cut with each lower service cofinal below it. Every argument uses only countably many approximants, now bounded below the cut.

The reason for *two* independent arrays in the table step is that only one array, $Z$, must remain disjoint from the old presentation. The other supplies padding and a reserve. At a suffix bank, let $I$ be the active index set decided in the history, with $I\subseteq\lambda$. A history-known bijection with $\lambda$ of the disjoint union of $I$ and a padded set of size $\lambda$ can be taken by a fixed injection into $\lambda$ in one direction, the padding injection in the other and the usual alternating-chain construction. For any finite list the actual indices are decided on countably many nonzero pieces. Reading the resulting array $B$ at the cut therefore works even when the number of active positions varies. After the move, retain the graph services and recover the old padded observations recursively by inverting the bijections. Serving the same padding twice as fresh observations would falsify the assertion.

For a coefficient $a$ on $H$-arguments the exchange over $H$ now places $a$ in both the original algebra $C$ and $\langle H,Z\rangle_R$. The second membership has a term witness. Countably many raw supports for its $H$ coefficients and for $a$ in $C$ avoid $Z$. Use fresh slots of the initial full-width array to replace the used $Z$ slots. This second exchange is in the original free presentation. It fixes the necessary coefficients and parameters, leaving a term for $a$ in the closed history $H$. The two exchanges have different jobs. The first uses comparison of complete services. The second uses ordinary raw-coordinate symmetry.

## 3. A final batch, two uses of a cutoff and the error bound

With a fixed round bound $\nu$, add a batch $Q_\nu$ for all remaining addresses, even if it is empty. For each address use $f$ at the unique virtual sample whose batch contains it, and send the spare field $a$ to the physical field displaced by $f$. On $Q_\nu$ this sends $g_\nu$ to $f$ and $a$ to $b_\nu$. On an earlier batch $Q_i$ it sends $g_i$ to $f$ and leaves $g_\nu$ paired to $b_\nu$. Thus the inverse of the refreshed sample uses $a$ exactly on $Q_\nu$. Swapping $a,g_\nu$ preserves every earlier batch and their complement. This also covers $\nu=0$.

The transfer code above only needs a bound by some ordinal. For the construction one needs $\nu<\delta$ to use a small list of fields. Count only nonempty rounds. The count of each play is below $\Theta$, because the map from a site to its round would otherwise cover $\Theta$. The ordinal family of stopping events has a countable subcover modulo null sets. This gives a single suitable $\nu$ for almost every original board. On that set the truncated and untruncated maps agree for *all* fresh boards, so the null exception survives the doubled integral.

Finally, there is no need for a common gap below one among all records. Fix one board before integrating out the new sample and discard the blocks meeting the prescribed well-orderable change. The remaining continuum of blocks is covered by the sets where the error probability is at least $1/n$, $n\ge 2$. If all those sets were finite, an injection of the family into the reals would simultaneously order all of them, giving countably many blocks. Hence on this one board there is a threshold with infinitely many witnesses. For each finite $k$ choose just $k$ disjoint witnesses. The bound $(1-1/n)^k$ for joint success tends to zero. This makes the inner integral zero pointwise without selecting a sequence of witnesses across boards or a threshold common to different plays. The separate ordered union argument then permits the list deleting one representative from every error block if the errors were well-orderable.
