# Sections of a random square

This mathematical note records two approaches. The first is a reconstruction of the initial argument for one bit on each line. No separate earlier file of that argument was saved. The second is the working proof for D13. Its first TeX version is [here](first-proof.tex). The [separate check](ROW-AVERAGING-CHECK.md) concerns the mathematical argument.

Let $I=[0,1]$, $T=2^\omega$ and $M$ a fair full Fubini measure on real positions. Write $b^t(x)=b(x,t)$. Use one fixed injection of an infinite well-ordered cardinal $\kappa$ into $T$, and suppose $T$ does not map onto $2^\kappa$. Throughout, $\mu$ is a point-null probability on $I$ sampled by a fixed function of a board with law $M$.

## The sign of a bias

The one-line argument of §14 gives a conull set for each given line. It leaves a real-indexed family of exceptional sets. Even the events specifying a fixed real on the first countable block are null and cover the whole space as that real varies.

Take heights $t_{\xi n}$, $\xi<\kappa$, $n<\omega$, on disjoint full boards, separate from the sample $b$. All heights are distinct almost surely by Lemma 4.1. Consider the event that some $x\in I$ has limiting frequencies of $b(x,t_{\xi n})$ as $n$ varies, with all $\kappa$ limits strictly above $1/2$ or all strictly below. For fixed $b$ having a biased vertical, use that one vertical. The bounded averages argument in Theorem 12.6 and well-ordered null closure give probability one for this event in the heights.

Fix distinct heights. For a word $u\in 2^\kappa$ flip the bits at every $(x,t_{\xi n})$ with $u(\xi)=1$. This is a single translation of the square. For fixed $b,x$, each desired side of $1/2$ specifies at most one word. If a limit fails to exist or equals $1/2$, no such word works. Otherwise the sign of each limit before the flip determines whether the corresponding bit of $u$ must be one.

The set of successful words is contained in an image of $I\times 2$ (use a zero word as default). This image is null under the $\kappa$-marginal of $M$, since finitely many translates of its difference set cannot exhaust $2^\kappa$. First integrate in $u$ to get zero. First integrating in $b$ instead gives the same probability as with no flip, by translation invariance for each fixed $u$. Now reverse heights and board. Almost every board has no biased vertical.

## Which part needs a bit?

A complement flips a sign, but for an arbitrary observable there may be no transformation reversing the error. Instead use a word recording exactly which rows have an exceptional outcome. For fixed distinct heights, center the observable $f_r(t,z)$ by its mean in $z$ separately at each $t$. A row is exceptional if the averages of its centered observations do not tend to zero. For fixed $r$ and a given row this is null by the variance bound. Only independence and boundedness enter. In particular the variables can have different distributions.

A common exception on all rows would give the same lower bound for realizing any exact pattern of exceptions. Expose just the designated rows. Any witness to an exception on all the designated rows works almost surely on the rest in the sense that all the remaining averages for that witness converge to zero. We only assert a section bound and choose no witness function. The set of patterns a given board can realize is again an image of $T$. Integrating an independent word proves the bound must vanish. This is precisely the step in [the earlier range argument](../outer-measure/range.md) that does not use the special form of a missed test.

For a fixed bad square, the erroneous integral supplies the same nonzero mean in all rows of sampled heights for one fixed test. Thus the two orders of integration give the result for all tests at once. Applying it to finite-coordinate indicators multiplied by dyadic interval indicators gives the line conclusion. The passage to every Lebesgue measurable set is deterministic for each successful square. It costs no additional union of exceptions.

## Scope and variations

* For any fixed family of tests as in Theorem 12.6 a sample gives a deterministic map $t\mapsto b^t$ whose graph integrates all those tests as the product does. The graph itself distinguishes its law from the product, so the tests must precede the sample.
* For fixed $Y$ of positive length the conditional law on any finite list of distinct lines is fair product. On each successful square the same conclusion for coded Borel tests of countably many distinct lines follows by applying uniqueness on the supplied Borel codes to the cylinder probabilities. No interchange over an arbitrary collection of sets of streams is asserted.
* The argument samples heights from a single fixed function of $M$. A different total extension of length in Theorem 14.1 need not be presented this way. Whether that weaker premise suffices for simultaneous bisection of every line is a separate question.
* The word estimate also works if all images of the reals are null for the induced word marginal. For this marginal the latter condition excludes a surjection, and the disjoint translates argument proves the converse. Any weakening must use more structure of the patterns or avoid that estimate.
