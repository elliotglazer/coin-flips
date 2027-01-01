# The range of a random sequence

Working proof for D12, 1 January 2027. This note was written for the new theorem. It uses the notation of Part II.

## A separation problem

Given a Fubini measure on $\kappa$, read its bits as $\kappa$ uniform points of $[0,1]$. Suppose there is no surjection $T\to 2^\kappa$, where $T=2^\omega$. A range of outer length less than one has a single cover by intervals with sum of lengths less than one. A list of these intervals can be coded by a real. It suffices to take rational open enlargements within geometric error bounds, using the first admissible rational pair in a fixed enumeration at each step.

For an individual short cover the probability that all the points belong to it is zero. Taking the union over all real codes would require an additional argument. Also, a cover of some of the points usually includes some of the remaining points. Membership in one open set need not distinguish two given subcollections of individual points.

## Amplifying one test

Group the points as $(x_{\alpha n})_{\alpha<\kappa,n<\omega}$. For a proposed cover $U$, read its answer at $\alpha$ as one if **every** entry of row $\alpha$ belongs to $U$. For fixed $U$ of probability $p<1$, the chance of a one at a given row is bounded by $p^k$ for every finite $k$. This is why we use countably many entries per row. No gap uniform over the covers is required.

Hold $A\subseteq\kappa$ fixed. If the entries on $A$ have a short cover, fix a single such cover while computing the section over the remaining rows. Almost surely every row outside $A$ fails the test, by closure of null sets under well-ordered unions. This cover recovers exactly $A$. We have bounded the probability of an existential event without choosing covers as a function of the exposed values.

## Reversing the experiment

For fixed $x$ the possible answers are an image $D$ of $T$. Here any invalid code can be sent to the answer from the empty open set. The sum $D+D$ is also an image of $T$, as is each nonempty finite union of its translates. None fills $2^\kappa$. Given disjoint translates $h_i+D$, take the next shift outside the union of $h_i+D+D$. Thus any prescribed finite number of disjoint translates exists. Translation invariance makes $D$ null. This is the image calculation in [Theorem 12.2](../../applications.tex).

Read $A$ independently in a spare block. The probability that some cover gives the answer $A$ is zero. Its other iterated integral is at least the probability of a short cover of the full range, since restricting to the rows of $A$ can only help. This proves the claim.

## What the proof gives

Only a bound below one for each individual covering test and a fixed parametrization by reals were used. Equivalently the sample meets every member of a prescribed real-indexed family of positive sets for its one-point law. The tests may use the full domain of this law. After sampling, the well-orderable range has mass zero for the same law. Taking its complement as a single test explains why the family must be fixed in advance.

One can partition the sample indices into $\kappa$ sets of size $\kappa$ using $\kappa^2\cong\kappa$. Apply the result to all parts simultaneously by Lemma 4.1. The probability of a repetition at any two given indices is zero by the block identity and point nullity. There are only well-orderably many pairs, so almost surely every test has $\kappa$ distinct hits. This uses no regularity assumption on $\kappa$.

When a surjection exists the argument simply loses the nullity of the answer set. Surjectivity alone does not say what answers a particular array realizes.
