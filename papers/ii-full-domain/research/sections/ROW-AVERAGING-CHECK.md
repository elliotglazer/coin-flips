# Verification of simultaneous integration on the square

This checks the proposed addition to Part II, §12, in ZF. The argument is valid with the stated hypotheses. It uses the board-law identities and the well-ordered null-union conclusion of Lemma 4.1. No later stationary-set result or autonomous completeness is needed.

Write \(T=2^\omega,\ I=[0,1]\), and let \(M\) be a full fair Fubini law on \(T\). Let \(\kappa\) be an infinite well-ordered cardinal with \(\kappa\hookrightarrow T\) and no surjection \(T\to 2^\kappa\). Let \(\mu\) be a probability on \(I\) with null singletons obtained by a supplied map from \(M\). Use the induced law on the square \(I^2\), with \(b^t(x)=b(x,t)\). For \(H_r:I\times 2^I\to[0,1]\), \(r\in T\), put
\[
             D_r(t,y)=H_r(t,y)-\int H_r(t,z)\,dM_I(z),
\]
where \(M_I\) is the horizontal marginal. We check that almost surely every \(\mu\)-integral of \(D_r(t,b^t)\) is zero.

## The word marginal

Each image \(F\) of \(T\) in \(2^\kappa\) has zero probability for the induced marginal \(m\). Otherwise disjoint translates of \(F\) have bounded finite packing number. Take a list of maximum finite length. Its translating elements, say \(a_i\), have \(\bigcup_i(a_i+F+F)=2^\kappa\), since any further translate intersects one on the list. This supplies a surjection from \(T\) by coding a finite index and two reals. The argument chooses a single finite list. No maximality principle is involved.

## The two orders

Use disjoint copies of \(M\) to sample heights \(t_{\xi n}\) of law \(\mu\) for \(\xi<\kappa,n<\omega\). This and all joint experiments fit on the sites by the given embedding, \(T\cong I\), and \(T\times T\cong T\). Disjoint-subarray integration follows by placing the two subarrays in separate full boards and using spreadability. It holds for arbitrary subsets of the positions and survives pushforward of either array. All heights are distinct almost surely by pairwise independence and well-ordered null closure.

For fixed \(b\) violating the assertion, fix one bad \(r\). Almost surely in the heights, for every \(\xi\) the means of \(D_r(t_{\xi n},b^{t_{\xi n}})\) converge to the same nonzero integral. Indeed pairwise independence and boundedness suffice for the variance bound at square lengths, summability there, and interpolation. Use well-ordered null closure over \(\xi\). Thus these \(b\)'s give sections of probability one to the event that some \(r\) has failure of convergence to zero in every row.

Conversely fix distinct heights. For a fixed \(r,\xi\), failure is null under the square law, since the summands are independent, centered and uniformly bounded. They need not be identically distributed. Let \(p\) be the probability of some \(r\) failing in every row. For any fixed \(A\subseteq\kappa\), the event of some \(r\) failing on every row of \(A\) has probability at least \(p\) and depends only on the corresponding subarray. At each successful section pick one witness there. In the complementary rows it has no failures almost surely, by well-ordered null closure. The conclusion also holds for \(A=\varnothing\) by taking any \(r\). Hence the probability of some \(r\) whose exact failure set is \(A\) is at least \(p\).

Now integrate \(A\) using \(m\) on an independent board. For each fixed square the possible exact failure sets form an image of \(T\), hence are \(m\)-null. Interchange gives \(p=0\). The two orders for heights and square prove the assertion. In both witness steps the argument gives a lower bound on a section of a previously defined event. No simultaneous choice of witnesses or of representatives of sections is used.

## Finite patterns and length

For the usual binary pushforward to \(I\), test each finite tuple of distinct verticals, each binary pattern on them and each dyadic interval of heights. These tests admit a common real indexing. The horizontal probability of a pattern of length \(k\) is \(2^{-k}\) by the fair law. For each good square the \(\mu\)-measure restricted to the corresponding set of heights therefore equals \(2^{-k}\mu\) on dyadic intervals. Endpoints have zero mass. Equality extends to every length-measurable set by approximation. More explicitly, open sets have their canonical countable dyadic decompositions up to endpoints. For a length-measurable set use open upper approximations of it and its complement to arbitrary prescribed accuracy. All the required bounds follow from a single accuracy at a time, and no family of codes for length-measurable sets is needed. For a positive length condition division by its length gives the conditional probability.

### Input record

The proof was checked from its mathematical statement. The earlier board and null-union inputs used here are recorded by SHA-256 below. The new typeset insertion is outside the scope of this check.

* statements.tex, d5551c6c87c5115da91e9c8ce87478d065307b5051b92b1a7a0a55fddfaeca66
* reflection.tex, fe9bb0c02ba663d46abea163d49c4e01a63c7239c26d95c506aa7487f4c82ca1
