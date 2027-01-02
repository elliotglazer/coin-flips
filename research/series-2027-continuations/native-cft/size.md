# Size in coin-flipping theory

2 January 2027. Use ZF without Power Set, full Separation and Replacement, and the coherent numerical presentation in [Comparison](comparison.md). Nothing here uses Collection or a set containing all events. Write \(T\) for the class of binary streams, identified with the reals, and \(\mathcal P(T)\) for the class of sets of streams.

## 1. The top power set is missing

**Theorem.** There is no set containing every set of streams.

Suppose otherwise. Then \(T\) exists as a set by taking a union and separating, and \(\mathcal P(T)\) exists by Separation. Let \(E_0\) be eventual equality on streams. Draw one board on \(\mathcal P(T)\times\omega\), giving rows \(z_A\in T\). Starting with \(A_0=\varnothing\), put
\[
        A_\alpha=\bigcup_{\xi<\alpha}[z_{A_\xi}]_{E_0}.
\]
This recursion is definable at every ordinal and its values are sets. For each fixed \(z\) there is a first stage \(\alpha\) at which the output class is repeated. Otherwise Separation on \(\mathcal P(T)\) collects the range of the injective class function of ordinals \(\xi\mapsto [z_{A_\xi}]_{E_0}\), and Replacement by the inverse gives a set of all ordinals. This replaces the use of a Hartogs number in the ambient proof. There is a unique earlier occurrence \(\xi<\alpha\). The two inputs \(B=A_\xi,\ C=A_\alpha\) are distinct since each successor up through \(\alpha\) adds a new class and the inputs are increasing.

Changing any fixed finite number of entire columns does not change a single output class, and therefore does not change the selected pair \((B,C)\). Freeze the exterior of columns \(n,\ldots,n+k-1\). The two chosen rows agree throughout the interval with conditional probability \(2^{-k}\), by fairness on distinct sites. Thus the probability of agreement from \(n\) onwards is at most \(2^{-k}\) for every \(k\), hence zero. Countable union contradicts the chosen eventual agreement. All tests are uniform formulas of the board and integers.

## 2. Getting a small range

Call \(2^Z\) the class of boards on \(Z\). If it is not a set, then for every set \(Y\) and every function \(Y\to 2^Z\), the image is null. In fact if \(D\) is the image, then \(D+D\) is a set. Given a finite list of pairwise disjoint translates of \(D\), the forbidden positions for the next translate lie in a finite union of translates of \(D+D\). This cannot contain the entire class of boards. Finite induction gives arbitrarily many disjoint translates.

**Random cut lemma.** Draw a board \(U\) on \(Y\times Z\). Suppose that, for each fixed \(a\subseteq Y\), the two sets of rows indexed by \(a\) and \(Y\setminus a\) almost surely have disjoint ranges in \(2^Z\). Then almost surely the row map is injective. Indeed draw \(a\) independently by flipping on \(Y\). At any noninjective \(U\) the probability of separating a fixed colliding pair in a prescribed direction is \(1/4\). No choice of a pair as a function of \(U\) is required. Integrating the collision across the cut in the two orders proves the claim.

If \(2^Z\) is not a set, the premise holds. For fixed \(a\), add the same independent board \(w\subseteq Z\) to every row on the first side. At each fixed \(w\) this is just a translation, so the collision probability is unchanged. At each fixed \(U\), the forbidden values of \(w\) form a set, a range indexed by \(a\times(Y\setminus a)\), hence are null. Apply Fubini.

It follows that **every missing power set bounds every set by an injection into its elements**, in the sense that the injection has a set as its range. In particular if \(T\) exists take \(Z=T\), by §1. Otherwise take \(Z=\omega\) and then use singleton sets of streams. Hence every set is equipollent to a set of sets of reals. If the reals do not form a set then already every set is equipollent to a set of reals.

## 3. Under autonomous completeness

Assume AuC on all boards. In the random cut lemma take *any infinite* \(Z\), whether or not \(2^Z\) exists. Each fixed board on \(Z\) has probability zero by the finite bounds \(2^{-n}\) using \(n\) distinct sites, with no need for one infinite choice.
Fix a cut and a particular board on \(Z\). The probability of being hit by some row on the first side is zero by AuC. Fubini with a fresh board on \(Z\) therefore shows that almost every first side has null range. After fixing one such side, all rows on the other side avoid that range simultaneously by AuC. Apply Fubini and the random cut lemma.

Thus for every set \(Y\) and infinite set \(Z\) a random array on \(Y\times Z\) has injective row map almost surely. Taking \(Z=\omega\) proves the promised size bound. With \(T\) a set this yields a maximum cardinal, \(|T|\), and the transitive closure of each singleton has size at most \(|T|\). A quotient of a set of reals also injects into the reals. Indeed the quotient is a set by Separation and Replacement.

If \(2^Z\) exists for any infinite \(Z\), then \(T\) exists. To see this send \(Z\) injectively to a set of streams. Descend its binary tree by always taking the first immediate successor with infinitely many extensions in that set. Infinitely many discarded successors have an extension, or a tail cylinder contains just the limiting branch. Index the nonempty discarded pieces in order, obtaining a surjection \(Z\to\omega\) by giving the remaining point, if present, a default. The preimages of sets of integers now range over members of \(2^Z\), so \(T\) is a set by Replacement. Consequently every existing power set of an infinite set is equipollent to \(T\), by the random-array theorem in both directions.

These conclusions about hereditary size concern the internal universe. They alone do not identify the model with the **external** set of all hereditarily real-sized sets of an arbitrary surrounding universe. A transitive small universe may omit reals or subsets of its reals seen outside.
