# Elementary comparison at smaller width and grounds of height ω + ω

29 December 2026. This uses the [short service schedule](scfa-short-calendar-and-coded-existence.md), the [finite-domain calculation](scfa-bounded-zermelo-and-local-collection.md) and the two presentation theorems of the classifier, namely fixed-diagram descriptions and small truth. We write $T=2^\omega$, $K=\mathcal P(T)$, with $Z\subseteq K$ an event.

## 1. The height formulation

In the [elementary axiom](scfa-one-finite-fragment-and-the-three-transfers.md) one may use a countable transitive ground satisfying
$$
                 \mathrm{ZC}+\mathrm{Ranks}+V=V_{\omega+\omega}.
$$
The last clause means that each set belongs to $V_{\omega+n}$ for some $n\in\omega$, verified by a set hierarchy through that stage. It does not require the ordinal $\omega+\omega$ to be present. Use the coded classifier of width
$$
                  \Lambda=(2^{\kappa^{++}})^+,\qquad
                              \kappa=2^{\aleph_0},
$$
where the order indices are well-orders as computed in the ground. Assign the Boolean top and bottom hereditarily finite labels. The witness includes the system.

The bounds for the short calendar and the fixed Boolean computations show that the ground suffices for the listed consequences. The whole theory just displayed is available by a very simple choice of uncollapsed ground. In any ZFC universe $P$ take
$$
                       R=\bigcup_{n<\omega} V_{\omega+n}^P.
$$
It contains a full coded presentation of the small-width system. Every $P$-subset of an element of $R$ belongs to $R$. The same holds for every fixed finite iteration of the power operation on any element. This gives the same system and the same four finite name domains, including the tests of symmetry. All check names for numerals are hereditarily finite with the chosen top.

The countable-hull argument in §3 of the elementary axiom note, with this $R$ in place of a reflecting rank, now proves symmetric forceability over every ZFC ground. There is no reflection requirement. Take the hull in the full generic extension, preserving the event and all requested parameters. Its inverse collapse on the indicated sorts is elementary. Transfer its code and the list of images into the symmetric model by closure under countable sequences from the full extension.

The following comparison shows that one does not have to replace an already constructed large-width model to obtain the height formulation.

## 2. Cutting down the width

Work first in a ZFC ground $P$. Suppose a full classifier of original width $\lambda\ge\Lambda$ is given. Fix a small closed diagram and its parameters, including the supports of a finite tuple of reals and boards. Here “small” means size at most $\kappa$. There is a full classifier of width $\Lambda$ with a complete measure embedding into the given one, retaining those data.

Choose $\Lambda$ raw positions including all indicated raw parameters and all positions used in the small presentations and deletion lists. Use a closed set of tags containing the given diagram. Close under supply by $\kappa^+$ stages. At each stage for every small closed memory in the chosen tags, every small raw support in the selected positions and every admissible type over them include $\Lambda$ auxiliary copies from the large diagram with that exact memory. Include also $\Lambda$ distinguished samples. The number of requirements is at most $\Lambda^\kappa=\Lambda$. Choose copies with the specified support and deletion terms as witness data. If the supply is indexed only up to equality of normalized tables, the same support and deletion terms may be used as witnesses for the equal type. Repeated requirements need be served only once. Regularity of $\kappa^+$ ensures that every small memory in the final subdiagram occurs in time.

Here are two details of this selection.

* The types on a fixed small memory and support are the same at the two widths. Read them by restriction to those parameters and $\kappa$ further spare raw positions. The local table calculation and permutations of positions recover the value on any argument using only countably many positions beyond the parameters. Equivalently use the fixed-diagram real descriptions, whose values restrict by the real-formula induction. For a proposed smaller type, lift its descriptions to the large width. Domain and equivalence requirements are real-variable tests, so they persist. Deleted entries given by terms use the same positions. This supplies the type at large width. In the other direction one restricts. This argument also covers the given initial diagram in memory order.
* The map on Boolean terms using the selected tags and raw positions preserves the laws. Each countable list of such terms uses a common small closed support with spares. In the full presentation forget the other tags to raw positions and then restrict to the subarray. The resulting law on that support is the same as the small-width law, by the free comparison. This proves the claim for the terms and their completion. The embedding is complete since countable joins suffice in either probability algebra.

Name this embedding $i:B_s\to B_l$. Use a copy of the smaller system with the coded finite-type indices of §1. In particular the selected *old* indices may have arbitrarily high rank, since it is only their renamed copy that must be in $R$. The map $i$ can remain in $P$. Given a full generic $G$ over $P$, $G_s=i^{-1}G$ is generic over $P$ for the smaller system and hence over $R$. The sets of reals, boards and events computed by the smaller system over $P$ and over $R$ agree by the finite name domains.

## 3. Elementarity on the actual sorts

Each supported board in the small system is read by a pure real formula over a small diagram and its parameters. Use the same expression over the corresponding diagram in the large system. For a real use the digits under $i$. For any finite tuple $\mathbf d$ of such presentations and pure formula $\varphi$ in the ground,
$$
          i(\|\varphi(\mathbf d)\|_s)
                       =\|\varphi(\mathbf d^{\uparrow})\|_l.       \tag{1}
$$
Here use the pure language of §2 of *A universal fourth-order sentence for the real-classifier model*, coding a board by the first graph in a padded pair. Indeed for a common small description $s$, both sides are the image of the same element of its probability algebra $C_s$. The atomic operations on terms are the same. Boolean combinations commute with the embeddings. For an existential quantifier the value in $C_s$ is
$$
           \bigvee_{e:s\to t} p_e\bigl(b_t(\psi)\bigr).
$$
The domain of **abstract** extensions is identical. Every extension of a given realization is described there, and each abstract extension can be realized in either full classifier over that realization. There are enough unused positions and exact copies of all types at both widths. The maps $p_e$ use just the same small algebras and embeddings. The small-truth lemma therefore proves (1) by induction, including quantification over boards. Mere completeness of the probability embedding would not justify the latter quantifier.

Equation (1) for equality shows that lifting evaluations is well defined and injective at these generics. In particular the lifting map on a board is independent of the presentation, even when two presentations agree only at $G_s$. The map fixes the reals in its domain. A board generally acquires new real arguments under the map.

Now prescribe an arbitrary event $Z$ in the large symmetric model. Use the pure event representation theorem to write $Z=\{x:\psi(d,x)\}$ there, with a ground formula and a supported pair $d$. Include the support of $d$ in §2. The pair can be packed into one board using the ground enumeration of its reals. Interpret the same formula at the corresponding smaller pair to give $Z_s$ in the smaller symmetric interpretation. If the formula is high in $P$, compute its supported Boolean coefficient table in $P$. That table on the small board domain belongs to $R$, regardless of the rank of the original syntax. In particular this use of the formula does not require an internal code of every formula in $R$.

Translate any fixed first-order formula with predicate $Z$ by substituting $\psi(d,x)$ in the large system and its counterpart in the small one. By (1) this gives
$$
                   \mathcal A_{Z_s}^{D_s}
                              \ \preccurlyeq_{\,e}\
                   \mathcal A_Z^{D_l}
$$
where $e$ is the lifting map. Each of the initially required reals or boards is an image since its support and description were retained.

## 4. An alternate proof by a closed elementary substructure

Here is another way to do the comparison. For an event given by a pure definition it checks all first-order quantifiers without a second application of the formula comparison. We use the fixed-diagram real-variable theorem and the real-formula restriction and pruning arguments, with the event representation theorem used once to produce that definition. All steps before interpreting the generic are in the full choice ground.

Choose a sufficiently large set structure, for example a rank containing every set used in the following bounded calculations, with the full data and auxiliary functions named. Include the domains of real names and normalized supported board tables, their Boolean equality and membership tests, the table on board names of a chosen name for $Z$ and the Boolean truth tables of the first-order language expanded by $Z$. Include witnesses for the prescribed parameters. Take an elementary substructure $X$ of size $\Lambda$ with $\Lambda\subseteq X$, closed under $\kappa$-sequences. This exists by $\Lambda^\kappa=\Lambda$, using a union of $\kappa^+$ successive elementary enlargements. In particular a small set in $X$ is a subset of $X$, and a small subset of $X$ belongs to $X$. Take the ambient structure sufficiently large to see all the indicated powersets and truth calculations, or name the actual operations and relations explicitly.

The Boolean algebra $B_l\cap X$ is a complete subalgebra. For any family of elements of the intersection a countable subfamily suffices for the join, and that subfamily belongs to $X$. It is generated by countable terms on the raw and tag indices in $X$. In one direction take a term in $X$ by elementarity and observe that its countably many symbols are in $X$. In the other direction the whole term belongs to $X$ by closure. Membership of a tag in $X$ brings its entire small memory, declared raw parameters and deletion list into $X$.

As in §2 the restricted algebra is the free algebra of the selected diagram on the selected raw positions. There are $\Lambda$ many such positions and distinguished tags by elementarity. To see exact supply, consider an arbitrary small memory, raw parameters and type at the selected width. All small supports, together with the additional spares, can be taken in $X$. Use the fixed-diagram real descriptions, pruned to hereditary size $\leq\kappa$ on the small signature. Formula codes can use labels indexed by $\kappa$, along with lists of the parameters. Thus the codes and lists belong to $X$. In the large algebra they describe a type, by real-formula restriction on the given memory, and it belongs to $X$ by definition from those parameters. The same applies to the deletion terms. The set of large auxiliary indices for this exact type has size $\lambda$. An injection from $\Lambda$ to that set can be chosen in $X$, giving $\Lambda$ indices in $X$. This argument uses only memory and type data, and does not demand invariance of the whole smaller system under the entire large group.

Write real names as Boolean digit lists. The smaller real names are precisely the large real names in $X$, by closure. The smaller normalized supported board tables are precisely the restrictions to these arguments of the large normalized supported tables in $X$. Indeed every such large table has a small support in $X$ and a real formula over this support in $X$. Its restriction is supported by the corresponding data in the smaller experiment. Conversely take a small-system table. Its support, pruned real formula and parameters belong to $X$ by the same reasoning as for types. The large reading is supported and belongs to $X$ by definition, and restricts to the given table. For both directions use strong support and real-variable restriction after forgetting other tags, as in the fixed-diagram proof. This use only concerns real arguments.

No two distinct normalized tables in $X$ have the same restriction, since a witnessing argument can be found in $X$ by elementarity. The Boolean values for equality on a tuple of names from $X$ are unchanged on restriction. Indeed any join testing disagreement is already attained by a countable list in $X$, by elementarity and ccc, and all elements of that list belong to $X$. The same argument applies directly to the Boolean values of the first-order quantifiers at tuples from $X$.

Choose $X$ to contain the pure definition and small parameters of the large event as in §3. Its restriction to names from $X$ agrees with the event defined from that formula in the smaller classifier, by (1). One needs this check or a separate argument for support. An arbitrary restriction of a supported event along a complete embedding is not automatically supported by the smaller group.

## 5. Consequences

In the ordinary large-width generic extension, do the comparison in the full choice extension and take a countable hull there, including the small system over $R$, the smaller generic, the evaluated domains, the elementary map and the required parameters with specified preimages. Compose the inverse collapse on the smaller sorts with $e$. The countable code and sequence of final images belong to the large symmetric model by its countable closure. Thus even the original large classifier symmetrically forces the height formulation.

Likewise, in ZF the elementary axiom with a full countable ZFC ground implies the height formulation. First pack a requested countable list of parameters into one board by disjoint tagged columns (lower sorts have canonical codes too). Ask for this board in the range. Inside the countable ground take the width comparison for the given predicate and the preimage of this one board. Then compose the two maps. Each column is recovered by a first-order definition with its integer index, so each requested entry is in the composite range. This avoids assuming that a countable list of names chosen externally lies in the countable ground. All the indicated maps exist as sets in the ambient universe by evaluation on the countable domains.

In particular the two applications of the full ground principle in [the transfer argument, §5](scfa-one-finite-fragment-and-the-three-transfers.md) apply to this height formulation under the same inputs. The height principle does not reverse the full ground implication on the basis of this argument. Indeed the consistency observation in §4 of that note distinguishes their symmetric forceability over arbitrary ZFC grounds.
