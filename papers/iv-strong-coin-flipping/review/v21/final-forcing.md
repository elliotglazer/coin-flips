# Paper IV. Boolean interpretation over a Zermelo presentation

2 January 2027. Review of the actual elementary presentation and local transfer argument, with special attention to forcing over a coded structure, the absence of unrestricted Power Set, and the change of base.

## Inputs

SHA-256 digests identify the exact sources inspected. The first two are the targets. The remaining sources were consulted for the indicated dependencies.

| Source | SHA-256 |
| --- | --- |
| bounded.tex | 0c3e67c58fbdcd22853ab68fb6a7f9603d751ca81868a4b087225396fd23cd3a |
| presentations.tex | 2853e261f3c36ad8494496851db467ded5459af0c3a3d1d27388042f53fb759f |
| model.tex | af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a |
| measure.tex | b56faa1ea9ebe8a4781772b57f1e9229bad8a613da423ede3ff1a34303672a46 |
| prescription.tex | cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8 |
| consequences.tex | e488501b81db97c146c0150a52e965e7f8578257d251e8200f00277d6fff503c |
| pure.tex | 61cb2785950e748f072bd31756efa561ed1fa5f417d4a9a0b02157c64a49fd28 |

The typed-label and Boolean-value clarifications in the second reading were also checked. The second reading of bounded.tex has SHA-256 `46fe1b9893a97941afb3bd6a1dbe7eb2529959e5c4552bd624e45b6a9b84b88c`. The second reading of presentations.tex has SHA-256 `a9b8504a1dc1f5afc4509f45d7dc4f0969668801f0dda43d205e350757665be8`. The meaning of existence below a condition is the forcing of the existential formula. The individual witnessing names on a dense set may differ, with no assumption of a simultaneous hereditarily symmetric mixture.

## Verdict

The abstract Boolean calculation, bounded power sets, small intermediate forcing, and transfer back to the stated presentation pass this review. I find no need for Ranks, global Replacement in the presenting ZC model, or actual well-foundedness of its coded enlargement. The localized proof does not transfer all theorems provable in a ZFC ground. Its hypothesis is a proof using a fixed finite number of local power sets over the input carrier. The application in the text has this form as regards the forcing steps checked below. This is an author-side recheck of the forcing part of the assembled proof. The earlier classifier constructions and their probability calculations remain mathematical inputs.

## A. Four kinds of model and their order of use

1. The presentation has an actual countable transitive ground $P$. Its natural numbers are standard. The supplied four domains are required explicitly, including the numeral checks. No claim that bare ZC collects all names of arbitrary rank is used. The well-founded codes in the syntax argument concern $P$ and the evaluation of the four domains. In ambient ZF the evaluations and their membership relations have countable codes because the names and subnames involved are indexed by a subset of a specified enumeration of $P$. The roots and all their membership predecessors are included. Repeated values can be represented by first indices.

2. In $P$, the graph structure $H_D=(U,E)$ may be externally ill-founded. Its well-foundedness tests use the subsets present in $P$. For two pointed graphs, recursion into bits by simultaneous predecessor matches is legitimate. A nonempty set of pairs has a first-coordinate-minimal member, so the recursion domain is internally well-founded. The graph of the solution is a subset of a fixed product. Compatibility of partial solutions and extension at a minimal missing pair prove totality by Separation and Power Set. There is no collapse into actual sets indexed by arbitrary ranks.

3. In a model $C$ of the local choice theory, use internally defined names and Boolean values. The interpretations $W$ and $M$ are quotients by equality of Boolean value in the generic. The analogous interpretation by a complete subalgebra is $V_0$. The name predicates and recursions here are internal to $C$. External formula induction proves the truth lemma for each actual formula. In particular arbitrary ordinals of these structures are never treated as externally well-founded. This also works when analyzing a nonstandard model of the local theory.

4. Transfer back compares the numeral checks and the three coefficient layers only. These have the actual lower sorts as their images under the original $P$-generic. The final elementary map relates these evaluated sorts to the target three-sorted structure. The proof does not require a collapse of any other name.

## B. Coded ground

The graph equivalence relation is equality by predecessor classes. Transitivity follows by induction on the middle node of the two comparisons. Nonextensional graphs are harmless after quotienting. Foundation for an object represented by a graph follows by considering all vertices whose classes belong to the object. Minimality in this set precludes membership in both the object and the selected element. A minimality test on the immediate predecessors alone would not suffice in a nonextensional graph. The text uses all vertices.

Each predecessor set $e(u)$ injects into $D$ by selecting a representative vertex. Conversely, for a subset of $U$ of size at most $D$, all possible witnessing graph codes are already in a fixed set. Choose one for each member in $P$ and take the disjoint sum with a fresh top. The required carrier embeds into $D$ by the stated pairing and a spare place. This gives exactly the desired predecessor set. It follows that the image of a choice of witnesses in $U$ for at most $D$ many inputs is represented by a single object. This proves Collection for each fixed relativized formula. It does not invoke a truth predicate for $P$. The same correspondence proves the asserted power-set comparison whenever the set of all subsets itself fits. It proves the comparison for each individual subset even when that collection does not fit.

Copy actual ordinals through the construction parameters with their predecessors. Their inclusion maps, all maps between them and all comparison graphs are transported by this correspondence. Give unrelated slots and algebra elements labels and preserve their occurrences across the typed tables. The transitive closure of a bare algebra label is irrelevant. A numeral check uses its lower numeral checks and the Boolean constant one. At each subsequent stage transporting all coefficient functions gives all tables in both directions. The supporting subgroup test is invariant under this transport. Retaining zero entries avoids confusing a missing argument with a zero coefficient.

## C. Forcing in the absence of global Power Set

Each name in $C$ has a set of subnames, obtained by finite-depth iteration and Collection. This suffices for the atomic Boolean recursions, actions and tests of hereditary symmetry. At an existential quantifier the set of possible values is obtained by Separation on $B$. Collection yields a set of names witnessing the attained values. The calculation works for the full class, the HS class and names in a specified complete subalgebra. It also works with finite formulas having variables of different such sorts, since they use the same atomic values in the larger algebra. Every assertion with a generic can equivalently be read below a positive Boolean condition. An existential assertion then asks for density of pieces with witnessing names, rather than for a generic filter in the ground. Thus the local criterion asks for an ordinary first-order calculation for each fixed matrix.

For any ground $A\subseteq B$, the positive conditions lying below the complement of $\bigvee A$ or below some $a\in A$ are dense. The generic meets this dense set, giving the join equivalence. The same argument for complements gives the corresponding meet test. The law applies to families in the ground only. Each member of a value has a representative at an immediate domain entry with coefficient in the generic. This proves relative transitivity. For Foundation take a least internal rank among possible members at all positive finite subname depths. On a piece witnessing membership, no entry one level deeper can be a member. This proves the required density. All of these rank arguments take place inside $C$.

For Collection, collect families of witnessing names over the given domain. The orbit of their union under the common stabilizer of parameters and domain name is a set by Collection and Separation and contains only HS names in the symmetric case. A coefficient-one list is fixed by that stabilizer. Separation then removes unwanted members. Thus the symmetric interpretation has Collection. In the full interpretation first occurrences in a well-order of the name domain well-order the value. Ordinal names are bounded by check names of their internal name ranks, so the join test identifies all ordinals with ground ordinals. The same ordinals occur in the symmetric interpretation by check names and relative transitivity.

For short sequences take, for each index in the ground ordinal, the join of Boolean values of agreement with some HS name. This definition does not ask the full extension to quantify over an undefinable submodel. The indexwise joins form a ground list by Collection. Each belongs to the generic if all actual entries belong to the symmetric interpretation. The countable deciding antichains and one chosen HS representative per piece can be taken uniformly in $C$ using that same list and Choice. Fixing all pieces and representatives suffices for the resulting sequence by the closure of the support filter. An external list of entries need not be present. The claim concerns only sequences in $W$.

## D. Local power sets

Fix the positive condition $p$ and a full name whose $\mu$-indexed values cover the value of the HS name $\tau$ on $p$. A single dummy value covers the empty case. The selected witnesses are dense on the relevant Boolean parts. Indeed, for a fixed $\xi$, put

\[
        u_\xi=p\wedge\Vert\dot f(\check\xi)\in\tau\Vert.
\]

Every positive condition below $u_\xi$ admits the specified refinement, by the membership join. Thus the join of the chosen pieces at $\xi$ is $u_\xi$. The ground set of selected entries has size at most $\mu$. Closing under the stabilizer of $\tau$ preserves the bound since $|\Gamma|\le\mu$. It also cannot add an unwanted element, because all its entries retain the old coefficients. Therefore the restricted name equals $\tau$ on $p$. The condition $p$ need not be fixed by this orbit operation.

Graphs of coefficient tables on the restricted domain inject into the power set of $\mu$. Listing the HS tables with coefficients bounded by the restricted name gives an HS name, since the entire list is permuted by its stabilizer. Every HS subset occurs by intersecting its membership table with the original coefficients. The ground domain of the list bounds the interpreted size in $W$. This is a cardinal bound in the full extension, and no choice function for representatives in $M$ has been inferred. The trivial group gives the full-extension form. A tower of any specified finite length can now be used successively. For the hereditary structure on $T$ the needed set of codes is obtained from the local power of $T$, available from the coefficient domains. The assertion does not follow merely from having the power set of a well-ordered cardinal unrelated to $T$.

In hereditary thinning, the selected replacement at a given piece $r$ need equal its old entry only below $r$. Its coefficient must therefore be $r$, as in the manuscript. Equivariance transports this membership entailment to each element of the orbit even if the orbit moves $p$. Joining coefficients at repeated entries preserves it. Internal rank induction gives the desired bound on subnames, and the extra bound on the transitive closures of the coefficients yields the ordinary hereditary bound. For a small subalgebra one first renumbers the carrier. This last application is full forcing and so does not require the large symmetry group to have size at most $\kappa$.

## E. Intermediate forcing

For the subalgebra $C\subseteq B$ of the change-of-base argument, the condition $h\in C$ forces $[b]\le [d]$ exactly when $h\wedge b\le d$. This follows by applying the support map to $b\setminus d$. If $u_b$ is the Boolean value of membership of $[b]$ in the new family, the class of

\[
                        \bigvee_b (u_b\wedge b)
\]

therefore bounds each class in the family. Any piece forcing that $[d]$ is an upper bound satisfies $h\wedge u_b\wedge b\le d$ for every $b$, hence bounds the displayed join on that piece. This checks completeness for new families, beyond preservation of old joins. Mixing over maximal antichains lifts a name for one quotient element to a single old element. Collection and Choice allow these lifts simultaneously for every position in a named sequence. For a countable disjoint family subtract earlier representatives before taking the join. This leaves the classes unchanged and permits the conditional monotone convergence calculation of the factor lemma.

Completeness preserves atomic values for names over $C$. A single supporting subgroup fixes all its Boolean elements since the small support bound permits their intersection. Internal induction now fixes every $C$-name. The intermediate interpretation is a transitive subinterpretation of the symmetric one. A collapse of a given well-founded set relation in the former is witnessed by the same map in the latter. This uses uniqueness of set recursions, without any claim about external well-foundedness of arbitrary coded ordinals.

For ordinal-valued maps, countable antichains bound each coordinate by countably many possibilities. Collect the bounds simultaneously in the ground. This preserves uncountable regularity and ground cardinals for the ccc extensions. The counts of coefficient tables with domains $\omega$ and $\rho$ bound the new reals and subsets of $\rho$ by $\kappa^\omega=\kappa$ and $\kappa^\rho=2^\rho$, respectively. Thus the parameters through $\lambda$ survive. The same argument covers small lists of ground indices in the change-of-base proof. The local power-set estimate gives the powers needed in the intermediate choice ground to perform the indicated new reference construction.

## F. Application and transfer

The size accounting uses a fixed number of powers of a single covering carrier. Diagrams on a long service order refer to earlier cuts by indices on the supplied carriers. Recording a history takes a relation on these sets. Its power cost is independent of the length of that order. The set of Boolean tables on a fixed finite context is bounded. Restrictions such as being the reading of some well-founded formula are properties of those tables, so Separation and Collection can select witnesses without forming all unrestricted formulas. Ground well-orders of the table sets exist. For an unbounded iteration of admissions on a set, the predicate of eventual admission is first-order by the recursion through each given ordinal. Replacement on that subset bounds the first admission stages. No bound on ordinals in the surrounding universe is used.

The domains $N_0,N_1,N_2,N_3$ have respective size bounds $b_0,b_0,b_1,b_2$ in the notation of the text. For the second bound use the slot calculation $|B|\le\lambda$ and $\lambda^\omega=\lambda$, rather than assuming an arbitrary covering set is closed under countable powers. For later domains each coefficient function has a graph on the preceding domain times the algebra. Tables for arbitrary symmetric intersections exhaust the interpreted sorts. In particular $K$ has a surjection from the ground $N_2$ in the full interpretation. Its well-orderable types are below the preserved successor of $|N_2|$, which exists by the local power set and the ground well-ordering principle. For the obstruction proof the coordinate representatives can be taken as membership tables derived from the *one supported list*. This maintains its common support, whereas independently selected representatives need not themselves have a common support.

The transfer criterion extracts a fixed finite proof in the local theory. Each use of the coded structure for a formula can be verified with finitely many Separation instances in the presenting ground. One may enlarge the resulting finite fragment to cover the basic arithmetic, tables and dense sets used in evaluating the displayed domains. The generic join test and externally well-founded evaluation of these particular names transfer the Boolean equation to the actual presentation. The elementary map then transfers the matrix to the target. The finite-fragment result is for this specified proof. It makes no uniform assertion that ZC reflects arbitrary finite fragments of ZFC.

In the relative consistency direction the rank reflection argument takes place in an actual ZFC choice ground. Replacement there supplies the required witness-rank bounds. Countable elementary collapse in the full extension, followed by transport of countable codes and the image list to the symmetric interpretation, yields the presentations for that direction. This use of reflection imposes no extra axiom on the presenting ZC model.

## Scope of the check

The second reading makes explicit the Boolean calculation using only internally defined name classes and joins over attained Boolean values. There is no additional hypothesis about existence of a generic inside the local ground. The check does not certify unrelated parts of the probability construction or all later consistency results.
