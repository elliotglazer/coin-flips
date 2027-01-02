# Source history for Part IV

Part IV · 2 January 2027 · 216 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Public edition

For provenance and any link edits see the [shared inventory](../../research/series/ORIGINS.tsv). Earlier papers, sections and working names are identified as at the time of review. Where a source has since changed, use the recorded source map rather than its current basename.

### Version 2.1 working records

[Inputs and intervening revisions](history/V21-SOURCES.tsv) · [Candidate components](history/v21/working/) · [Review inputs](review/INPUTS.tsv)

- [Paper IV. Application preflight for Zermelo grounds](review/v21/final-applications.md)
- [Localizing the classifier construction over Zermelo choice](review/v21/final-classifier.md)
- [Paper IV. Boolean interpretation over a Zermelo presentation](review/v21/final-forcing.md)
- [Independent check of the graph interpretation and local transfer](review/v21/final-hull.md)
- [Final mathematical review of the bounded prescription](review/v21/final-prescription.md)
- [Local transfer of the classifier applications](review/v21/zc-applications.md)
- [Localizing the real-classifier construction](review/v21/zc-classifier.md)
- [Paper IV. Zermelo grounds and the local forcing calculation](review/v21/zc-ground.md)
- [Paper IV. The hereditary argument over a Zermelo choice ground](review/v21/zc-hereditary.md)
- [Bare ZC as the ground theory in Paper IV](review/v21/zc-obstacles.md)
- [Paper IV. Localizing the prescription in a coded ZC ground](review/v21/zc-prescription.md)
- [Localizing the invariant predicate and small truth arguments](review/v21/zc-pure.md)
- [Paper IV. Countable transitive models with a point-null law](review/v21/zc-real.md)
- [Paper IV. Zermelo Choice and elementary transfer](review/v21/zc-transfer.md)

The reviews cover the inputs identified in each file. Their names describe separate mathematical checks by agents. The [findings](FINDINGS.md) explain how they affected the final manuscript.

Version 2.0 introduced the calculations for the indexed ideals and gave the uniqueness and separation arguments. Version 2.1 verifies the required event transfers over ZC.

## Source sets

- [Earlier editions](history/V1-SOURCES.tsv) lists the filenames, locations and hashes needed to recover the preceding manuscripts. For the second assembly two working sources were present before their inclusion in the active TeX graph. The inventory records all 23 files. Its root loads 21. Assembly E uses all 28 of its inputs. Assembly I uses all 29, including the ground-theory argument.
- [Working assemblies](history/V2-SOURCES.tsv) records each file in five snapshots. A gives the first collection of the new sections. B and C retain later integration work. D incorporates the last mathematical changes of the 2.0 series. E is the last 2.0 assembly. [Assemblies F–I](history/V21-SOURCES.tsv) follow the revision through the present text. Read the last assembly I to obtain the files of this release. For any snapshot place the bytes at the indicated path under the name in the file column in an empty directory.
- [Earlier fragments](history/v2/earlier/) predate or supplement these snapshots. The drafts are not necessarily standalone TeX documents.
- [Review inputs](review/INPUTS.tsv) records the 173 pairs of a review and a cited 64-digit source digest. The last field is relative to the repository root at the release tag. [The checker](history/revisions.py) verifies the bytes, accounts for the cited digests, follows the TeX inputs, and compares the final sources with the release. The individual reviews retain their original numbering and file labels.
- [Earlier development](WORK.md#previous-record) is reproduced in the historical section below. Earlier verdicts cover their inputs only.

## Additional mathematical readings

- [Paper IV. Cross-check of the ideal and calibration arguments](review/v2/calibration-interface.md)
- [Paper IV. How many changes preserve a typical outcome?](review/v2/calibration.md)
- [Independent review of the coset extension and its consequences](review/v2/coset-independent.md)
- [Independent mathematical check of the ordered cover construction](review/v2/high-labels-check.md)
- [Paper IV. Ordered unions and the hierarchy of exceptional events](review/v2/indices.md)

See [findings](FINDINGS.md) for the changes made after the reviews and [the verification inventory](INVENTORY.md) for their effect on downstream statements.


## Previous record

The text below records v1.1.0 and its predecessors. Its numbering, notation, scope, file references and verdicts are historical. See [the predecessor source map](history/V1-SOURCES.tsv). Current claims and corrections appear above. Earlier identifiers retain their original meanings.

<details><summary>Earlier ledger</summary>

# Development of the elementary presentation argument

These are release working notes for the arguments joining the classifier, the prescription and the axiom. They preserve auxiliary derivations, rejected shortcuts and scope choices. [The research guide](RESEARCH.md) locates the prior TeX and Markdown, including earlier mathematical work that remains directly available in this repository. The full working versions of this argument are in [history](history/). The paper uses an edited extension of those arguments.

## W1. What an elementary presentation must tell us

There is a tempting formulation in which the map need only preserve the incidence relation on some countable list of boards. The extension would preserve statements with the witnesses on that list. It would give no way to conclude a formula of the form “for every board there exists a better test” in the receiving model. Nor would an elementary map of the three sorts without the event predicate suffice. Even on the countable image a changed predicate can distinguish two identical tuples. The appropriate object records a predicate $Z_0$ on the small domain and makes the embedding elementary in the expanded language. Then a first-order calculation with $Z_0$ transfers before we vary the target event.

Here is an explicit cost calculation. A code for one formula and one assignment in the large structure is a board. The set of true such codes is an event. Quantifying that set existentially after the given event has the wrong form. Instead take an arbitrary event $S$, check the clauses of satisfaction for it, and guard the test by their conjunction. This only quantifies over integers, reals and boards. In ZF the relation exists by recursion and two such relations are equal by induction. Thus in the one successful branch all formulas, with all assignments, are available at once. The code for a small transitive presenting structure and its evaluation relation uses reals. A list of images of its lower sorts uses just a board. Requiring a specified countable parameter list to occur among those images costs no further event. This explains the exact existential and universal quantifiers in `def:scfa` and `lem:syntax`.

## W2. Witness theory, generic truth and rank bounds

Take $N_0$ to be the canonical numerals and recursively take $N_{i+1}$ to be the hereditarily symmetric Boolean tables on $N_i$. Suppose that a name $u$ evaluates to a subset of the $i$-th sort on a piece $b$. The table $\sigma\mapsto\|\sigma\in u\|$ on $N_i$ has all the symmetries of $u$ and gives the same value on $b$. The representation also works if many arguments name the same element, and there is no need to pick a set of inequivalent names. In particular these four sets alone compute a fixed list of first-order matrices on the lower sorts with an event predicate. All Boolean quantifiers involved in doing so are set joins.

For actual transfer we can use exactly a finite set of ZFC axioms. Retain enough to prove that every system in the specified definition gives value one to the fixed matrices, with all instance variables represented on the indicated sets of names. Add the finite proofs of the existence and recursion equations for the objects used by each matrix and of the dense join tests. A generic over a transitive model of this fragment interprets each recorded join as union even if the algebra there is externally countable. If a set of summands has join $b$, the conditions below $\neg b$ or below some summand form a dense set. A generic hitting $b$ must hit a summand. This proves the needed truth assertion by induction, without a global power-set or Collection argument in the presenting extension. The finite fragment is extracted by an ordinary proof enumeration with the specified fixed assertions as goals. The existence proof gives termination. It is not a numerical estimate on the fragment.

Finite reflection above the system data makes a limit rank of the choice ground compute the same four sets. All subsets of any given member of this rank are present, all separating formulas define subsets, and the membership ranks and hierarchy sequences through each required height lie in the rank. Hence full Zermelo with Choice plus existence of ranks can be included alongside the finite fragment. A countable hull in the full extension gives the actual presentation after collapse. Its formulas are evaluated on identical sets in the full and symmetric interpretations, and its countable sequences of image boards are present by short-sequence closure.

A shorter argument would replace the finite fragment by arbitrary Zermelo grounds with rank existence. That leaves the named operations and Boolean assertions unverified there. Another shortcut would use the low height $\omega+\omega$ for the ordinary construction. It cannot even contain its long ordinal schedule. The alternative coding and short clocks in the earlier notes are separate proposed approaches. We only shorten clocks inside $\mathcal H$ for the computation on small diagrams. The original construction retains the long schedule.

## W3. Losing a quantifier in the autonomous-product test

For a specified block involution $h$ on $2^J$ one could be tempted to write
\[
 [(\forall A\subseteq 2^J)\ v_J(h^{-1}A)=v_J(A)]\ \Longrightarrow\ P.
\]
Supplied as a hypothesis of an implication, this uses an existential event in negation normal form. Giving the entire family of transformations and a particular test relation in one event does not fix that defect.

A repair is to fix the one correct truth record used to read all measures. For each candidate small description structure $r$, legal finite list $i$ and assignment $d$, let $B=B_{r,i,d}$ be the corresponding section of the basis, as in [testing.tex](testing.tex). All indices and assignments fit into one board. In the classifier the actual ground already yields
\[
 v(E)=\sup\bigl(\{0\}\cup\{v(B):B\subseteq E\}\bigr).
\]
Allowing all candidate codes preserves that equality. The true candidate gives one inequality and monotonicity gives the other even when some other candidate records have no interpretation as a ground. This is an additional universal event assertion.

Project to any block $J$. If $B\subseteq \pi_J^{-1}A$ then $\pi_J B\subseteq A$ and $v_J(\pi_J B)\ge v(B)$. Consequently the one-sided lower bound on the inverse images of just the projected tests implies $v_J(h^{-1}A)\ge v_J(A)$. Applying it to $h^{-1}A$ gives equality. Taking the projection is an existential over boards. This proves the transferred antecedent with exactly its required quantifiers, with no simultaneous selection of approximants or preimages.

## W4. Why the first ordinal quantifier cannot select a single ground

The test record includes many candidates indexed by well-orderable sets of reals, some of which omit real parameters from the original ground. There is no identified ground predicate in the model. A single existential candidate could therefore give spurious values. For the strict lower test at $q$, use one well-orderable $b$ and demand a successful witness for every well-orderable $b'\supseteq b$. In the classifier there is a threshold $b_0$, the original ground reals, beyond which candidates exist and every candidate has the desired transfer property. The required extension can always be enlarged to $b\cup b_0$ without any uniform choice of a well-order. This is why the strict inequality in `lem:tail-test` is important. For each successful test it gives a subset of the proposed event with strict lower bound $q$, even in an extension with the same reals and boards, because the test after the record and threshold uses only those sorts.

Suppose the extension has dependent choice on the board set and write $m$ for the original law. For a new event $E$ let $l$ denote its prescribed value. Every old event $A\subseteq E$ has $m(A)\le l$ by monotonicity. The preceding calculation gives old basic sets approaching $l$ from below. Use finite sequences of board codes as states to meet the countably many demands in order. If $l=0$, use empty lower bounds. The sequence is itself one old board. Its union, taken using the old decoder, is an old event attaining $l$. The same construction for complements gives an upper bound of mass $1-v(K\setminus E)$. For simultaneous countably many events enumerate all pairs of addresses and accuracies. No arbitrary sequence of old events is presumed old. This proves exact inner attainment and explains why a single complementation test settles unique extension in `th:inner`.

## W5. New disjunctions over old supports

An event in the larger model may be a union of a newly chosen sublist of an old ordinal-indexed family. The obvious formula is the disjunction over that index set of the old formulas. The code need not be old, so evaluating it against a generic by an appeal to genericity over the larger choice universe is unjustified.

The key intermediate models are $V_0=V[G\cap C]$, for a ground-small complete algebra, and $Z=L[A,X]$ containing the new index set $X$ and a ground code $A$ for the required data. To see that they can share $H_{\kappa^+}$, first put in $A$ the complete subalgebras generated by all ground $\kappa$-lists of Booleans, their generation records and membership tables. The original model contains the full extension's subsets of $\kappa$ by short closure. Agreement on the boards gives the same subsets of $\kappa$ on the other side. Since $Z$ has Choice, and no ordinal $\delta=(\kappa^+)^V$ injects into $T$ in the extension with the same boards, its continuum is $\kappa$. Take the ground table of a code enumerating its reals. For that generated algebra $C$, every real of $Z$ belongs to $V_0$, and the records put all subsets of $\kappa$ from $V_0$ in $Z$. To check the reverse, interleave a table for an arbitrary $y\subseteq\kappa$ of $Z$ with the selected table. Passing to the larger generated algebra adds no real over $V_0$. An atomless probability algebra on any positive piece has successive finite partitions of vanishing mesh. Their branch through the generic is new. Thus the intermediate generic has to choose an atom and $y$ is old over $V_0$ after all.

The set of Boolean values of any disjunction from $Z$, at any one small description, belongs to this common hereditary structure. Genericity over $V_0$ suffices to hit a summand. Existential projection is subtler. Even when its coefficient is met in the smaller algebra it need not immediately supply the desired witness in a chosen larger node.

To make the witness true, take the actual old node $F_D(P)$ supporting the tuple, enclosing the conditioning algebra and all recoding data. For a representative $a$ of the proposed larger Boolean, project by
\[
              a^*=\bigvee_{\pi\in\Gamma_{D,P}}\pi(a).
\]
Strong support puts $a^*$ in the old node. Any upper bound there is fixed, so $a^*$ is the least one. After passing to the quotient it still is the least upper bound. Indeed the group fixes the conditioning algebra, so all translates remain below any bounding element of the small quotient. Membership of $a^*$ in the original generic yields a translate of $a$ in it. Change to the inverse translate of the generic. The symmetric model, parameters, and original tuple have not changed. Induction over the new formula, simultaneously for these generics, therefore produces the desired witness. This explains the orbit step of [stability.tex](stability.tex). It also explains why preservation of the lower sorts alone was not asserted to imply upward transfer.

## W6. Recovering a model and the role of a board parameter

For any family of support codes $d_i$, the recipes $\pi d_i\mapsto\pi Y_i$ give functions because equality on a Boolean piece forces agreement of the supported values there. Simply coding orbit membership would leave the evaluation of arbitrary-rank names unavailable in the inner model. Instead take a list closed under subnames and use three predicates. They describe the domain, equality of outputs, and membership between outputs. Quotient by the second predicate and collapse the third. The whole range in the ambient model is transitive, which supplies well-foundedness even if the inner model cannot construct the functions directly. All these predicates are invariant with ground infinitary codes and their quantifiers reduce to the common real and board domains. This is how the construction for a constructible ground in the original definability draft extends to arbitrary ground parameters.

The hereditary case behaves differently. The whole group has trivial fixed Boolean algebra. For a subgroup with a specified closed support $D,P$, allowing the usual spares in $P$, the fixed algebra is exactly $C=F_D(P)$. One containment follows by induction on terms. For the other use strong support on a scalar. Then move all countably many extra positions to disjoint ones and take conditional expectations over $C$. Equality of the two resulting events and conditional independence give $p=p^2$ for the conditional probability. The event is therefore in $C$.

Now use rank induction on a set $x$ hereditarily definable with a fixed board parameter $z$ supported there. A ground set of bounded-rank $C$-names already covers the elements of $x$. The Boolean test that a given such name belongs to the unique object defined by the chosen formula lies in $C$, by invariance. These tests together make a $C$-name for $x$. Conversely when $z$ records the full support, one may evaluate a ground list of terms from it to recover the generic on $C$. This recovers the entire $C$-extension by definitions from $z$ and ground parameters. It does not put the board itself in the extension. Its members as a set of reals need not all be hereditarily definable with this parameter.

</details>
