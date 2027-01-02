# Coding arbitrary plays and transferring all universal classifier consequences

29 December 2026. Work in ZF. Put $T=2^\omega$, $K=\mathcal P(T)$. A board is an element of $K$ and an event is a subset of $K$. Tagging reals codes a finite tuple or a countable sequence of boards by one board. We use the complexity convention of *A universal sentence for the real-classifier model*. The [Collection note](proper-lift-collection-and-arity.md) treats CPP and both forms of Collection. Here we give the coding for the remaining assertion and a uniform strengthening of the transfer.

## 1. No global clock for the game is needed

A player may inspect an arbitrary set of addresses at a round. Decisions depend on the prior history, the play is deterministic, and on every board it stops. A win means leaving continuum many uninspected addresses of a single colour. We may also allow a prediction on a designated subset of uninspected addresses, determined by the final history.

For each $i$ and complete board $x$ give the set $D_i(x)\subseteq T$ of inspected addresses and a total preorder on it in which every nonempty subset has a least element. Two addresses tie if first inspected at the same stage. The domain, relation, and any further terminal declaration are coded by one board. Histories are restrictions to downward closed unions of classes together with the revealed bits. They too are coded by boards. Their validity uses only lower quantifiers. In particular, well-foundedness can be tested on subsets of $T$.

For each fixed $i$, require that whenever two initial histories agree, either both are terminal or the next class is the same set of addresses in each. Include the full history among the initial histories and check equality of terminal declarations. A next class exists at every proper cut by the least element condition. This is still a test over boards. An actual strategy gives these data by deleting repeated queries and omitting rounds that reveal no new bit. In fact from equal compressed histories one can reconstruct the same omitted stretches. At each step of an omitted stretch all replies are already determined by the history. Transfinite induction on the original stages with those common replies gives the same first new batch or the same stop. The comparison at a limit uses the union of the earlier histories.

Conversely at a history take the unique action prescribed by any complete play extending it, stopping on unused histories. There is no choice of such extensions in the definition. Induction on each listed play recovers all its decisions, including the stop. The possible play lengths form a set of ordinals, so if full strategies with a common bound are desired, take their supremum plus one.

Given $I\subseteq K$, code $I$, the orientation of its distinct pairs, and the graph of all play data by one event. Products of finitely many copies of $K$ inject into $K$. All legality tests and the assertion that some board beats every listed strategy use only quantifiers at most over boards. So this is a $\Pi^3_1$ sentence. The same holds with every well-orderable overwrite of the single defeating board and with both colours required to occur continuum many times whenever the unopened set has size continuum. An injection between subsets of $T$ has a graph coded by a board. An almost-sure assertion for the prescribed probability can be included by using the universal verification record and substituting the definition of the good event into the value test, as in §6 of the universal-sentence manuscript.

## 2. A single uniform principle at the same complexity

Write $\mathfrak A_Z=(\omega,T,K;\in,Z)$ with the usual arithmetic and the two incidence relations, and a unary predicate for the event $Z$. Use the following assertion.

For every event $Z$ there are a countable transitive choice ground $P$ satisfying ZFC, a real-classifier symmetric model $D$ obtained from it by the construction under consideration, $Z_0\in D$ an event there, and an elementary embedding
$$
                 \mathfrak A^{D}_{Z_0}\longrightarrow\mathfrak A_Z .
                 \tag{*}
$$
We can also require the range to contain the entries of any specified countable sequence of reals and boards. Throughout, the construction and the list of its ground hypotheses are fixed in the language of set theory, and any required system data are supplied.

**Claim.** This is one $\Pi^3_1$ sentence. It implies every $\Pi^3_1$ sentence true in every indicated countable real-classifier model.

Universally quantify $Z$ and a proposed satisfaction record for $\mathfrak A_Z$. Finite assignments and formula numbers are coded by boards, so the record is one event. Verify the Tarski clauses by lower quantifiers. ZF constructs the unique correct record. For this record ask for countable well-founded extensional codes for the ground, the generic, the evaluated symmetric model, and the event. All of this fits in reals. For instance one can code the entire countable ground and its membership, a subset of its indices for the generic, all evaluations of the symmetric names with an enumerated transitive result, and the distinguished index for $Z_0$. Check evaluation on names by its membership recursion and check that every element of the result is hit. Verify well-foundedness, the countable satisfaction tables, genericity over $P$, and the ground definition of the system on these codes. All these tests use at most boards. The map into the actual sorts is a countable list of images, hence one board. Test the two satisfaction tables on every finite assignment.

For any fixed universal sentence combine its event variables into $Z$. Its matrix holds in the small structure by hypothesis. Elementarity gives it in the target, on the actual predicate $Z$. In particular this covers the prescribed SCFA, even external Collection, and the game assertion, using their respective classifier theorems.

## 3. When the principle is available

The simultaneous-transfer proposition in *The universal sentence in the set capture extension* yields (*) immediately by including $Z$ among the prescribed entries of $V_{\omega+\omega}$ and restricting the elementary embedding to the definable sorts. Here $Z$ is included as an element of the range of the original higher embedding.

A direct sufficient condition for the classifier model $S$ itself is as follows. Work in its full choice forcing extension $U$. Suppose a transitive set-sized ZFC ground containing the construction gives the same reals, boards and events in its symmetric interpretation as $S$, and every countable sequence in $U$ of members of $S$ belongs to $S$. For the first hypothesis a ground inaccessible sufficiently high for all the construction data and symmetric names through events suffices. For the second it suffices to have the usual countable sequence closure in the full extension. Choose a countable elementary hull of a high rank of $U$ including the set ground, system, generic, symmetric interpretation and $Z$. Include each desired parameter in the hull. Its collapse is the required countable data by absoluteness of evaluation of names and elementarity for the indicated set structures. The inverse collapse restricted to the three sorts is elementary with the event predicate. The codes and the list of images belong to $S$ by closure, and truth for the indicated sorts with $Z$ is absolute because their domains agree. This proves (*) in $S$.

The sentence (*) passes from a larger transitive ZF model to a smaller one with exactly the same reals and boards. The larger model has all the smaller model's universal tests and the lower quantifiers are unchanged. In contrast, when a transfer uses only the three particular results, one can conjoin them directly to SCFA and use the classifier over an arbitrary choice ground. This route has no requirement of a countable transitive model of ZFC.

These are results about strengthening or transferring the assertion. A proof from the original SCFA alone would have to obtain the extra conclusions from its specific probability prescription. Neither (*) nor the three additional assertions are included among its explicit tests. In particular, a counterexample for an arbitrary probability with autonomous completeness would still leave open whether the probability in that example is given by the prescribed cuts.
