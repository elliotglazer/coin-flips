# Finite-change mass transport in the real classifier model

**Abstract.** In the symmetric model of *Autonomous completeness and real classifiers* we prove invariance of the full matrix law under a real-indexed family of marginal-preserving row involutions. Consequently simultaneous block involutions preserve the measure for partitions with arbitrary block sizes. Counting finite displacements in both directions then gives finite-change mass transport in the same model as the continuum partition principle.

## 1. Statement and notation

Use the model of *Autonomous completeness and real classifiers*, second draft, abbreviated ACQ. We use its free probability algebras, symmetry extension theorem and frequency measure. Write \(T=2^\omega\) and \(X=2^T\). Via interleaving pairs of reals, regard a field as a matrix \(G\) with entries \(G(v,x)\), for \(v,x\in T\). Write \(G_v\) for its row at \(v\). The probability \(\mu\) and the following assertions concern the full internal power set.

**Theorem.** The measure constructed in ACQ satisfies both assertions below.

1. If \((h_v:v\in T)\) is an internal family of involutions of \(X\) preserving \(\mu\), the simultaneous operation \(G_v\mapsto h_v(G_v)\) preserves the matrix law.
2. Let \(H\) apply simultaneously, on the blocks of any partition of \(T\), an internal family of involutions each preserving its full marginal. For any internal relation \(R\subseteq X^2\) with \(xRy\) implying \(y=_{\rm fin}H(x)\), we have
\[
       \int_X \#\{y:xRy\}\,d\mu(x)
       =\int_X \#\{x:xRy\}\,d\mu(y).
\]
Here finite difference means disagreement on only finitely many inputs, and the count of an infinite set is \(+\infty\).

The restricted graph of \(H\) already requires invariance of \(\mu\) under \(H\). Conversely, once that invariance is known, changing the source by \(H\) reduces the counting assertion to \(H=\mathrm{id}\). In §§2–7 we establish the row assertion and this invariance. Section 8 gives the independent counting argument.

**The problem with reading rows one by one.** A random row label can itself have been constructed from earlier rows. The model need not have a well-order of the rows. Also, the completion of the union of earlier histories need not be closed under evaluation of the background classifiers on the reals of that union. We use two orders of service. One reads a matrix as an ordinary random field. The other assigns each row to a layer, with its label known before any field in that layer is served. We give a separate argument at countable limits of layers.

## 2. Free experiments and the trace of one field

Calculations with probability algebras and names are in the choice ground. Write \(m\) for forcing probability. Fix a small closed set \(D\) of background tags and a small set \(P\) of raw positions supporting the given family, including the declared parameters of \(D\). We may include the support of a test event and an arbitrary condition. Let \(A\) be the original raw array of width \(\lambda\). Write
\[
                  C(I;Z)=F_{D\cup I}(A\sqcup Z)
\]
for the free experiment with a ground set \(I\) of additional ordinary fields and extra raw bits \(Z\). Omit \(Z\) when empty. The new fields have empty memories and no dependents among the background tags. We may use up to \(\lambda\) new fields and \(\lambda\) extra positions. An ordinary field has a different tag for each index in \(I\), and takes one bit at every real argument. All isomorphisms in the proof preserve probability.

ACQ Lemmas 1–4 give the following facts. Every Boolean has a countable well-founded term in the raw bits and the functions. Every real name is a sequence of these terms. Forgetting other tags retains their actual response tapes as raw positions. Complete histories for the retained functions give free experiments over their physical raw arrays. An invariant table over a small diagram and \(P\) restricts to these histories, and is transported by isomorphisms preserving the indicated graphs and parameters. This includes arbitrary arguments in a history and partial equality on Boolean pieces. A map preserving a graph sends evaluations at \(x\) to evaluations at the transported argument.

For a fresh sample \(Y\), and another fresh sample \(G\) read as a matrix, define the two tables
\[
        K_Y(v,x)=h_v(Y)(x),\qquad
        L_G(v,x)=h_v(G_v)(x)
\]
by their Boolean values. By ACQ Lemma 7 they have strong support over \(D,Y,P\) and \(D,G,P\), respectively. Thus we may read them on the corresponding small nodes, or in any larger free presentation by forgetting. For instance \(K_i(v,x)\) denotes the first table on an ordinary tag \(g_i\) and is natural under renaming the tag by ACQ Lemma 8. The label \(v\) is an argument of the table. It need not have a term using only \(D\).

These facts apply to \(C(I;Z)\) without treating \(I\) as an internal list of samples. At \(Z=\varnothing\), identify the indices in the ground with distinct distinguished samples outside \(D\). The resulting node is in the ambient algebra. Indeed keep the indicated ordinary tags and \(D\) and forget the others. Each retained service still sees its physical history, with all forgotten slots counted as raw. The raw inclusion from the original array is canonical, also with this many additional ordinary tags. To see this one can restrict to the terms on each small subfamily, which already determine the embedding. Extra raw positions can be accommodated by a bijection of \(A\sqcup Z\) onto \(A\) fixing \(P\). Restrictions to shared smaller arrays of the tables just described are independent of this bijection. All references to the family \(h_v\) on external diagrams are readings of the specified tables.

**Lemma 1 (a single field).** Let \(i\in I\), let \(v\) be a real name on \(C(I\setminus\{i\};Z)\), and write \(g_i\) for the ordinary field at \(i\). On \(C(I;Z)\) there is an involution \(s_i\) fixing the raw positions, the background graphs and all other ordinary graphs, with
\[
                         s_i g_i=K_i(v,\cdot).
\]
It fixes \(v\). The equality specifies the image of the whole graph.

**Proof.** By raw renaming work on the original array. For any event \(E\) supported by \(D\), a small set of other tags in \(I\), and small raw parameters, put \(c_E=\|g_i\in E\|\). This belongs to the indicated node by strong support for the scalar Boolean, using a constant real-argument table if necessary. Every Boolean in the node has such a presentation. In a term replace \(g_i\) by a variable and use the remaining functions and raw bits as parameters. Recursion through the countable term gives an internal event. The same substitution in a sequence of terms gives real-valued functions.

Send \(c_E\) to \(c_{h_v^{-1}E}\). The name \(v\) has a small term support avoiding \(g_i\). By ACQ §9,
\[
            m(c_E)=\mathbb E_m\mu(E)
                 =\mathbb E_m\mu(h_v^{-1}E)=m(c_{h_v^{-1}E}).
\]
Apply this equality to symmetric differences to see that the prescription is well defined. It respects Boolean operations and is involutive, hence is a probability automorphism. To check the graph formulas write an argument as \(a(g_i)\) by term substitution. Then \(s_i\) sends its bits to those of \(a(h_v(g_i))\). Evaluating \(g_i\) there by the same substitution gives the formula for its graph, and applying the argument to background and other graphs proves their preservation. \(\square\)

**Lifting criterion.** Suppose an automorphism of \(C(\{G\})\) fixes \(D\) and the raw bits and sends \(G\) to the matrix \(L_G\), with the same formula for the inverse. By ACQ Lemma 5 it extends to the full forcing algebra, keeping the other distinguished samples fixed. The image and inverse formulas have the required supports by the preceding table calculation. The extension belongs to the group of ACQ §7 and fixes the test event and condition supported by \(D,P\). Thus for each such condition \(p\) and event \(E\) the expectations of the two mass names against \({\bf1}_p\) agree, by the frequency formula. Indeed the trace of \(G\in E\) on \(p\) goes to the trace of \(L_G\in E\) there. We can enlarge the support and choose \(G\) fresh separately for each \(p\). This suffices for equality of the internal probabilities. The large intermediate families of automorphisms constructed below need never belong to the symmetric group.

## 3. Closing an experiment under more requests

We record the schedule details needed at limits. A service of an ordinary tag gives independent fair responses at all real arguments in the preceding history that have not yet been served for that tag. The assigned domain is the union of the named real sets at its previous cuts. A background classifier remembers every class represented at such a cut.

**Sparse services.** For ordinary tags with no dependents, we may use any deterministic cofinal sets of service cuts at a horizon of uncountable cofinality. The background uses the periods of ACQ Lemma 3, with cofinal service at the horizon. In the two-dimensional comparison take the Cartesian product of each ordinary tag's two sets of cuts. This is still closed under coordinatewise minimum. Its own memory is empty. In the background services the tapes of that tag are extra raw positions at their actual cells. The fresh bank size argument uses the same countable-position test on earlier comparable rectangles. For the strip argument, each real of the strip is captured at a cut of the other axis by cofinality. These are all uses of the service periods of the independent ordinary tags in that proof. Hence the term law agrees with the ordinary law. This argument identifies a prefix complete for a specified group of functions by counting all other response tapes as extra raw. It gives the canonical raw inclusion for nested complete prefixes.

We will use intervals serving a chosen set of ordinary tags synchronously, with no other ordinary tags served in the interval except those explicitly retained as background. The end is a complete cut for the tags served cofinally and for the background. To arrange the intervals take a regular length above all background periods and use ordinal sums of that length. The new ordinary tags can be served at all cuts of a fixed cofinal sequence in the interval. To cycle through at most \(\lambda\) groups of tags, repeat their ground well-order for a regular number of cycles larger than all background periods and at most \(\lambda\). The horizon has cardinality at most \(\lambda\). Background-only intervals may be inserted at the beginning and after limits.

**Pure continuation.** Suppose a probability isomorphism on a history transports the assigned background graphs, fixes their raw parameters and preserves their old request domains. Suppose on a synchronized group of ordinary tags it carries the assigned bits by pure argument transport with a permutation of the indices decided on that history. Here a permutation on the target side is allowed, specified by a name for a permutation of a ground set. We assume a common named assigned real domain in the group, carried onto itself. The map continues through an interval of just these services and background services. Match each fresh ordinary response by the given permutation at the transported argument. At a background service the map on the preceding history preserves the complete memory graphs and their parameters. ACQ Lemma 1 after forgetting identifies the comparison table. A class met the old domain exactly when its image meets the transported old domain. Thus the remaining class requests also match. Conditional product reindexing gives an isomorphism, with an inverse by reversing the request bijection. Limits within the interval use metric completion.

After a limit of complete endpoints the old background domain is the union of their named real sets. Even if the completed union algebra has new reals, an isomorphism preserving each endpoint still preserves this old domain. For classifiers the old requests are precisely classes meeting that union. The first new service of each tag has complete lower memory by its period. Thus pure continuation works at this limit, without assuming that the metric union was closed under the background functions. When completing the background alone no other tag has to be transported on new arguments.

## 4. One layer of ordinary tags

**Lemma 2 (a fixed family).** Let \(Q,I\) be disjoint ground index sets of size at most \(\lambda\). Suppose \(v_i\) for \(i\in I\) are real names on \(C(Q;Z)\). There is an involution \(S\) of \(C(Q\cup I;Z)\) fixing the raw bits and the graphs of \(D,Q\), and satisfying
\[
                        S g_i=K_i(v_i,\cdot)
                               \qquad (i\in I).
\]

**Proof.** Apply Lemma 1 separately to obtain \(s_i\) acting on the entire combined algebra. The construction below needs invariance of the endpoint histories under the individual \(s_i\). The maps under construction on intermediate histories need only be isomorphisms.

Treat \(Q\) as additional background, using a common periodic schedule for its independent ordinary tags. Complete \(D,Q\) before the first \(I\)-service. Start with the identity there. Use the intervals of §3, serving one \(i\in I\) at a time and cycling cofinally. Maintain an automorphism \(\theta\) of the current endpoint algebra \(B_0\) which fixes the raw bits, transports the background purely and acts on the assigned part of each \(g_j\) by the specified output rule at the transported argument. The endpoint histories are preserved by the individual \(s_j\). The old ordinary domains at an endpoint are the named reals of the last complete endpoint for each tag, or unions of such sets if the previous services have no last interval. A tag never yet served has empty assigned domain.

Consider an interval for \(i\) with completed algebra \(B_1\). This algebra is generated from \(B_0\) by the background functions and \(g_i\) on arguments successively available in the interval. Conversely these functions are complete on \(T_{B_1}\). Forgetting all tags except \(D,g_i\) gives a free presentation of \(B_1\) inside the corresponding presentation of the full algebra. In particular, for any \(B_1\)-real \(x\),
\[
                         K_i(v_i,x)\in B_1 .
\]
Here the notation denotes a Boolean value. This uses locality for a table on two real arguments and the presence of \(v_i\) in \(B_0\). It makes no assumption on how many entries of the list have a common small support.

Every \(s_j\) carries \(B_1\) onto itself. For \(j\ne i\) use induction from \(B_0\) through the generating queries, which it transports purely. For \(j=i\) use the same induction with the displayed locality and apply it also to the inverse. Each preserves the updated domains since the domain for \(i\) is now \(T_{B_1}\), and other \(I\)-domains have not changed.

On \(B_0\) put \(\eta=s_i^{-1}\theta\). This is pure on the background and on the assigned \(g_i\)-queries, since their images under \(\theta\) use exactly the rule for \(s_i\), with the argument transported by \(\theta\). It preserves the total earlier assigned domains. Use §3 to continue it purely on the interval to \(\eta'\). The map \(s_i\eta'\) on \(B_1\) extends \(\theta\) and gives the required output on all the new \(g_i\)-queries. The other ordinary identities on their old domains are unchanged.

Take the compatible maps and inverses at limits and reclose the background as in §3. The \(s_j\) preserve these closures since they fix the background functions. The terminal cofinality gives the full graph identities. The constructed map is involutive. For each \(i\), \(s_i^{-1}S\) preserves \(g_i,D\), all raw bits and \(v_i\). It preserves the table evaluation \(K_i(v_i,\cdot)\) by naturality. Thus \(S\) takes this output graph back to \(g_i\), and generation by terms finishes the proof. \(\square\)

## 5. Two presentations of the same matrix

**Lemma 3 (row labels).** There are disjoint ground sets \(I_\alpha\), \(\alpha<\omega_1\), with union \(I\) of size at most \(\lambda\), and an isomorphism
\[
                       C(\{G\})\simeq C(I)
\]
fixing the raw inputs and the background graphs. Put \(C_\alpha=C(\bigcup_{\ell<\alpha} I_\ell)\). For \(i\in I_\alpha\) there are real names \(v_i\) in \(C_\alpha\) enumerating without repetition
\[
          V_\alpha=T_{C_\alpha}\setminus
                          \bigcup_{\ell<\alpha}T_{C_\ell}.
\]
Together they enumerate the whole named real set of the final algebra. The matrix in the second presentation has \(G_{v_i}=g_i\) as full graphs. In the first presentation each \(v_i\) has a specified first horizontal request cut.

**Proof.** Work with a rectangle of both horizons \(\lambda\). Put all original raw inputs in its first cell. Give \(D\) its usual periods in both directions. On the first axis use the matrix cuts \(r_\xi=\chi(\xi+1)\), \(\xi<\lambda\), for a regular \(\chi\) above the background periods. On the second axis choose strictly increasing uncountable regular cardinals \(s_\alpha<\lambda\), \(\alpha<\omega_1\), above these periods. There is room by the choice of \(\rho,\lambda\) in ACQ. Write \(B_{\xi,\alpha}\) for the lower rectangle through \((r_\xi,s_\alpha)\).

At each such pair form the named set
\[
   \Delta_{\xi,\alpha}
       =T_{B_{\xi,\alpha}}\setminus
          \bigcup_{(\eta,\beta)<(\xi,\alpha)} T_{B_{\eta,\beta}},
\]
where the order in the union means weakly smaller in each coordinate and strictly smaller in at least one. Its cardinality is deterministically zero or \(\lambda\). Indeed the history already has \(\lambda\) initial positions. Either every countable subset of its positions belongs to an earlier comparable rectangle, or a witnessing countable subset gives a real outside all those rectangles. For the latter assertion interleave a diffuse stream from each cell met by that subset. Every earlier rectangle misses a stream. Pair the resulting real with every current real, as in ACQ Lemma 3. At the first pair use all current reals.

Enumerate this difference without repetitions by a ground set \(I_{\xi,\alpha}\) of the indicated size, using only the request history. For each index \(i\) start an ordinary field \(g_i\) at that pair with label \(v_i\) given by the enumeration. Give it all horizontal cuts from \(r_\xi\) on, and all vertical successor multiples of \(s_\alpha\), beginning with \(s_\alpha\). Set \(I_\alpha=\bigcup_\xi I_{\xi,\alpha}\). This recursion does not first need the list of fields. Use the coordinatewise order of cells. Known physical position sets determine the sizes of the lists and the sizes of response banks, with all nonempty banks infinite. Earlier requests to be subtracted are decided in the current request rectangle, even if their response cells lie outside it. Thus the resulting calendar of ordinary tags is a ground calendar as in §3. The labels affect how we read the matrix, and never change a tag's own requests.

In the vertical reading the strip through \(s_\alpha\) is \(C_\alpha\). All earlier layers and \(D\) have cofinal services below that cut, and no later or current layer has answered there. Although the milestones \(s_\alpha\) need not be cofinal in \(\lambda\), each final real has a countable term involving a bounded set of layers below \(\omega_1\). It therefore belongs to some \(C_\alpha\). The horizontal strips through \(r_\xi\) cover all reals by countable support.

For any two physical rectangles, including strips, the named sets of reals intersect in the named set of reals of their meet. Indeed the two products of tapes are conditionally independent over their common positions. On any equality part of two real names there is a common name from the intersection, piecewise, by the equality case of ACQ Lemma 2 with empty memory. It follows that the least horizontal and least vertical occurrences of a real give a simultaneous occurrence in their rectangle. Conversely a real first recorded in \(\Delta_{\xi,\alpha}\) can be in no earlier strip on either axis. These are Boolean assertions. In particular they also compare names whose occurrences were initially incomparable. This proves the asserted enumerations and first occurrences.

Read by horizontal strips. At \(r_\xi\) each newly appearing row answers all currently available column arguments. Each older row answers exactly the newly available column arguments. An address is available exactly when its two coordinates are. The correspondence
\[
                   (i,x)\longleftrightarrow(v_i,x)
\]
is thus a bijection of the fresh response requests with the fresh matrix requests. It is decided in the preceding horizontal history, which contains the rectangles defining all the labels being used. Vertical subscripts for the responses are determined there as in the strip proof of ACQ Lemma 3. All these bits are fresh jointly with any background banks in the new strip. The background sees the same histories with the ordinary tapes forgotten into raw positions. The correspondence exhausts each ordinary bank and can be inverted from the prior history. Induction through the strips therefore gives the isomorphism of the whole algebras, including the claimed first occurrences. \(\square\)

**Lemma 4 (reading the transformed row).** In the isomorphism of Lemma 3 one has
\[
                        L_G(v_i,x)=K_i(v_i,x)
\]
for all real arguments \(x\).

**Proof.** The field identity from Lemma 3 alone concerns ordinary bits. To compare the tables, fix \(i\) and work initially with \(D,G\) in the horizontal presentation. Let \(r_\xi\) be the first cut of \(v_i\). Add a fresh ordinary tag \(g\), starting it at \(r_\xi\) and serving it at all later matrix cuts. The prefix through \(r_\xi\) is unchanged. Exchange \(g(x)\) with \(G(v_i,x)\) for every \(x\). At \(r_\xi\) all these bits are fresh, since the first coordinate \(v_i\) was unavailable at any earlier matrix cut. At later cuts the new arguments \(x\) are the same on both sides of this exchange. The construction of ACQ Lemma 8 thus applies with this rectangular addressing. It fixes \(v_i\), transports every background graph, and lifts by ACQ Lemma 5 since the formulas only use the extra scalar \(v_i\) with a small term support. Denote the group element by \(\gamma\).

In the joint presentation put \(W=G_{v_i}\). The transported table \(\gamma K_g\) is
\[
                         K'(v,x)=h_v(W)(x)
\]
because \(\gamma\) fixes the family. At \(v=v_i\) this is \(L_G(v_i,x)\). Both \(\gamma\) and its inverse preserve the joint \(D,G,g\) node, since the swap formulas use only those graphs and the scalar \(v_i\) in that node. Inside it, after forgetting \(G\), ACQ Lemma 1 gives invariance of \(K_g\) under every local isomorphism preserving \(D,g,P\). Conjugating inside this node gives invariance of \(K'\) under every local isomorphism preserving \(D,W,P\). Its restriction to the node generated by \(D,W\) and the original raw array is the transport of the canonical one-field reading of \(K_g\).

To identify the inclusion of the matrix node for this restriction, present the same joint algebra a second way. Delay \(g\) until after a complete cut for \(D,G\) strictly above \(r_\xi\), of cofinality above their periods and below \(\lambda\). Keep the original matrix schedule and the original prefix through \(r_\xi\). The name \(v_i\) on that prefix is unchanged under identification by terms. Split off \(W\) as an ordinary field beginning at \(r_\xi\). Reclassify the complementary matrix tapes and the \(g\)-tapes as raw positions released at their actual times. This is a free \(D,W\) presentation. At each cut the split is a history-decided allocation of independent bits. The row has precisely the fresh requests specified above. A nonempty complementary matrix batch has size \(\lambda\). At the first matrix cut there are already \(\lambda\) rows, and subsequently a new real as column can be paired with all old rows other than the one separated out. Before the split the whole matrix batch is complementary.

In this presentation the complete \(D,G\) prefix is consequently a raw subarray for \(D,W\). ACQ Lemma 1 restricts \(K'\) to it, uniquely determined there by its canonical one-field reading. In the separate-tag presentation of Lemma 3 forget all ordinary fields except \(g_i\). This gives another full-width \(D\)-plus-one-field presentation. The strip identification preserves \(D,P\) and carries \(W\) to \(g_i\) on the whole real domain. Naturality between the two presentations identifies the restricted \(K'\) with \(K_i\), since the canonical one-field readings agree by renaming. Evaluation at \(v_i\) proves the assertion. \(\square\)

## 6. Assembling the layers

**Lemma 5 (the row operation).** On \(C(\{G\})\) there is an involution fixing every raw bit and preserving every background graph which takes \(G\) to \(L_G\).

**Proof.** Use the notation of Lemma 3 and put
\[
               C_\alpha(Z)=C\Bigl(\bigcup_{\ell<\alpha} I_\ell;Z\Bigr).
\]
In these enlargements keep the labels of the original \(C_\ell\), including the original ground sets of indices. They need not enumerate all reals of the enlarged histories.

We construct onto probability isomorphisms \(\theta_\alpha(Z)\) of \(C_\alpha(Z)\), fixing raw bits and preserving \(D\) as graphs. They will agree along raw inclusions and restrict to the earlier maps on \(C_\beta(Z)\) for \(\beta<\alpha\). At stage zero take the identity. Once the lower map on \(C_\ell\) is constructed, it preserves \(V_\ell\) because it preserves all earlier prefixes. The two enumerations of \(V_\ell\) give a permutation name \(\pi_\ell\) of \(I_\ell\) in \(C_\ell\) by
\[
                  \theta_\ell(\varnothing)v_i=v_{\pi_\ell(i)}.
\]
For fixed \(i\) the value of \(\pi_\ell(i)\) is a countable mixture of ground indices by the countable chain condition. Our prescription at any later stage, writing \(\theta\) for its map, is
\[
             \theta v_i=v_{\pi_\ell(i)},\qquad
             \theta g_i=K_{\pi_\ell(i)}(v_{\pi_\ell(i)},\cdot)
                   \quad(i\in I_\ell).
\]
The index on the right is a name on the target side.

**Successor.** First extend the old map by taking \(g_i\) to \(g_{\pi_\ell(i)}\) on the new layer. Serve the new layer synchronously above a complete cut for all earlier layers and \(D\), with these old tags served cofinally below each new-layer service cut. For instance give all old ordinary tags a common period, and give the new layer a larger period above the background periods as well.

Forgetting the new layer, the history of each of its service cuts is a complete old experiment with the previously used layer slots \(Z'\) added to the raw inputs. Use \(\theta_\ell(Z\sqcup Z')\). It preserves all preceding complete service histories by raw coherence, hence their union of assigned domains. Match the new requests by transport of arguments and by the already available target permutation \(\pi_\ell\). Choose the target enumeration so that corresponding requests have the same physical ordinals. The old map at the next cut fixes these slots as additional raw positions. This choice is made before sampling the bank. The target presentation with this enumeration is identified with the usual one by its terms. The cofinal construction gives the required pure permutation on the new graphs.

Let \(S_\ell\) be Lemma 2 for this layer, with all other ordinary tags in the present node taken as background. It fixes \(C_\ell(Z)\) pointwise, so it fixes the labels and the deciding pieces of the index names. Postcomposing by \(S_\ell\) gives the prescribed output and leaves the old map unchanged. These constructions commute with raw inclusion. To compare two nested arrays, first realize the smaller one at a complete cut before releasing the extra bits. After forgetting to \(D,g_i\), that cut is a raw subarray. Thus each output table restricts by ACQ Lemma 1, and the label and permutation pieces retain their original embeddings. Induction on generating terms now gives the same restriction even if the calendars proving existence differ.

**Limit.** Fix a limit \(\delta\leq\omega_1\). Use a presentation of \(C_\delta(Z)\) with each earlier \(C_\beta(Z)\) a complete prefix before the first services of layer \(\beta\). For example start each layer at its increasing regular milestone as in the vertical reading of Lemma 3, serving all its tags synchronously. At the supremum of these starts take the metric completion \(B_*\) of the earlier prefixes with their compatible maps and inverses. At countable cofinality a real of \(B_*\) can still require new responses.

For each \(\ell<\delta\) apply Lemma 2 on the whole \(C_\delta(Z)\) with all other ordinary layers in the background, obtaining \(S_\ell\). Each \(S_\ell\) preserves every prefix. For \(\beta\leq\ell\) it fixes \(C_\beta(Z)\) pointwise. For \(\beta>\ell\) the prefix is complete for \(D,g_i\), \(i\in I_\ell\), after forgetting, and \(v_i\) is present there. Thus \(K_i(v_i,x)\) belongs to this prefix for every real argument there. Induction on terms and the same argument for the inverse prove preservation. In particular all \(S_\ell\) preserve \(B_*\).

Continue the calendar after this initial segment using the intervals of §3. First close \(B_*\) under \(D\) alone by pure continuation. Each old background domain is the union of the earlier complete domains. Class requests are tested by having some old representative. The extension and the \(S_\ell\) preserve these records. The latter maps preserve the resulting completed endpoint because they transport \(D\) purely.

From a background-complete endpoint \(B_0\), serve \(D\) and one entire layer \(\ell\), synchronously within that layer, to a new complete endpoint \(B_1\). No other layer is served. The old assigned domains for layer \(\ell\) coincide, by synchronization. Their new common domain is \(T_{B_1}\). Every \(S_k\) preserves \(B_1\). For \(k\ne\ell\) this follows by generation from \(B_0\) and purity on these new queries. For \(k=\ell\), forget down to \(D,g_i\) for each \(i\in I_\ell\). The label \(v_i\) belongs to the earlier algebra \(B_*\), so both that label and each real argument of \(B_1\) are available in this complete history, so the output table is local there. Induct on the generating queries and use the inverse for equality. These arguments require preservation only of the endpoints.

If \(\theta\) is the current map of \(B_0\), put \(\eta=S_\ell^{-1}\theta\) there. It transports \(D\) purely and sends the assigned part of \(g_i\) to that of \(g_{\pi_\ell(i)}\) by pure argument transport, since \(S_\ell\) fixes \(C_\ell\). Continue \(\eta\) by §3 using this same target-side permutation at each new service, and call the result \(\eta'\). Then \(S_\ell\eta'\) on \(B_1\) extends \(\theta\) and gives the desired output on all newly answered queries. No other ordinary layer has enlarged its domain. All earlier records are preserved. No commutation of the \(S_k\) is required.

Cycle cofinally through the layers, taking the metric union and closing under \(D\) after each outer limit. At each such limit the old domain of a layer is the union of the complete domains at its earlier service endpoints. The same continuation therefore applies again. A horizon of cofinality \(\lambda\) gives complete graphs for every layer. The term argument from the successor step proves coherence over the raw inputs. This proves the asserted construction at limits.

**The square of the map.** Work at a completed stage \(\alpha\). Write \(\theta=\theta_\alpha(Z)\). For \(i\in I_\ell\), \(\ell<\alpha\), take \(S_\ell\) on this entire node as above and put \(\eta=S_\ell^{-1}\theta\). Then \(\eta g_i=g_{\pi_\ell(i)}\). To check transport of the table itself, set \(d_j=\|\pi_\ell(i)=j\|\). Mix on the nonzero \(d_j\) the ground tag transpositions of \(i,j\). Each transposition fixes the lower node \(C_\ell\) pointwise, hence fixes every deciding piece. The mixture is an involution \(\tau\) taking \(g_{\pi_\ell(i)}\) to \(g_i\).

Now \(\tau\eta\) preserves \(D,g_i,P\). Naturality of \(K_i\) in the presentation forgotten to these functions, followed by undoing \(\tau\) by tag renaming on each piece, gives
\[
       \eta\bigl(K_i(v_i,\cdot)\bigr)
           =K_{\pi_\ell(i)}(\theta v_i,\cdot)
           =S_\ell g_{\pi_\ell(i)}.
\]
Here \(\eta v_i=\theta v_i\) because \(S_\ell\) fixes the lower node. It follows that \(\theta\bigl(K_i(v_i,\cdot)\bigr)=g_{\pi_\ell(i)}\). Induct up the layers. At a limit of this induction the whole-graph identities for the preceding layers imply pointwise identity of the square on the entire lower node by induction on terms. This includes mixed real names absent from every shorter prefix. If the square fixes the lower node then \(\theta^2v_i=v_i\). On the transported piece \(\theta d_j\) the second application sends the output for \(j\) to \(g_{\pi_\ell(j)}\), whose label there is \(\theta v_j=\theta^2v_i=v_i\). Uniqueness of the owner gives \(\theta^2g_i=g_i\). Generation by terms proves the square is the identity on the entire node.

Finally use \(\alpha=\omega_1\) and \(Z=\varnothing\). All real names are covered by the labels. The graph prescriptions and Lemma 4 give \(\theta G=L_G\). This proves Lemma 5. \(\square\)

Apply the lifting criterion of §2 to this last map. The extensions over additional raw positions in **ACQ Lemma 5** are now obtained by conjugating the completed matrix map by raw renamings over \(P\). The full supported \(L_G\) formula and its inverse give their coherence. The intermediate constructions which kept a fixed list of labels on enlarged arrays have served their purpose. This proves the first assertion of the theorem.

## 7. From rows to arbitrary blocks

Work in the symmetric model. Let \(q:T\to T\) classify the given partition, using CPP. Write \(P_v=q^{-1}\{v\}\). Extend the involution on \(2^{P_v}\) to \(h_v\) on \(X\) by leaving all coordinates outside \(P_v\) unchanged. Use the identity for unused labels.

Each \(h_v\) preserves \(\mu\). Indeed take two fields with the doubled law and exchange their restrictions to \(P_v\). This is a coordinate permutation of the doubled cube. Consequently a single field has the law obtained by using the first field on \(P_v\) and the second on its complement. For an arbitrary test event, fix the second field and integrate over the first. The inner probability depends on the first field only via its marginal on \(P_v\), which the block involution preserves. The two-order section identity of ACQ §9 gives the assertion on the full power set.

For a matrix \(G\) put \(Y(x)=G(q(x),x)\). This field has law \(\mu\). Indeed pair the matrix with another field of law \(\mu\) using the doubled law, and interchange each designated matrix site \((q(x),x)\) with the corresponding field site \(x\). This is again a permutation of the doubled coordinate set. The row operation of Lemma 5 sends the designated field to \(H(Y)\), since \(Y\) agrees with \(G_v\) throughout \(P_v\). The first assertion of the theorem gives
\[
                               H_*\mu=\mu.
\]
No choice of a point in each block has been used.

## 8. Counting finite edits

We prove the transport identity first for relations \(R\) with \(xRy\) implying \(x=_{\rm fin}y\). Individual coordinate flips preserve the law. A separate argument is needed for a finite set of flipped addresses depending on the sample.

**Localization.** Work in the forcing algebra with \(D,P\) supporting the data and \(Y\) fresh. Write \(C=C(\{Y\})\). As in Lemma 1, every \(c\in C\) has a presentation \(c=\|Y\in E_c\|\), with \(E_c\) supported by \(D\) and small original raw parameters. Every real name on \(C\) is similarly \(a(Y)\).

For a supported predicate \(\Phi(Y,t)\) on real codes, its values on \(C\)-arguments and the Boolean \(d=\|\exists t\,\Phi(Y,t)\|\) lie in \(C\) by strong support and restriction, using a constant table for \(d\). In fact \(d\) is the join of the values on \(C\)-arguments. Given any positive \(c\in C\) below \(d\), witness the predicate on a positive part below \(c\). Forget to \(D,Y\) and take a term for the witness. By a raw permutation over \(P\) fixing the positions of a term for \(c\), move all its extra raw positions into the original array. The predicate table is invariant, so a \(C\)-argument succeeds on a positive part below \(c\). This proves the join assertion. It applies in particular to codes for finite lists of displacements.

**Realizing a displacement.** For \(u\) a \(C\)-real, the pieces in \(C\) on which a group element \(\gamma\) satisfies
\[
                           \gamma Y=Y+\mathbf1_{\{u\}}
\]
have join one, where addition is modulo two. We may require that \(\gamma\) fix all original raw bits and the \(D\)-graphs and carry \(C\) onto itself.

Indeed run \(Y\) above \(D\) and split according to the first request cut at which \(u\) has a representative \(w\) in the history. The agreement piece need not be known at the cut. The condition \(b\) that \(w\) was in no earlier request domain is known there and holds on that piece. Start with the identity through the cut and on \(b\) complement just the fresh response at \(w\). Continue by pure transport of the later fresh requests, retaining the complemented old answer. The scalars \(b,w\) remain fixed. The image and inverse formulas are supported tables, using small term supports for these scalars. ACQ Lemma 5 extends the map with the same formula on the full field, as in ACQ Lemma 8.

For a finite list proceed by composition. If \(\sigma\) realizes the preceding edits on a piece, apply the one-address assertion to \(\sigma^{-1}u\) for the next address \(u\). Use \(\sigma\gamma\) on the intersection of the old piece with the \(\sigma\)-image of the new one. This proves the same covering assertion for any coded finite displacement, after deciding its length.

**Partial injections.** Let \(F\) be a supported internal partial injection whose pairs differ finitely. Localize a code for the displacement from \(Y\) to \(F(Y)\) and realize that edit. By the countable chain condition in the ground we obtain pairwise disjoint \(c_n\in C\) covering \(\|Y\in\operatorname{dom}F\|\), and maps \(\gamma_n\) of the preceding kind with \(F(Y)=\gamma_nY\) on \(c_n\). Write \(c_n=\|Y\in E_n\|\) by substitution. Every map fixes \(F\) and all the \(E_n\).

The pieces \(\gamma_n^{-1}c_n\) are below \(\|Y\in\operatorname{ran}F\|\) and are disjoint. On an overlap of two such pieces the two names \(\gamma_i^{-1}Y,\gamma_j^{-1}Y\) are both predecessors of \(Y\). They coincide by injectivity. Their common value would lie in \(E_i\cap E_j\), whereas
\[
             \|\gamma_i^{-1}Y\in E_i\cap E_j\|
                      =\gamma_i^{-1}(c_i\wedge c_j)=0
                       \qquad (i\ne j).
\]
Summing gives the trace inequality from domain to range. Apply the same argument to \(F^{-1}\) for equality.

Include any chosen Boolean condition \(p\) in the support before picking \(Y\), so that all the maps fix \(p\). The same proof gives equality of the traces restricted to \(p\). ACQ §9 identifies them with the expectations against \({\bf1}_p\) of the two mass names. Testing all \(p\) proves internally
\[
                      \mu(\operatorname{dom}F)
                           =\mu(\operatorname{ran}F).
\]
This argument applies to every restriction of \(F\).

**Arbitrary degrees.** Fix an internal relation \(R\) of finite edits. For each positive integer \(k\) localize a real code for \(k\) displacements to distinct neighbors of \(Y\), on the Boolean part where there are that many. Refine the covering pieces in \(C\) to realize all \(k\) edits by group elements. For one edge let \(u\) code the displacement and \(\gamma Y\) be the chosen neighbor on the piece. Take \(a,b\) by term substitution with
\[
                         a(Y)=u,\qquad b(Y)=\gamma^{-1}u .
\]
Write \(\Delta(t)\) for the finite mask coded by \(t\), using the zero mask for an invalid code. Set
\[
                 f(x)=x+\Delta(a(x)),\qquad
                 g(z)=z+\Delta(b(z)).
\]
Restrict \(f\) to the points satisfying \(xRf(x)\) and \(g(f(x))=x\). This gives an internal partial injection capturing the chosen edge on its piece, since \(b(\gamma Y)=u\).

Countably many pieces suffice for all finite thresholds by the countable chain condition and choice in the ground. The corresponding list of partial injections has a common small support avoiding \(Y\), using \(D\) and the union of the original raw parameters in the substitutions. Its union \(R_0\subseteq R\) has the same outgoing degree as \(R\) at \(Y\) with Boolean value one. Hence the degrees agree almost everywhere by the fresh-sample criterion of ACQ §9. This detects infinite degree by all finite thresholds.

Delete edges already listed from each successive partial injection. The resulting graphs are disjoint, so summing the partial-injection identity by monotone convergence gives
\[
       \int\deg^+_R\,d\mu
       =\int\deg^+_{R_0}\,d\mu
       =\int\deg^-_{R_0}\,d\mu
       \leq\int\deg^-_R\,d\mu .
\]
Transposition gives the reverse inequality. Finally replace each pair \((x,y)\) of the general relation by \((H(x),y)\). The new relation is one of finite edits, its incoming degrees are unchanged, and its outgoing degrees are transferred by the measure-preserving bijection of §7. This proves the theorem. \(\square\)

**Corollary (Pasting and robustness).** If \(F:X\to X\) is a bijection with \(F(x)=_{\rm fin}H(x)\) for every \(x\), then \(F_*\mu=\mu\). The finite-difference saturation of every null event is null.

**Proof.** Apply transport to the graph of \(F\) restricted to any event \(U\). Its degrees are the indicators of \(U\) and \(F[U]\). For the second assertion use \(H=\mathrm{id}\). Take all pairs \((x,y)\) with \(x\) in the event and \(x=_{\rm fin}y\). The outgoing integral is zero, even with infinite values on the event. The incoming degree is at least one on its saturation. \(\square\)

**Corollary (well-ordered comparisons).** Let \((H_\xi:\xi<\zeta)\) be a well-ordered family of allowed autonomous products. The same transport identity holds if each pair \(xRy\) satisfies \(y=_{\rm fin} H_\xi(x)\) for some \(\xi<\zeta\) depending on that pair.

**Proof.** Write \(R_\xi\) for the subrelation given by this test at \(\xi\). We first record a feature of the frequency measure. Any ordinal-indexed family of events has a countable subfamily with the same union modulo null sets. Work locally with the length decided and the family supported. For one fresh \(Y\), the Boolean value of membership in the union is the join of the corresponding values at the ground ordinal indices. Take a countable subjoin in the ground. The selected ground list has empty support, so \(Y\) is still fresh for the difference of the two unions. The frequency criterion makes that difference null.

For each \(k\geq 1\), the event of outgoing degree at least \(k\) is the union over finite sets \(a\subseteq\zeta\) of the corresponding events for \(\bigcup_{\xi\in a}R_\xi\). Finite sets of ordinals admit a well-order. Apply the preceding observation to these events and to the incoming thresholds. Use DC to combine the countably many resulting lists. This gives a countable set of indices whose subrelations together have the same outgoing and incoming degrees almost everywhere as \(R\). Enumerate them, discard previously listed pairs from each successive subrelation and apply the theorem to each remainder. Summation proves the claim. \(\square\)

**Companion paper.** *Autonomous completeness and real classifiers*, second draft, especially Lemmas 1–5 and 7–8 and §9. The proof of the present theorem uses the construction and the strong support theorem there. It makes no claim that the abstract axioms of a Fubini measure alone imply transport.
