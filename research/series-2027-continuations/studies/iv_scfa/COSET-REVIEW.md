# Cosets of distinguished samples and the elementary axiom

2 January 2027. Independent review of the [one-list construction](../iv_model/uniqueness/COSET-EXTENSION.md), [arbitrary-list construction](../iv_model/uniqueness/COSET-UNIQUENESS.md) and its [TeX version](../iv_model/uniqueness/coset.tex). My [TeX supplement](coset-obstruction.tex) gives two obstructions to the original elementary axiom. The first was also observed by the construction author and the other reviewer. The second proves the relevant marginal case of [UM21 §3](../ii_laws/after-release/WORD-SAMPLING.md) directly from Part IV.

## 1. Domains

Use the choice ground and notation of [Part IV](../../../../papers/iv-strong-coin-flipping/model.tex) with \(\kappa=(2^{\aleph_0})^V,\delta=(\kappa^+)^V\), full width \(\lambda>\delta\), ordinary extension \(W\), original symmetric model \(M\), \(T=2^\omega\), \(K=2^T\). Write \(x\sim y\) for agreement of boards off a well-orderable set. The ccc preserves the ground cardinals and regularity of \(\delta\) in \(W\).

* One fixed ground list of \(\delta\) cosets gives the extension test under CH. An event supported by this list can see all its members.
* Allowing every ground set of at most \(\delta\) distinguished indices as a list of coset parameters still leaves \(\lambda\) fresh samples over each fixed event. This gives full uniqueness in \(M^+\) over every choice ground.
* The additive frequency law \(\mu^+\) extends the old \(\mu\). The original prescription fails in \(M^+\), and so does the original \(\mathsf{SCFA}(F)\) for all sufficiently strong \(F\). Neither construction establishes uniqueness in the original \(M\), the packed class, or arbitrary models satisfying elementary presentations.

## 2. The strengthened local extension

For cs:match on \(I\cap(J\setminus D)\), at the delayed cut the completed history \(H\) uses at most \(\kappa\) physical bits by term generation. Its real-name list has length at most \(\kappa\). The prescribed automorphism of \(H\) preserves the range \(T_H\) of this list. The list itself is old by short closure, hence this range is well-orderable in \(M\).

The residual type of each affected distinguished tag has empty original memory, no labels and deletion set exactly \(T_H\). A type uses only the range of its deletion list by IV model lines 169–175. The lifted raw map of Lemma a6 over any additional slots preserves that set, so the small matched-diagram step of a5 applies after enlarging the memory to the common residual \(D\). The enlarged common base is closed, small and contained in \(J\). The other functions can have dependencies on old values on \(T_H\) that need not agree. These functions remain on the transported branches using each side's own \(H\) and reconstructed predecessors. Exact supply is invoked over memories containing all of \(J\). Restoration of the original \(D\) uses its closed predecessors only. The new pairing therefore gives equality off \(T_H\) for the extra protected samples. As in a6, all distinguished samples outside \(J\) are fixed exactly. Thus the approximating automorphism of a7 can preserve *every* distinguished sample modulo the old relation.

## 3. Normality and agreement of the lower sorts

Form \(\Gamma_L\) by the old symmetric Boolean test and use \(A(D,P)\cap\Gamma_L\) in the original group \(\Gamma\). Conjugation by \(\sigma\in\Gamma\) needs only the old supports of the exceptional \(\sigma g_i\), of which there are at most \(\kappa\). For other indices in \(L\) the same list works, by equivariance of the old equivalence. Together with the old conjugation of \(D,P\) this proves normality. A union of at most \(\kappa\) sets of list indices still has size at most \(\delta\). This suffices for the original ZF and short-closure proofs. Their maximal antichains are countable, and the ordinary component of the union of supports remains small.

The a7 approximation of each \(\alpha\in A(D,P)\) requires at most \(\kappa\) arguments and one coefficient at a time. By §2 it agrees there with a member fixing all designated cosets. Hence the membership table of a new subset of \(T^\eta\) for \(\eta<\delta\) is invariant under all of \(A(D,P)\). Each argument name is old by short closure. The orbit union produces an old name for the whole table. Thus the models agree on boards and binary real relations. Well-orders of subsets of \(T\) are absolute by the ordinal collapse, so the old and new equivalences agree. CPP and \(h(T)=\Theta=\delta\) persist. A sequence of length \(\delta\) of entire cosets belongs to a higher sort. The argument has no implication of agreement on the power set of \(K\).

## 4. The extended probability

Samples fresh outside \(D\cup L\) retain permutations, splitting, supported masked shifts and permitted block switches. IV a8's construction pairs the other distinguished samples identically. The tables used here are lower by §3. Two or countably many supports can share a fresh list. For equivariance one may also exclude the at most \(\kappa\) distinguished samples moved by a given automorphism. Thus the single-list mean-square argument and separate exchangeability for rectangles of IV a9 still apply. Localizing conditions enter the ordinary component of the support. The key formula for an everywhere-null supported event \(A\) is
\[
 m(\|g_i\in A\|)=\mathbb E_m\mu^+(A)=0,\qquad i\notin D\cup L.
\]
Strict positivity gives avoidance at Boolean value one for each such \(i\). For an old event one may take the empty coset parameter, so the value agrees with \(\mu\).

The autonomous completeness argument uses one more lower table, the real predicate \(v\mapsto\|f\in U_v\|\) with \(f\) now included in the ordinary support. By §3 its strong support permits the original first-request proof, and a second fresh sample can avoid the whole list \(L\). Independently, cs:stream verifies uniqueness without this step. The old covering array in [IV consequences](../../../../papers/iv-strong-coin-flipping/history/preceding/consequences.tex) c:cor:countable still works for every given subset of \(T\) and every sequence of streams by equality of boards and short closure. The countable marginal of a competitor gives the constant empirical answer for each row of that array by pairwise independence and translation invariance. Closure of null sets under ordinal unions allows all rows at once, hence that marginal equals the old \(\tau\).

## 5. Coverage and the use of Ulam

For a hypothetical fair competitor \(\nu\) on \(M^+\), self-commutation excludes a positive well-ordered union of null sets. Normalize on that union and push to the first possible ordinal index. The resulting point-null distribution commutes with itself by applying the original equality to pullbacks intersected with both copies of the conditioning set. The shortest positive initial segment is necessarily of limit length. Restricted there, strict inequality integrates to zero in one order and one in the other. This also proves that countable fair stream marginals vanish on every well-orderable set of reals.

Amplify differing masses by a countable disjoint collection of boards. Pairwise independence follows by a balanced split keeping a full spare in each side and taking the indicated copies within them. The square-length variance bound gives a set \(A\) of \(\nu\)-measure one and \(\mu^+\)-measure zero. Testing that the rows in \(A\) have full stream mass gives an event \(N\) with the same two values by section identities and §4. Changes at well-orderably many sites affect only well-orderably many rows, so \(N\) is saturated for \(\sim\).

Now localize \(N\) by its support \(D,P,L\) and a condition, using empty default outside. Choose a **new** ground list of \(\delta\) distinct sample indices outside \(D\cup L\). For each board \(x\) separately use an old name with ordinary support \(D_x,P_x\) and no list. At every new index outside \(D_x\) the formula in §4 applies to \(N+x\). Thus \(x+g_i\notin N\) for all but a bounded set of the new indices, since the exceptions have size at most \(\kappa\) in the ground. The event of avoidance for each index is internal by saturation and the coset list. It has \(\nu\)-mass zero by translation invariance, so the whole board space has a well-ordered null cover, impossible. In cs:avoid for arbitrary null saturated \(N\), the displayed ordinal bound has countably concentrated distribution under \(\nu\), proving \(\nu(N)=0\) without assuming that mass to be one.

In the original one-list note \(N\) is old. Thus the single list has cofinally many fresh indices, and each avoidance event is old. Under CH the first avoidance index maps to \(\omega_2^V\) and the extension need only assign masses to the preimages of the old ordinal sets under discussion. For a point-null law there on the old domain, each bounded initial segment has zero mass by the injection into \(\omega_1^V\) and Ulam's argument there. Indeed for each fixed \(\xi<\omega_1^V\), the ordinals \(\gamma>\xi\) partition by the values \(l_\gamma(\xi)\in\omega\) of the old injections. One cell must have positive mass. For fixed value, the cells at distinct \(\xi\) are disjoint, so at most countably many have positive mass. This is impossible. For each \(\alpha<\omega_2^V\), the tail above it has mass one, and pushing by \(j_\beta(\alpha)\in\omega_1^V\) must produce a positive singleton for the same reason. For each fixed value at most countably many \(\alpha\) work. The count in \(W\) is now at most \(\omega_1^V\), still a contradiction. Only the indicated old partitions and old pushforward sets matter. This CH argument concerns unrestricted countably additive extensions. The fair-law uniqueness proof on arbitrary grounds instead uses the self-commutation argument above.

## 6. Failure of elementary presentations

The TeX supplement proves \(\tau(g_i\triangle g_j)=1/2\) for each distinct pair by a fresh raw sequence and c:lem:row. Fix a ground list of length \(\delta\). Its coset union \(C\) and complement each meet every old positive event, by old frequencies on two separate fresh sublists inside and outside the given list. The [inner-measure theorem](../../../../papers/iv-strong-coin-flipping/stability.tex) therefore assigns zero to both by the [original prescription](../../../../papers/iv-strong-coin-flipping/history/core02/prescription.tex). The hypotheses of that theorem hold by the [old tail test](../../../../papers/iv-strong-coin-flipping/testing.tex), the new short closure and preservation of boards. Thus \(\Phi\) fails while \(\mu^+(C)=0\), \(\mu^+(K\setminus C)=1\).

Alternatively the old \(\tau\)-measure algebra has no well-ordered list of distinct classes of length \(\Theta\), by co:meet and co:short in the supplement. The argument needs no simultaneous old representatives. Two private copies of an individually selected representative give a common Boolean when evaluated at a fresh raw stream. Separating the shared and private services confines this Boolean to the old small algebra by relative independence. The \(\delta\) different classes cannot fit there. This proves precisely the marginal instance needed from UM21 using only IV lemmas. The supplement codes the full probability on streams by dyadic cuts and the alleged list by a relation on prewellorders and boards. All its tests below the single universal predicate are on the three lower sorts. This gives a second finite-fragment obstruction by [elementary transfer](../../../../papers/iv-strong-coin-flipping/presentations.tex).

The TeX supplement's labels resolve against Part IV plus cs:model. The construction author independently checked the four-part history proof and reported clean two-pass standalone typesetting of the two inputs using the revised Part IV preamble and imported labels.

## Input versions by SHA-256

    c02a0598951a72355269c264886b8e8126616be9a30ca2c73c59a1d58cc8c017  ../iv_model/uniqueness/COSET-EXTENSION.md
    0f2913e89846af690cbf1f404e95794491c5dba0f75e754ae4735d80f304ddf6  ../iv_model/uniqueness/COSET-UNIQUENESS.md
    91456a9ce639bf30291eeb90caff793b487c1c5ecd19b0889dc5a418900c9d34  ../iv_model/uniqueness/coset.tex
    4c571670cae312e365767241808c0707e86a2a611e7cafe1e7de7f3778645e99  coset-obstruction.tex
    3e6266fd21f9b01cb79981b1053ef9b2e9d4df4bbdf105ec7650cb264315efed  ../ii_laws/after-release/WORD-SAMPLING.md
    af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a  ../../paper4/model.tex
    e0583c1c78c70be28e6bbf39d389fac9ae79d2e080367ed60f61a6cf44e2231d  ../../paper4/consequences.tex
    1f811d087788eabead0cb2773f0ea9a3b99cb89fa378ab5bbd978cd1192384d0  ../../paper4/stability.tex
    cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8  ../../paper4/prescription.tex
    d132d825b445bbe728f509e147b7d3941eae9a578e594afabb10cd642ad7b813  ../../paper4/testing.tex
    37b8e564409f8232729252d0049b2fd377fc5606ea0288f181b541c4fcb29f43  ../../paper4/presentations.tex
