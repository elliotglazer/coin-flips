# Audit of the enlarged support filter

KM37, 2 January 2027. This independent check concerns [CE §2](../iv_model/uniqueness/COSET-EXTENSION.md) and the proposed model in [CU §1](../iv_model/uniqueness/COSET-UNIQUENESS.md). I use the free-experiment, locality, matching and row-assembly lemmas of [IV](../../../../papers/iv-strong-coin-flipping/model.tex) as inputs. The modifications below give uniqueness, autonomous completeness, preservation under autonomous products and mass transport in the enlarged model. Section 7 records a separate obstruction for transfer to the original model.

## 1. The filter and its scope

Keep the ground \(V\), the full choice extension \(W\), the original symmetric model \(M\), the algebra \(B\) and the group \(\Gamma\) of IV. Use \(\kappa=(2^{\aleph_0})^V\), \(\delta=(\kappa^+)^V\), \(\rho=(\aleph_\delta)^V\), \(\lambda=((2^\rho)^+)^V\) as in IV 59–68. In particular \(\lambda>\delta\), with no CH assumption. Here *small* always means size at most \(\kappa\) in the ground. Put \(T=2^\omega,\ K=2^T\) and write WO for well-orderable. Initially let \(p(y)\) denote the class of \(y\in K\) modulo changes on WO sets of sites, using the original symmetric semantics.

For each ground set \(L\) of at most \(\delta\) distinguished tags put
\[
 H_L=\{\sigma\in\Gamma:\ \|\sigma p(g_i)=p(g_i)\|=1
                                    \text{ for every }i\in L\}.
\]
These are subgroups by equivariance of the original names. Take the filter with basis
\[
                   H_L\cap A(D,P),                                    \tag{1}
\]
where \(D,P\) are the small supports of IV 929–937.

Intersection of at most \(\kappa\) basic groups costs one basic group, since the union of their lists still has size at most \(\delta\). For normality take any \(\sigma\in\Gamma\). On all but at most \(\kappa\) distinguished tags \(\sigma\) fixes \(g_i\), so it also fixes the old class name up to Boolean equality one there. To put a basic subgroup inside the conjugate of (1), retain \(H_L\) and add small ordinary supports for the images of the exceptional graphs and of the objects in \(D,P\). Fixing the exceptional image graphs entails fixing their old class names, by old equivariance. The size and support conditions use exactly the definition of \(\Gamma\), including the bound on moved distinguished samples.

Let \(S\) be this new symmetric model. Old hereditarily symmetric names are still such names. The argument IV 997–1059 applies because the group is unchanged, the filter normal, every Boolean supported by a small term, and at most \(\kappa\) supports can be combined. Thus \(S\) satisfies ZF and is closed under all \(W\)-sequences of its elements of lengths below \(\delta\).

## 2. Approximating full table stabilizers

The essential check is that the approximant in IV 1061–1083 can preserve **every** distinguished class simultaneously. Given \(\alpha\in A(D,P)\) and one Boolean together with at most \(\kappa\) real arguments, take exactly the small \(J,S_0,H\) there, using \(S_0\) for the raw set. The restriction \(\alpha|H\) is the local automorphism of IV 724–738. Although this automorphism may change arbitrary old values of a distinguished sample in \(J\setminus D\), its extension can preserve that sample on the complement of \(T_H\). Here are the checks on CE §2.

* In IV 769–837 the residual graph of any such tag is binary, with precisely \(T_H\) deleted, and carries no labels. This uses the original empty memory and empty lists in IV 176–177. The extra list is the set of real names over \(H\), permuted as a set by the map and unchanged as a set on extensions by extra raw slots.
* In IV 839–856 first match the residual \(D\)-base. Next attach **all** these extra distinguished residual graphs to the matched base using the small matching at IV 619–684. After enlarging each of their empty memories by \(D\), the matched types agree by the previous item. At each service the previous banks are raw in the map on the two base histories. Fresh requests match by transporting arguments outside the deletion list and outside the previously matched domains. This keeps the same raw action on \(H\) and on the late original raw slots. The image and inverse graphs are the paired residual functions, so they have the required supports.
* In IV 858–891 perform the two-branch construction over this enlarged common base. It is closed since the extra tags originally have no predecessors. Descendants using the **full original** distinguished samples may depend on the old values on \(T_H\). The proof transports their types to an abstract branch by reconstruction with the \(H\)-data on their own side. It never identifies those reconstructed ancestors across the two sides. Supply is still invoked over memories containing \(J\), exactly where it was proved, and the added tags used to realize the branches are auxiliary. Every distinguished tag outside \(J\) can still be paired identically.
* The restoration of \(D\) is unchanged since \(D\) was closed. The extra protected tags agree off \(T_H\). The support calculation of IV 917–925 still applies to all images and inverse images. The list \(T_H\) is WO in \(M\) by the original short closure and IV 763–771. Thus the extension is in \(\Gamma\cap A(D,P)\) and fixes every old coset up to Boolean equality one.

Consequently an \(S\)-table supported by (1) on real arguments, even on a tuple of length \(\eta<\delta\), is invariant under the full \(A(D,P)\). For each tuple and coefficient the constructed approximant gives the same action as \(\alpha\) on both. No action of \(\alpha\) on arbitrary \(S\)-events is needed. The coefficient table gives an old name using old canonical tuples as arguments, with the orbit-union convention of IV 1035–1042. This proves
\[
            \mathcal P(T^\eta)^M=\mathcal P(T^\eta)^S\quad(\eta<\delta).
\]
The same calculation works for tables on an additional arbitrary fixed ground index set, entry by entry with the same support. In particular \(K\) is unchanged. The old and new notions of WO changes agree because a witnessing well-order on a set of sites is a binary relation on \(T\), and a well-order has an absolute ordinal collapse. CPP survives because both the equivalences and classifying maps on \(T\) use only binary relations. The proof of IV 1094–1114 gives the same \(h(T)=\Theta=\delta\) and the dependent-choice bound of IV is unchanged.

## 3. The frequency law and fresh avoidance

For data supported by (1), choose distinguished tags outside \(D\cup L\). For several names use the union of their supports first. There are \(\lambda\) available tags. In IV 1133–1197 each specified swap, split, translation or argument permutation on the chosen small family has a lift by a5 fixing every other distinguished tag, so it fixes \(L\) exactly. The masks, permutations and inverses on sites have full table support by §2. Thus the exchangeability and two-order argument IV 1199–1283 goes through. In the equivariance step one avoids also the at most \(\kappa\) tags moved by the one automorphism being tested. All old events have a common fresh sequence for their old and new readings.

The resulting full fair law \(v^+\) in \(S\) extends the old law \(v\). The localized identity IV 1243–1253 holds with any testing condition added to the small part of the support. An event has mass zero with Boolean certainty iff one such fresh sample avoids it with Boolean certainty, in which case every fresh sample avoids it. WO union closure follows from IV 1299–1312 without putting the indexed family into a small diagram. The family itself has one support and each fixed ordinal evaluation inherits it.

**Autonomous completeness.** At IV 1314–1366 start with an arbitrary new family of disjointly supported null events. Classify its blocks using CPP and let \(U_b\) be the event for the label \(b\), defaulting to empty. Add the family and classifier to the support (1), and choose \(f\) fresh. Even if the family is new, the Boolean predicate
\[
                            b\longmapsto\|f\in U_b\|
\]
has full stabilizer support \(A(D\cup\{f\},P)\) by §2. This is all that is used when moving a positive witness into the ordinary \(D,f\)-node by raw permutation. A first representative \(w\) of the witness is present at some request cut on a positive piece. Its absence at earlier request cuts is known there. The term for \(w\) uses only \(D,f\) and original raw positions. Thus a second tag \(g\) outside \(D,L,f\) is fresh for \(U_w\) even after adding the term's raw positions. The swap at IV 1167–1197 lifts fixing the family, the history gate, \(w\), and every member of \(L\), taking \(f\) to \(g\) on this one block on the gate. Positive success contradicts the fresh avoidance of \(U_w\). Nothing here requires the raw permutation moving the witness to fix a new family of events.

## 4. The individual involutions and simultaneous products

Let \((h_b:b\in T)\) be a possibly new family of involutions of \(K\) preserving \(v^+\). Include the family, the test event and testing condition in one (1) and **keep its list \(L\) fixed throughout the individual-field argument**. In IV 1380–1427 the large additional ordinary index sets have size at most \(\lambda\). Identify them externally with distinct labels outside \(D\cup L\), reserving enough further labels outside this set. This is possible even for \(\lambda\) labels by partitioning the available ground set. The lists here do not need to belong to \(S\). The tables
\[
           K_Y(b,x)=h_b(Y)(x),\qquad L_G(b,x)=h_b(G_b)(x)
\]
at fresh samples have the strong supports of IV 1410–1415 by §2. The renamings used to identify single tags fix every distinguished tag in \(L\).

For clarity, in IV 1439–1457, at an external ordinary tag \(i\) use **just** events \(E\) supported by that same \(L\), by \(D\), by a small subfamily of the other ordinary tags, and by small original raw data. One may first rename the extra raw array into the original one over \(P\). This suffices for every \(c\) of the ordinary node in the form
\[
                               c_E=\|g_i\in E\|,
\]
since substituting a variable for the tag in a countable term uses no coset parameters at all. The scalar value of each such trace belongs to the node by §2 and locality. If the row label \(b\) is a name on the node omitting \(i\), its term adds only small raw data and other ordinary tags, still avoiding \(i\). These events remain in the same collection under \(E\mapsto h_b^{-1}E\).

Now \(g_i\) is fresh for both events, and \(m(c_E)=\mathbb E_m v^+(E)=m(c_{h_b^{-1}E})\), with \(m\) the ground probability on \(B\). Symmetric differences give a well-defined isometry and involutivity makes it onto. Substitution gives the indicated graph identity on all names and fixes the other graphs and raw inputs. Allowing arbitrary extra coset supports of \(E\) at this step would lose the justification of freshness.

The layer maps of IV 1529–1590 and 1742–1905 are in the ground on free experiments. Their uses of locality and coherence need only the two tables above, the individual isometries, and tag renaming. At IV 1692–1713 choose the auxiliary ordinary swap tag and the matrix tag both outside the support. Their full a5 extension can pair all other distinguished tags identically, hence fixes the family and gate, identifying the two transformed row readings. The final lift in IV 1459–1470 and 1907–1912 alters only the one distinguished matrix graph among distinguished tags and again fixes \(L\). The intermediate large layer maps never need such a lift. Testing against the included gate gives preservation of the full new law by the simultaneous row operation.

Finally the proof of IV 1914–1938 takes place internally. CPP supplies the classifier of the partition. Each single-block involution extends to a full involution preserving \(v^+\) by the two-order split and the permutation exchanging that block in two copies. The designated matrix sites \((q(x),x)\) have the full marginal by the second doubling permutation. Thus the simultaneous product of the given involutions preserves \(v^+\).

## 5. Counting transport

In IV 1940–2061 fix the support of a possibly new relation and the localizing condition as in (1), then choose a fresh \(Y\). In \(C=C(\{Y\})\) all Booleans and reals have the same term substitutions with only small ordinary data besides \(Y\). The localization of existential quantifiers in IV 1951–1959 uses §2 on a real-code predicate and a scalar.

The one-address flips in IV 1961–1987 take place on the fresh tag \(Y\). The representative and the first-service gate are fixed at that cut. The extension by a5 fixes every other distinguished graph and all original raw positions, so it fixes the coset list as well as the data. Composing the maps for finite edits retains these properties. Consequently the trace pieces for a new partial injection in IV 1989–2015 are in \(C\), and their term-substitution events \(E_n\) are fixed by every one of these maps. Their disjoint images under the inverse maps give the domain-to-range inequality, also on the included condition. Applying this to the inverse gives equality of internal probabilities, on every restriction.

The countable family of partial injections capturing all finite outgoing thresholds at the sample in IV 2017–2041 uses term substitutions for the two real codes of each edit and its inverse, then restriction by the original relation. One support suffices, with the same \(L\) and the union of the small original raw data, still leaving \(Y\) fresh. Thus the event of any degree disagreement is null. Discarding repeated edges and summing gives the inequality for all degrees, and transposition gives equality. Applying §4 to the input first gives mass transport for all the specified autonomous products and finite edits. IV 2063–2091 then applies by WO union closure and countable choice.

## 6. Uniqueness in the enlarged model

Suppose a second full fair law \(\nu\ne v^+\) exists **in \(S\)**. All such laws commute with themselves by the two section identities. In particular a WO union of null events is null. Otherwise restrict to a positive union and take the least hitting index. Its distribution on the ordinals commutes with itself, and has no point of positive mass. Take the least initial segment of positive mass, normalize there and test strict order in the two directions. All heads ending at individual points have mass zero, a contradiction.

As in [SL0 §1](../ii_rep_triage/SECOND-LAW.md), test a difference in probabilities along disjoint copies and take the event \(A\) that the frequency converges to the \(\nu\)-value. Pairwise independence, the variance bound on square lengths and interpolation give \(\nu(A)=1,\ v^+(A)=0\). With \(\tau_\nu\) the countable marginal of \(\nu\), take
\[
                 N=\{y:\tau_\nu\{t:y_t\in A\}=1\}.
\]
The marginal commutes with \(\nu\) by splitting, and vanishes on WO sets by atomlessness and WO null closure. Thus \(N\) is invariant under WO edits and \(\nu(N)=1\). By §3 almost surely for \(v^+\) there is no successful row at all, whence \(v^+(N)=0\). We need no comparison of the countable marginals.

Take a support (1) for \(N\), making \(v^+\)-nullity and the stated edit invariance certain by including a gate and defaulting off it. Choose a fresh ground list \(i_\alpha\) for \(\alpha<\delta\) outside \(D\cup L\). Then
\[
            (C_\alpha:\alpha<\delta)=(p(g_{i_\alpha}):\alpha<\delta)
\]
is internal in \(S\), using its own additional support list. Entries are old and fixed up to equality by that list's group, so orbit union gives literal invariance. There is no asserted list of representatives. Each event
\[
             E_\alpha=\{x:\exists y\in C_\alpha\quad x+y\notin N\}
\]
is \(\nu\)-null by choosing one representative for that single test and using translation invariance.

For **each** board \(x\) use separately an old name with small support, with defaults as needed. Except on a ground set of at most \(\kappa\) indices \(\alpha\), the sample \(g_{i_\alpha}\) is still fresh for \(N+x\). It avoids that event with Boolean certainty. Thus the union of the \(E_\alpha\) is all of \(K\), contradicting WO null closure. This last universal assertion is justified in the surrounding extension using equality of the board sets, and is absolute back to \(S\).

## 7. What the preserved sorts do and do not imply

Fix any ground list of \(\delta\) distinct distinguished tags and use its classes \(C_\alpha\) as above. There is a sharp barrier even for the prescribed law. In \(S\) set
\[
                            E=\bigcup_{\alpha<\delta} C_\alpha.
\]
Then
\[
  v^+(E)=0,\qquad
  \text{every old event }B_0\text{ with }v(B_0)>0\text{ meets }E.       \tag{2}
\]

Each class is null by taking arbitrarily many disjoint translates. For instance partition the sites into countably many pieces each equipotent with \(T\), and translate by their indicators. Thus WO null closure gives the first assertion. For the second, take any old event name with small old support. A countably infinite subsequence of the **fixed** ground list avoids this support. Its membership frequency equals the old mass with Boolean certainty. Thus wherever this mass is positive, some sample of the subsequence belongs to the event. This argument applies separately to each old name in the surrounding extension, proving (2).

In particular \(K\setminus E\) is a new conull event containing no positive old event. The old outer measure of \(E\) is one. In any old family of events a union contained in \(K\setminus E\) can only use old null events. If the family is WO, every such union remains \(v^+\)-null. Thus even the lower approximation by the fixed old WO families used in [LAW-DESCENT §4](../iv_model/uwq/LAW-DESCENT.md) fails in this model.

An old probability regarded in \(S\) still has the same old graph. Short closure keeps countable lists of its original events old. Its domain omits \(E\), so it is not a total law there with that graph. The frequency construction supplies the new extension of \(v\) by a separate argument. For an old rival the criterion of CE §4 explains how extension would fail under CH. No uniqueness in \(M\), no scalar-record construction for every new event, and no transfer through the original SCFA prescription is asserted.

## 8. Input snapshots

* [coset.tex](../iv_model/uniqueness/coset.tex), SHA-256 91456a9ce639bf30291eeb90caff793b487c1c5ecd19b0889dc5a418900c9d34. I checked the complete proof there, including the stronger positive-mass form of the coset argument and the alternative stream proof. For the latter, IV consequences 196–221 gives the old array for each stream event. It still applies to all streams and all countable lists of streams. Countable translated trials under the rival have the rival's marginal frequency at each row, simultaneously over the ordinal row labels by its self-commutation. Thus that comparison is also available without CH.
* CE, SHA-256 c02a0598951a72355269c264886b8e8126616be9a30ca2c73c59a1d58cc8c017.
* IV model.tex, SHA-256 af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a.
* IV consequences.tex, SHA-256 e0583c1c78c70be28e6bbf39d389fac9ae79d2e080367ed60f61a6cf44e2231d.
