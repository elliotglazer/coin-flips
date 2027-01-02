# Continuity of the probability and comparison results

Independent check, 1 January 2027. Paper III D3+A3 into Paper IV, with the indicated inputs from II. I compared the claim scopes, the cited mathematical inputs and the applications below. I found no unresolved break in these implications. This review does not reverify all three papers.

Write \(T=2^\omega\), \(K=2^T\), \(v\) for the full board probability and \(\tau\) for its marginal on a specified countably infinite list of sites. The laws considered for sampling are countably additive on **all** subsets of \(T\). A sampler means one function \(f:T\to T\) with equality on every subset, without a Borel requirement.

## L1. What the third paper supplies

In ZF suppose \(v\) is a Fubini probability on \(\mathcal P(K)\) with autonomous completeness. The disjoint-array identities give a fair Fubini law \(\tau\) on the countable positions. Theorem III.21.3 applies to a law \(\nu\) on \(T\) using the cover by singletons. Part (1) gives commutation with \(v\) from self-commutation of \(\nu\). Part (2) gives commutation with \(v\) precisely from commutation with \(\tau\). In the obstructed case of IV.15.7 the latter condition holds even for a law failing to commute with itself.

I compared A3 with A2. In III.21.3 the expected increment \(a_{m+1}-a_m\) controls the mass of any one independently sampled hit outside another array's first \(m\) hits. It tends to zero without exchanging \(\nu\) with \(v\). The resulting obstruction has conull rows after restriction to a positive set. Loops and two-cycles remain impossible on overlapping covering pieces by taking a witness to each of two opposite arrows. The diffuse-law proof uses singleton certificates. III.21.4's iterated version uses disjoint copies indexed by first entries and bounded convergence on the remaining coordinates. The applications to \(T\) need only III.21.3. The separate substitution reference in IV's introduction matches III.1.2 and III.7.2, including finite alphabets without supplied orders.

## L2. Uniqueness for each bias on countably many sites

The assumption in L1 alone suffices for IV.16.1–2. Use II.1.3 for the trial law of an arbitrary preorder satisfying II.1.1. At \(0<p<1\), II.1.4 identifies that trial law with the threshold law from a fair **countable** Fubini law \(\sigma\). The latter commutes with itself. III.21.3(1) gives commutation with \(v\), hence with \(\tau\) by taking inverse images. Integrating \(\mathbf 1_E(x+y)\) in both orders for addition modulo two gives \(\sigma(E)=\tau(E)\) by translation invariance.

This identifies the trial law only. To identify every comparison one still needs IV.16.1. Read \(N_y=\{x:(x,y)\in N\}\) in II's convention. Discard those \(y\) with positive section mass. II.6.1 with alphabet \(\{0,1\}\), weights \(1-p,p\) and \(\delta=1\), together with II.5.3, gives absolute continuity on all sets outside a single Borel exception independent of the section. Autonomous completeness on disjoint streams indexed by \(T\) and both Fubini orders give one table making the transformed projection null. Axioms P4 and P6 work separately on the sections. II.1.3 handles the two balanced null cylinders, then II.1.5(v) implies (ii). Existence and the two endpoint point masses use II.1.3–4. There is no assumption of comparability. The conclusion concerns prognostics on \(\mathcal P(T)\), with bias fixed. It imposes no uniqueness on \(v\) over \(\mathcal P(K)\).

## L3. When every law admits a sampler

In the classifier, and after the transfer described below, \(\tau\) commutes with every candidate law. III.21.3(2) then gives commutation with \(v\) for every candidate. IV.15.1 supplies the further equivalence of sampling with self-commutation, commutation with all real laws, and closure of the null ideal under well-ordered unions or just \(\kappa\)-indexed unions. In particular, the centrality of \(\tau\) alone does not imply universal sampling.

IV.15.5 gives universal sampling exactly when no ordinal below \(\Theta\) carries a countably additive probability on its power set vanishing on singletons. An injection into the reals transports such a law, while failure of null closure gives the converse by taking the least witnessing index on a positive union. The first obstructing ordinal would be weakly inaccessible, so \(\Theta=\aleph_2\) or \(\aleph_3\) suffices for universal sampling. In the actual classifier \(\kappa=(2^{\aleph_0})^V\), \(\Theta=(\kappa^+)^V\). By IV.15.6–7 the criterion is exactly absence of a point-null law on the ground continuum. Ground CH suffices. The obstruction, if present, produces a law commuting with \(v\) but failing self-commutation.

## L4. How much strong coin flipping is used

Definition IV.25.1 places \(F\) on the countable transitive presenting ground. IV.25.3(a) uses a finite proof of the Boolean interpretations of a fixed finite list of universal sentences and the auxiliary calculations on the four name domains. IV.25.4 takes a single finite union of these requirements, with no minimality claim. Any specified stronger presenting theory suffices. The consistency statement for each arbitrary fixed finite fragment has a different quantifier. The external scheme of all fixed finite fragments and the single requirement of a full ZFC presenting ground are distinct.

For L2 the prescribed-law assertion \(\Phi\) already gives the required \(v\). For L3 use IV.23.1(a,d) and IV.25.4. Here \(\kappa\) is the largest well-orderable cardinal embedding into \(T\). The sampler implication (5) to (1) transfers because one event encodes the candidate law, and both the sequence of \(\kappa\) tests and the sampler graph have board codes. Centrality and board choice at lengths below \(\Theta\) are supplied by the same list. The argument does not transfer unrestricted dependent choice from the classifier.

I also checked the strengthened IV.15.8 in ground.tex. The fixed fragment above suffices for its reverse implication to a point-null ordinal law in ZF. The hereditary class built there uses \(q\) as one set parameter. For each internal subset \(A\) of the given ordinal, the cut of \(q(A)\) is definable from \(q,A\) and all its rational members lie in the class. Pairing and the same definability criterion place the graph of the restriction in the class even when \(q\) itself need not belong to it. Hence the restriction witnesses the ZFC conclusion. This strengthens the earlier scheme-only argument. The separate consequence for full ZFC presentations uses elementarity and the full presenting ground.

## Source binding

The displayed labels and local references agree with the compiled numbering. Two editorial suggestions were passed on. Giving the section convention explicitly in IV.16.1 would remove the need to infer it from II. The scheme-only formulation in the project description remains valid and can be enlarged to include the strengthened finite-fragment statement. No change in the mathematical argument is required.

The following component names are grouped by paper and bound by SHA-256.

```text
II statements.tex 96c0f255aa259638668fffd18a5440125356bc654e3426f608a83acdaa1ce70a
II streams.tex fc62f678086420b6b7c33efb75d60e76a847840fdce38b8cbec3bc4f874e0fdd
II columns.tex 4a2f65b5d7bf41722592e3c51a839f67c26a8145b7b13d8ed70ebe244f47aaea
III main.tex af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5
III applications.tex 55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c
III bias.tex 11ca4a9e7138c51ea3f5eed470cd3d9cf1c3bc6efd370db4a5f3df0b7a5b7b58
IV intro.tex 4a1cfd51a611ee1bec78da92a1505d27ebbedbd3ab80bf6c5800e3eb55a949d6
IV consequences.tex 14e2f25f3b21ff7c0defbede1b0722379eb984ec145059347d7a861aa4115625
IV ground.tex b84e1a4f0cb1d634291c35c045982fc7aa5668b9712a607ae92a2c5b25e94bf6
IV presentations.tex 37b8e564409f8232729252d0049b2fd377fc5606ea0288f181b541c4fcb29f43
IV prescription.tex cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8
IV PROJECT.md e0c03370e9b852cf11f01a47a890e9e598b7635b0c4c57b8d35509ff4fc927c1
IV main.tex 8da4ff75eacad6e8c932613f144dd45db4d8b74e8676cf30730d29036d1a1667
```
