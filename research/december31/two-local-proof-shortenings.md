# Two local shortenings to the Borel prognostics proof

Dec. 31, 2026. Optional for the next requested revision of the [delivered 21-page manuscript](../../borel-prognostics.tex), exact blob a22b6d1595ea44dd245bf6bd0e2566ac544ef0b5. Neither changes the theorem, ZF conventions, or use of Nadkarni. The delivered manuscript is unchanged.

## Two sparse envelopes, not four

In the [fixed-bias null cover](../../borel-prognostics.tex#L722-L750), retain the original cut points, prefix cover, and bounds. Since length-i strings only use coordinates strictly below i, a hit on the k-th first-family block uses no coordinate n_(k+1)-1: the definition only permits i<n_(k+1). The hit event is consequently determined by [n_k,n_(k+1)-1), where the upper endpoint is excluded. Likewise the second family can use [m_k,m_(k+1)-1). Both block lengths before shortening are at least two by strict interleaving, and each shortened block is nonempty. Each union of shortened supports is infinite and omits infinitely many distinct last coordinates. The two original null limsups are therefore already coordinate-sparse. Their union still covers N, since the prefix-length ranges are unchanged. No parity splitting is necessary.

Replace the lemma's “four” with “two,” its last paragraph with the support argument, and “four sets” with “two sets” in fixed-bias localization. Nothing else changes. All omitted positions and supports are specified by the original explicit sequence of cut points, so no new choice is invoked. This is consistent with the two-small-sets precedent cited in the paper.

## Five tracks, not six

In the [compression defect lemma](../../borel-prognostics.tex#L511-L578), use five tracks everywhere in place of six, including row indexing and the fixed competing-track section calculation. The argument yielding L_i ≼ R_i works with four competitors; the number of unique maximizers is still at most two.

Partition G into the track-index atoms P_S with |S|≤2. Track symmetry gives equivalence within each index cardinality. R_0 contains one singleton-index and four doubleton-index atoms, whereas L_0 contains four singleton-index and six doubleton-index atoms, plus P_empty. Choose a union B⊆L_0 containing exactly one singleton-index and four doubleton-index atoms (using any fixed enumeration of the finite index sets). Finite pasting gives B∼R_0. By inclusion B≼L_0 and the existing section comparison L_0≼R_0, so B∼L_0. Cancellation makes L_0\B null. This remainder contains three singleton-index and two doubleton-index atoms, as well as P_empty, whether the actual events are empty or not. Monotonicity and symmetry make every P_S for |S|≤2 null. Finite null-union closure gives G null, and the original proof finishes unchanged. There is no need to fit two disjoint copies of R_0 into L_0. No claim that five tracks are necessary.

Both reductions are local proof checks under the existing axioms and lemmas; neither is a fresh independent proof audit of the classification result.
