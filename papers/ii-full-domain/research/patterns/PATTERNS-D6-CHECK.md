# Focused check of Part II, D6

1 January 2027. The review covers the new stationary-pattern section, its abstract and introduction, and the comparison with Part III. This is a mathematical author check. I suggested the finite family of correcting vectors used in the proof. I checked the D6 realization directly, including the ZF choice issues below.

**Result.** The theorem and the Part III comparison pass. I found no open mathematical input within the stated hypotheses. The simultaneous family of injections is a substantive premise. The manuscript does not assert that the indicated length is minimal, or give the result at every regular cardinal whose power set is not a surjective image of the reals.

## 1. The ordinal calculation

In patterns.tex 11–59, \(\Theta\) is the least nonzero ordinal not surjected by \(T\). For clarity, if it were equipotent to a smaller ordinal, that ordinal's surjection would give a surjection onto \(\Theta\). Thus it is an initial ordinal. The simultaneous family (uniform) supplies an actual surjection from the wellordered set of allowed ordinal pairs onto the joint range. First occurrences therefore well-order that range. No choice of wellorders on separate subsets of the reals is implicit. Its infinite cardinal \(\lambda\) is below \(\Theta\), since otherwise there would be an injection of \(\Theta\) into \(T\). A single bijection with \(\lambda\) gives all the \(e_\alpha\) at once. Consequently every ordinal below \(\Theta\) injects into \(\lambda\), as needed for \(\lambda^+=\Theta\).

For a proposed short cofinal map into \(\Theta\), the least index whose value strictly exceeds \(\xi\) exists since \(\Theta\) is an infinite limit ordinal. The pair in lines 39–40 determines this index first, then \(\xi\). The contradiction uses only multiplication of infinite wellordered cardinals.

In the recursion, the forbidden values at \(i\) are an image of a subset of \(\gamma_i\), hence are wellorderable with cardinal at most \(|\gamma_i|<\lambda\). The least permissible value is therefore defined. For \(\beta<\alpha\), the single threshold \(e_\alpha(\beta)\) is exceeded on a tail. The maps obtained are eventually different in pairs. A single injection of \(\lambda\) into \(T\) now gives the displayed injection into \(\mathcal P(\kappa)\), since \(\omega\times\kappa\cong\kappa\). Cofinality of the infinite cardinal \(\lambda\) cannot be finite, and \(\kappa=\omega\) would imply \(\Theta\hookrightarrow T\), impossible. Regularity of the cofinality follows by composing cofinal maps. Nothing requires a family of choices of cofinal sequences.

## 2. The masks

In patterns.tex 61–92 the board on \(T\times\kappa\) exists by a fixed bijection with \(T\) using \(\kappa\hookrightarrow T\), interleaving and Cantor–Bernstein. For any finite list of distinct \(\alpha\)'s a single tail \(J\) separates their \(g_\alpha(i)\)'s by taking a finite maximum of bounds. Different \(i\)'s are already separated by the second address. Thus the finitely many words on \(J\) have disjoint specified placements in the auxiliary board.

Part II, trials.tex 3–16, gives the two block identities on the full power sets for these words. The marginal on \(\kappa\) used when applying Theorem 14.2 inherits translation and permutation invariance by zero extensions and reindexing. Its splitting identity follows from the same block rule. One can restrict this marginal to \(J\) since all the stationary sets being split are contained in \(J\).

After fixing the earlier words, if their pattern retains a stationary subset of \(D\cap J\), the next prescribed bit retains a stationary subset almost surely by Theorem 14.2. This is an individual section computation. Integrate at each of the finitely many steps. No simultaneous selection from a family of clubs or conull sets enters. There is just one wellordered union of exceptional events over all finite lists of indices and bit prescriptions. Lemma 4.1 applies since the fixed board law commutes with itself. The empty pattern needs only the stationarity of \(D\).

For the input Theorem 14.2, the regularity used in the proof is ordinary uncountable regularity. Intersections of two clubs are club by alternating least larger points and taking a bounded countable supremum. Its proof only needs the finite ideal property of nonstationarity and the exclusion of atoms via the earlier no-free-ultrafilter corollary. It does not assume countable completeness of this ideal in ZF.

## 3. Exhausting the correcting vectors

In patterns.tex 94–155 the finite indexing \(\Theta\times n\) can be assigned distinct mask indices because \(\Theta\) is an infinite wellordered cardinal. Disjoint cylinders make the translation well-defined at every real site. Fix one such cylinder list, one arity and one desired vector. If \(2^n\) shifts failed at one tuple on one board, enumerate distinct failures by \(v\in2^n\). Intersect the finitely many clubs avoiding the successes in \(D\). Finite choice suffices. The mask prescription at the \(n2^n\) distinct indices has a stationary set of solutions inside \(D\), so it meets this club. At a solution take the vector of discrepancies of the original answers with the desired vector. Its assigned shift corrects all answers on that very index. This proves the strict bound for every board.

In particular \(A_X\) is a partial image of \(T^n\times 2^n\) since the ordinal order itself gives the finite listing at each tuple. If unbounded, the order type of \(A_X\) would be \(\Theta\) by regularity, producing the forbidden surjection. The bound \(b(X)\) of line 142 is a genuine ordinal-valued variable on the full power set. Its positive atoms are countably listed by their finite mass levels and ordinal order. All other levels have null union by Lemma 4.1. A single upper bound \(\beta<\Theta\) suffices, including equality with \(b(X)\) because the supremum is taken over successors of bad shifts. Translation by this fixed mask preserves the law. The cylinder lists and patterns are explicitly countably coded and cover all distinct tuples. A further wellordered union gives the stated simultaneous version for a fixed wellorderable family of stationary sets. No choice of one family of masks per stationary set is required for this final step.

Lines 157–165 follow by taking \(D=\kappa\). The two-row pattern \(10\) implies distinct classes modulo nonstationarity. All finite Boolean combinations prescribing one bit per distinct row have nonzero class, giving the stated independence.

## 4. Scope in the introduction and comparison with III

The abstract, main.tex 72–78, and statements.tex 206–213 report the result with the simultaneous injections and the distinct-row convention. The stationary assertion follows with \(D=\kappa\) and the hypothesis is correctly separated from autonomous completeness. In the last sentence of the introductory overview the single successful translation is chosen separately for each fixed cylinder list and pattern. One may add “in each such list of cylinders” if giving that implementation detail. The statement of the theorem itself has the full simultaneous quantifiers.

For patterns.tex 167–172 the cited source is Part III v1.0.0, applications.tex 103–138, label app:tuples, Lemma 17.1 “Finite tuples” in the section “Null relations and small index sets.” The application uses the hypothesis of autonomous completeness from Part III, main.tex 112–125. A stream is sampled from a full field by reading an ordered countable set of sites. Distinct samples can be realized on disjoint full fields by coding \(T\times T\cong T\). Their array of streams has exactly the law of the original \(T\times\omega\) reading by placement invariance in Part II, trials.tex 3–16. Two independent streams agree through their first \(k\) bits with probability \(2^{-k}\), so equality is null. Lemma 17.1 with \(m=2\) gives simultaneous distinctness. The additional hypothesis occurs only in this comparison. The long-row theorem does not use Part III or its added hypothesis.

## 5. Follow-up reading

I compared the next three revised source files below with the preserved D6 text. The abstract now defines \(\Theta\) and places the cardinal conclusion before the probabilistic assertion. The introduction now explicitly assigns one sign per distinct chosen row. The new paragraph in patterns.tex 64–70 correctly applies the earlier cardinal theorem, applications.tex 543–580. Namely \(T\cong T^2\) has at least two elements, \(\kappa\ne\varnothing\), the board law transports to \(T\times\kappa\), and a surjection onto \(2^\kappa\) would surject onto \(\Theta\) by decoding the injection on its range. That theorem supplies injectivity alone. The stationary conclusion still uses the separate mask argument. The other revisions are terminological or punctuation. All checks above remain valid.

## 6. SHA-256 inputs

Line numbers above are for D6 unless explicitly identified as later revisions. The following three D6 files agree with the archived copies in history/D6.

    ab10a7aaba6a5500f80f94e40632832b69f6f51d1d47b29bc7a16921587dc64f  patterns.tex
    d4740daa88277ad19a03ee7d6a311d3d3039ef5bbc1d71b90a556595e9bb38e4  main.tex
    d319511f3eb34daa0bf8746abddf7d59bc09d6a123ee997eadd8cde91b7209f9  statements.tex

Follow-up comparison files in Part II

    829398812511477daf8f864355e1aa2d61de054a6d8e1f085c15bf032d78ed2c  patterns.tex
    1b0eb342b9264581cfc6b453a8af501ba8d23a2ce052249ab68b340b364f8bc8  main.tex
    014d1da2cc0beb9f49c1f83cf9d91e7c7683d22036f90f35430d38e13ca966c1  statements.tex

Part II supporting sections consulted

    eac1c7d9b2815a50f4df8b17569ca690a8a062a9458baa49acb250585f983424  subsets.tex
    f633f811aa377d67249e3a098d3547eab824777846d551ed2833db3e3d5013c6  reflection.tex
    898ca8f6311bc4f4310d454deacd0516e9a8d893e97f7a45d8beb62a7e805f43  trials.tex
    c77428f26cec97a9cddf385200208240a76d0a5b0c6b064255e179440a5d333a  volume.tex
    a8e6f9361bf8c56175b75e7ab7851ce111f227813a1165cab39e343547d5ae1d  applications.tex

Part III v1.0.0 comparison files, matched to the release SHA256SUMS

    af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5  main.tex
    55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c  applications.tex
    11ca4a9e7138c51ea3f5eed470cd3d9cf1c3bc6efd370db4a5f3df0b7a5b7b58  bias.tex
    257f470e68c36b308c31339dc25ea3d377f0a6bb0c994e6ac35a8049d084e3b2  main.pdf
