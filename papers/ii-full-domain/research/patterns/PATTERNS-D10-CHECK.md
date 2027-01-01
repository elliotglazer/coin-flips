# Part II D10. Quotient laws and the Hartogs bound

Focused source review, 1 January 2027. The three reviewed files match the D10 manifest. The quotient convention was checked in applications.tex 583–586.

**Verdict.** The revision passes in ZF. The abstract (main.tex 78–85), introduction (statements.tex 212–221) and §15 agree. Replacing Cantor space by the reals preserves these claims by the usual explicit injections and Cantor–Bernstein.

1. In patterns.tex 11–24 the two formulations agree. For any quotient \(Q\) of \(T\), the set \(Q\times\omega\) is again a quotient of \(T\), since \(T\cong T\times\omega\), and it absorbs countably many copies. Conversely for each absorbing quotient one transports the law by one witnessing bijection. No assignment of laws or bijections over all quotients is required.
2. Put \(h=\aleph(T)\). Each nonzero ordinal below \(h\) is a surjective image of \(T\) by a partial inverse with a default, so \(h\le\Theta\). If \(h<\Theta\), then \(h\) is an infinite well-ordered quotient absorbing \(\omega\) copies. One law there gives streams at the \(h\) positions. The probability of agreement of any fixed pair through \(k\) bits is \(2^{-k}\). Lemma 4.1 removes all pairwise collisions together. This contradicts the definition of \(h\). Only the first collision calculation from the stationary theorem is repeated here. It does not assume regularity of \(h\) or the simultaneous injections.
3. Once \(h=\Theta\), the supplied family has exactly the index set used in the earlier argument. Ordering its joint range by first occurrence supplies one greatest injectable cardinal \(\lambda\) and simultaneous \(e_\alpha:\alpha\hookrightarrow\lambda\). This gives \(\Theta=\lambda^+\). The least cofinal index construction proves regularity without any choices of further injections. Each forbidden set for \(g_\alpha(i)\) has size at most \(|\gamma_i|<\lambda\). Eventual disagreement yields \(\Theta\hookrightarrow 2^\kappa\) and excludes \(\kappa=\omega\).
4. The translation proof uses only the one law on \(T\), the preceding width result and the fixed stationary parameter. The finite mask contradiction, boundedness of bad shift indices, ordinal concentration and final simultaneous quantifiers remain valid. Lines 191–194 also correctly state the earlier sufficient hypothesis independently, since injections below \(\Theta\) already give \(h\ge\Theta\).

No open issue in this change.

SHA-256 of inputs

    d7a8daf8522eea279d4a1e6a363939fe59531df8bdbb3c5a208056d402a78008  history/D10/SOURCES.sha256
    6ba53ec709dd3876df1dc608c195344b069255c67de74b9d88653a61cbf9ae7f  main.tex
    d5551c6c87c5115da91e9c8ce87478d065307b5051b92b1a7a0a55fddfaeca66  statements.tex
    6a9306f8909f0c38692f3d1b153f3cfb880c4cb08dc60848166124e4fedb4492  patterns.tex
    a8e6f9361bf8c56175b75e7ab7851ce111f227813a1165cab39e343547d5ae1d  applications.tex
