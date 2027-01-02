# A parameter-uniform avoidance theorem for sampled sets of successful rows

30 December 2026. Use ZF, a total invariant self-Fubini law \(m\) on \(2^T\), \(T=2^\omega\), and autonomous completeness (AuC). Thus the result applies to the prescribed-probability axiom \(\Phi\). Write \(X=2^T\). Use explicit pairings on \(T\) to obtain all products by splitting a board, with both orders of integration on arbitrary events. The proof uses the masks of master stability (earlier study outside this selection) and the recursion of conditional hits (earlier study outside this selection). The new point is to retain **both complementary fields**.

For each \(i,x\in T\) let \(N_{i,x}\subseteq X\) be \(m\)-null. In one field take independent rows \(g=(g_x:x\in T)\) with law \(m\) each. Define
\[
              C_i(g)=\{x:g_x\in N_{i,x}\}.
\]
Use any given family of sampling rules \(P_r:X\to\mathcal P(T)\), \(r\in T\), with
\[
                   \Pr_Z(x\in P_r(Z))=0 \quad(x,r\in T).
\]
The \(N\)'s and \(P\)'s are chosen before the input. The parameters \(i,r\) are allowed to vary with the input.

**Theorem.** Almost surely in \(g\), simultaneously for every \(i,r\),
\[
               \Pr_Z\big(C_i(g)\cap P_r(Z)\ne\varnothing\big)=0.     \tag{1}
\]

For each fixed \(i\), AuC already makes \(C_i(g)\) empty almost surely. That does not give the assertion about a parameter chosen after seeing \(g\). Nor is the assertion that all \(C_i(g)\) are empty. For instance one can test whether the stream at a given row equals \(i\).

## 1. Disjoint masks

On a fresh field take independent samples \(Z_{j,r,n}\) for \(j,r\in T,\ n<\omega\), and put
\[
        R_j=\bigcup_{r,n}P_r(Z_{j,r,n}),\qquad
        W_j=R_j\setminus\bigcup_{k\ne j}R_k.
\]
Thus the masks \(W_j\) are pointwise disjoint. For every fixed \(D\subseteq T\) that some \(P_r\) hits with positive probability, and **each fixed \(j\)**,
\[
                          \Pr(D\cap W_j\ne\varnothing)=1.           \tag{2}
\]
Indeed the countably repeated trials at the one \(r\) make \(D\cap R_j\) nonempty almost surely. Freeze row \(j\) and take any one witness in that intersection. The other rows miss that particular witness almost surely, by AuC on the separate triples and the pointwise assumption. Integrate to get (2). No simultaneous choice of witnesses is used. In particular (2) does not claim simultaneous hitting by all masks.

## 2. The complementary field

Suppose (1) fails on a positive set of inputs. For an input \(g\) write \(L(g)\) for the set of parameters \(i\) for which some \(P_r\) hits \(C_i(g)\) with positive probability.

Independently of the masks take a sequence of independent pairs \(g^n,h^n\) of row fields. Denote the entire sample including the masks by \(c\). For \(A\subseteq T\) interchange the two entries at the rows in
\[
                              W(A)=\bigcup_{j\in A} W_j
\]
in each pair, calling the two results \(g_A^n,h_A^n\). For fixed \(A\), these are independent fields independent also of the masks. This follows by freezing all mask inputs, applying a fixed coordinate permutation and using Fubini. Define
\[
                  S_A(c)=\{(n,i): C_i(h_A^n)=\varnothing\}.
\]
For **every fixed** \(A\) and wellordered list \((B_\beta:\beta<\alpha)\) of subsets of \(T\) different from \(A\),
\[
              S_A(c)\setminus\bigcup_{\beta<\alpha}S_{B_\beta}(c)
                   \ne\varnothing \quad\text{almost surely}. \tag{3}
\]
To prove this freeze the sequence of \(g_A^n\)'s. Almost surely some \(n\) and \(i\in L(g_A^n)\) exist by independent repetition. For any such witnesses we have \(C_i(h_A^n)=\varnothing\) almost surely by AuC. For each fixed \(\beta\), take any \(j\in A\triangle B_\beta\). On \(W_j\) the field \(h_{B_\beta}^n\) agrees with \(g_A^n\). By (2) the mask hits \(C_i(g_A^n)\) almost surely, so \(C_i(h_{B_\beta}^n)\ne\varnothing\) almost surely. Intersect these last assertions over the wellordered list. The wellordered completeness consequence of Fubini applies. There is no need to choose a sequence of distinguishing \(j\)'s. Thus for this fixed sequence of first fields the desired section has mass one. Fubini proves (3).

For completeness, wellordered unions of null sets are null here. Otherwise conditioning on a positive union and sending points to their first index gives a diffuse law on an ordinal with Fubini. Restrict to its least initial segment of positive mass and renormalize. Every proper initial segment has mass zero. Integrating the strict order in the two directions now gives both 0 and 1.

## 3. The contradiction

Identify \(\omega\times T\) with a subset of \(T\). Put \(\theta=\operatorname{Hartogs}(\mathcal P(T))\). Regard a single board \(Y\) as the pair \((b,c)\) of another board and the input of §2. For \(\alpha<\theta\) recursively define functions \(D_\alpha:X\to\mathcal P(T)\) by
\[
 \begin{aligned}
 A_\alpha(b)&=\bigcup_{\beta<\alpha}D_\beta(b),\\
 D_\alpha(Y)&=S_{A_\alpha(b)}(c)
               \setminus\bigcup_{\beta<\alpha}S_{A_\beta(b)}(c).
 \end{aligned}
\]
These outputs are pointwise disjoint on a common input. By induction each \(D_\alpha\) is almost surely nonempty. For almost all \(b\), all earlier \(D_\beta(b)\)'s are nonempty by wellordered completeness. Their disjointness makes \(A_\alpha(b)\) different from every earlier \(A_\beta(b)\). For this frozen \(b\) apply (3) and then integrate. A last use of wellordered completeness gives one \(Y\) on which the \(D_\alpha(Y)\)'s inject \(\theta\) into \(\mathcal P(T)\), which is impossible. This proves (1).

Equivalently, for any prescribed family \((M_{r,x}:r,x\in T)\) of null tests on **one** fresh board,
\[
         m\left(\bigcup_{x\in C_i(g)} M_{r,x}\right)=0
         \qquad\text{for all }i,r
         \quad\text{almost surely in }g.                     \tag{4}
\]
Take \(P_r(Z)=\{x: Z\in M_{r,x}\}\). In particular every such successful set has measure zero for every member of any prescribed real-indexed family of diffuse image laws on \(T\).

## 4. Finite cycles of predictions

On independent fields \(g^1,\ldots,g^k\) take \(k\) arbitrary families \(N^j_{\vec x}\) of null row tests indexed by \(\vec x\in T^k\). Then
\[
          \Pr\big[\exists\vec x\in T^k\
                  \forall j\in\{1,\ldots,k\}\quad
                     g^j_{x_j}\in N^j_{\vec x}\big]=0.         \tag{5}
\]
In particular each test can depend on every label in the configuration.

For \(k=1\) use AuC. Otherwise freeze the last field. Put \(C^k_{\vec y}=\{x:g^k_x\in N^k_{(\vec y,x)}\}\) for \(\vec y\in T^{k-1}\). By (4), coding finite tuples of reals by reals, almost surely all the following tests on one board are null,
\[
                   \widehat N^j_{\vec y}
                  =\bigcup_{x\in C^k_{\vec y}} N^j_{(\vec y,x)}
                       \qquad(1\le j<k,\ \vec y\in T^{k-1}).
\]
Now the initial \(k-1\) entries of any successful tuple give a shorter successful tuple using these tests. Apply induction and integrate.

Consequently on a **single** field (5) still holds for tuples of distinct labels. Separate those labels by pairwise disjoint basic clopens. For each of the countably many such configurations the restricted rows have the law of the respective independent fields restricted to those clopens, by a permutation of coordinates with unused independent padding. In particular the relation \(x\prec_g i\) given by \(g_x\in N_{i,x}\) almost surely has no finite cycles, since a shortest cycle would have distinct vertices.

For example read from each row its stream \(s_x\) on a fixed sequence of distinct addresses. Say \(x\prec_g i\) if \(s_x\) is uniquely definable over a fixed ground structure in a fixed countable language from \(x,i\) and finitely many ordinals of that structure. Ground predicates independent of the sample may be named in advance. For fixed \(x,i\), each formula and tuple of ordinal parameters singles out at most one real, whose row test is null. Their wellordered union is null. The conclusion applies. It does not settle infinite descending chains, countable bounds on the predecessor sets, or tests that read the complementary rows. Compare the stronger conclusion from the elementary axiom (earlier study outside this selection).

## 5. Certificates

Let \(K_i\) be any given family of null events on the **whole field**. At \(g\), a certificate for \(K_i\) is a countable \(B\subseteq T\) such that every field agreeing with \(g\) at all rows in \(B\) belongs to \(K_i\).

For every given family of samplers as above, almost surely in \(g\), simultaneously for every \(i,r\),
\[
             \Pr_Z(P_r(Z)\text{ contains a certificate for }K_i
                              \text{ at }g)=0.
\]
Indeed, in (2) replace hitting \(D\) by containing a certificate for fixed \(g,i\). One successful certificate in \(R_j\) survives the deletion by AuC at each row and the countability of this one certificate. In (3) take \(S_A=\{(n,i):h_A^n\notin K_i\}\). The full certificate is transferred on \(W_j\), so \(h_{B_\beta}^n\in K_i\). The rest of the proof is unchanged. In particular the same argument works for any class of allowed certificates such that the other masks almost surely miss **each fixed member** of that class.
