# The prescribed law survives wellorderable forcing that preserves the boards

30 December 2026. Use \(M,N,T,K,\mu,v\) as in [the old inner measure calculation](scfa-homogeneity-transfer-the-prescription-is-exactly-the-old-inner-measure.md). Thus \(M\) is the full classifier of the universal-sentence manuscript, \(N\) has ZF and dependent choice on subsets of \(K\), and the two models have the same reals and boards. The application of wellordered completeness to the list of **all** null sets among the decisions is related to [the forcing obstruction over a determinacy ground](no-intermediate-model-by-wellorderable-forcing.md).

**Theorem.** Suppose that each event \(E\) in \(N\) is a union of a subfamily of a wellordered family of events in \(M\). Explicitly there are an ordinal \(\lambda\) and a list \((A_\xi:\xi<\lambda)\in M\), possibly depending on \(E\), such that
\[
                       E=\bigcup_{\xi:\ A_\xi\subseteq E} A_\xi.    \tag{1}
\]
Then \(N\models\Phi\), and the prescribed law in \(N\) is the completion of the old law on its new events.

In particular, it suffices that **each individual event of \(N\)** belong to some extension of \(M\) by a set forcing wellorderable in \(M\). Neither a common extension for all events nor preservation of boards by those further extensions is required. For a forcing name \(\dot E\) use the old family
\[
                 A_q=\{x\in K:q\Vdash\check x\in\dot E\}.
\]
The decisions in the relevant generic filter show (1), using that \(E\) itself consists solely of old boards. The generic filter is not needed in \(N\). In particular the theorem applies to the full forcing extension when it has the stated board and choice properties.

## 1. Old upper and lower bounds

Fix \(E\) and an old list as in (1). Let
\[
                 p=\sup\{\mu(A): A\subseteq E,\ A\in M\}.
\]
The countable basis-code argument in §2 of the old inner measure calculation gives a **single old** \(B\subseteq E\) with \(\mu(B)=p\). For each \(\xi\) with \(A_\xi\subseteq E\), also \(B\cup A_\xi\) is an old subset of \(E\). Consequently \(\mu(A_\xi\setminus B)=0\). Form in \(M\)
\[
             C=\bigcup\{A_\xi\setminus B:
                         \xi<\lambda,\ \mu(A_\xi\setminus B)=0\}.
\]
This is null by wellordered completeness, which follows from self-Fubini by comparing the first covering indices of two samples. The definition uses only the old list, \(B\) and the old law. Now \(B\subseteq E\subseteq B\cup C\) by (1). The completion theorem applies and gives every required law property other than autonomous completeness.

## 2. Autonomous completeness on arbitrary new families

Use a partition \(D_t\) of the addresses into disjoint blocks labelled by \(t\in T\), permitting empty blocks. The family of blocks and its label map are old by board coding. Any partition of the real addresses into classes has such a labelling by the classifier's continuum partition principle in \(M\). The partition is itself given by a relation on reals and hence old. Unused positions may be made singleton blocks, and an event supported on no positions is either empty or full. This covers the class-repetition convention for \(\Phi\) without choosing representatives.

Suppose the family of null events \((E_t:t\in T)\) in \(N\) has \(D_t\) as supports. The relation \(E=\{(t,x):x\in E_t\}\) packs into one event on \(K\) by a fixed injection of \(T\times K\) into \(K\), using a countable address list for the stream and a further copy of all addresses for the board. Thus there is an old wellordered family of relations \(A_\xi\subseteq T\times K\) as in (1), using preimages under the injection.

In \(M\) define
\[
 \begin{split}
 B_{\xi,t}
   &=\{y\in K:\exists x\in K\
            [(t,x)\in A_\xi \ \land\
                        x\restriction D_t=y\restriction D_t]\},\\
 U_\xi&=\bigcup_{t\in T} B_{\xi,t}.
 \end{split}
\]
Each \(B_{\xi,t}\) is supported on the right block, even when the original \(t\)-section of \(A_\xi\) was not. Whenever \(A_\xi\subseteq E\), we have \(B_{\xi,t}\subseteq E_t\) by support. Hence every \(B_{\xi,t}\) is old-null for such a \(\xi\). By old autonomous completeness \(U_\xi\) is old-null. Therefore
\[
                    \bigcup_t E_t
                      \subseteq\bigcup_{\xi:\mu(U_\xi)=0}U_\xi .
\]
On the right we have an old wellordered union of old null sets. It is old-null and remains null in \(N\). This proves the theorem.

## 3. What an application needs

Among same-board extensions of a full classifier with the stated choice, a failure of the prescribed axiom requires a new event belonging to **no** wellorderable set-forcing extension of that classifier. The event might be a whole incidence relation. It does not suffice to check separately that each member of an autonomous family comes from some such extension. The theorem makes no claim about the elementary presentation axiom on the added predicates. Since the two models have identical lower sorts, properties witnessed solely by a board and verified over those sorts agree already.
