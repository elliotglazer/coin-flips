# Box games in Paper II

Mathematical development and author check, 2 January 2027. This record covers the file `games.tex` at SHA-256 `b94999446469678d0d8440ca336c06fa1a73bca803c9652f9e9b2c206b5a8fd6`. All assertions are external ZF theorems. Within the internal theory the particular definitions of the fair law and of available classes must additionally be checked when applying them.

## Targets and dependencies

* BG1, splitting and fair terminal records. The hypotheses from Definition def:fubini are a full-domain fair board law and a set $S\cong S\times\omega$. The marginal identity for all injections follows by composing with one balanced injection and applying it twice. For $B=C\sqcup D\subseteq S$, an injection of $S$ can send $C$ to the first half and $D$ to the second, using the first half for all of $S\setminus B$ as well. This gives game:split with a product of the actual marginals. No countable-generation property or Fubini measure on the residual set is needed.
* BG2, game:fair. For any given set of legal terminal histories consider the event of membership and its intersection with a fixed pattern of successes and failures on $k$ predictions. For a rule with bound $d$, fixing all replies in its first batch gives two events of the same form over the complementary positions with bound $d-1$. First requests need no choice. A terminal test uses requests, values read, and the resulting prediction, with no correctness feedback. The two probabilities thus differ by the specified factor $2^{-k}$ even when the chosen positions vary. This uses integrals of measurable section masses on a full power set, never conditioning on singleton histories. Restricting to termination by round $d$, then taking the increasing limit, covers unbounded finite numbers of requests. No transfinite-round claim is used.
* BG3, game:team and game:streams. Sum the marginal probabilities of the success indicators. A promised integral score above the floor of the expectation contradicts the expectation bound. Equality in the guarantee is attainable by exhaustive guesses in disjoint groups of players. The stream corollary uses an injection of boxes times $\omega$ into $S$ and tests each finite prefix. Each player's probability vanishes, so Lemma law:ordinal (well-ordered null unions) applies for a specified well-ordered family. No family of countably many measure-zero exceptional sets must be chosen.
* BG4, game:collision. An ordinal not injecting in $T$ supplies duplicate rows. The first pair modulo eventual equality is invariant under finite column changes. The first duplicate need not be invariant. For $\mathcal U$, finite flips enumerate every eventual-equality class from the displayed row itself. Hence an ordinal list of these classes has well-orderable union via the actual table. The implicit class representatives would be problematic for a function whose values were merely abstract classes. The recursive construction stops below $\aleph(T)$ since the displayed representatives of distinct classes are distinct streams. At every earlier successor a new nonempty disjoint class is added. Thus the current argument differs from the earlier one at a repeated output. The only set-theoretic machinery here is ordinal recursion in ZF and Hartogs' observation that the order types of well-orders on subsets of $T$ form a set of ordinals, whose supremum of successors cannot inject in $T$.
* BG5, game:paradox. Each player first sees every table but its own, then hides precisely the column with the maximum threshold of the other tables. The invariant rule identifies the same ordered collision from the completed table as from temporary zeroes. The last request opens only the first row of the selected pair at that column. An erroneous prediction forces the omitted table to have a strictly larger threshold than every other table. Equal maxima produce no errors. The coding $\omega\cdot\beta+nj+i$ uses $0\le i<n$, $j\in\omega$. Since $\beta$ embeds in $T$, prefix codes embed $\beta+1$ and $(\beta+1)\times\omega$ in $T$. This proves the bound on the code for each $\beta$ separately. $T$ has disjoint clopen copies of itself for separately storing a set of streams and a number as a singleton.
* BG6, game:countably. Collect one two-dimensional array per row index and compare arrays modulo finitely many whole tables. Ignoring the player's own table preserves the common pair. Except in finitely many tables those two rows coincide on every column, giving threshold zero. In the exceptional tables, eventual equality of the common pair is unchanged by omission of one column, and a new local pair is obtained if necessary. The formulas make all these choices simultaneously. The ordinal construction needs only duplicate values. In the power set case, whole-array classes can be uncountable. The global recursion therefore uses $\mathcal P(T)$ and does not rely on membership in $\mathcal U$. Ordinary bijections between $\omega^k$ and $\omega$ for $0<k<\omega$ suffice for all array and label encodings. The countable layout uses a pairing of player and column numbers.
* BG7, law:obstruction. Injecting either $\aleph(T)$ or $\mathcal U$ into $S$ makes room for the three designated tables by countable replication. The previous game and BG3 contradict one another. For any point-null self-commuting total probability, the indicated well-orderable sets are null by Lemma law:ordinal. The quotient image of a saturated well-orderable set determines that set and is well-orderable using any one well-order of the source. These observations check all the inherited exclusions and supply the obstruction on $\mathcal P(T)$ for the next section.

## Attribution and earlier evidence

[Glazer, A choiceless box game paradox, arXiv:2211.10474v1](https://arxiv.org/pdf/2211.10474v1), §§2–5, Theorems 1–2, Lemma 1 and Proposition 2 were read for the game convention, collision recursion and two-level strategy. The dissertation [Interactions Among Principles of Choice, Forcing, and Measure Theory (2023)](https://dash.harvard.edu/server/api/core/bitstreams/a9e00aca-1b33-41ea-bba3-2b464566635d/content#page=16), Chapter 1, §§1.2–1.5 was also checked for the rules and the previous size comparison. These are attributions only. The manuscript proves the needed arguments here and does not assume a preprint theorem. No essential computation is used.

The direct collision obstruction in [Paper II v1.4.0, applications.tex lines 477–537](https://github.com/elliotglazer/coin-flips/blob/0d37fb0d28f9173a7ef0271d851462b01563cf40/papers/ii-full-domain/applications.tex#L477-L537) used the table to supply the necessary representatives. Its argument selects a pair independently of any finite set of columns. The new proof uses this same dependency to let one player compute a collision without seeing the target column. The induction in BG2 avoids any assumption on adaptive one-bit involutions. It uses only the section identity on each fixed split at the current reply. The binary version already suffices for the cardinal obstruction. The countable-player variant uses the stronger two-level argument to keep the thresholds bounded.

Checks of D2 against the Paper II v1.4.0 preamble, definitions, the statement of the chain lemma and bibliography used pdfTeX 1.40.27 with shell escape and automatic installation disabled. The test harness was the preamble through the start of the document, the title, the beginning of statements.tex up to the first theorem, the statement of law:ordinal from reflection.tex, this source and the original bibliography. Its SHA-256 is af9149b85e8d79af4ecddb2f77b4ce90b7e25a26d4860f50ca0d92237876d081. Two passes completed with no unresolved references or layout warnings. This is a section-level check. The assembled paper requires its own build.

## Earlier section states

The following reverse diffs preserve the first binary draft D0 and the stream extension D1. D2 states the sharp finite-list guarantee and makes the countably many player labels explicit. Starting at D2, apply the unified patches in order with LF endings. SHA-256 of D1 is c7f4938a2ea468d0eb77c5f79f3ee6f3d81b6a7f674e9b73eadf859ad438333d. SHA-256 of D0 is 5c12ac12018f34eda1cfe65f844abea663a41219841b9db6471d67ce8a6cf2d8.

```diff
--- D2/games.tex
+++ D1/games.tex
@@ -3,13 +3,13 @@
 Consider the box game of Glazer \cite{law:Glazer} with bits as
 values. A single arrangement of bits in the boxes is used for
 all players. The players agree on deterministic rules beforehand
-and receive no information about one another's play. In each round
-a player may open any set of still closed boxes, possibly infinite,
-and see the bits there. The next request may depend on the entire
-record of that player's requests and replies. After finitely many
-rounds the player names an unopened box and predicts its bit.
-A missing or illegal guess counts as a failure. The number of
-rounds may depend on the record.
+and receive no information about one another's play. In each round a player may
+open an arbitrary set of still closed boxes, possibly infinite, and
+see the bits there. The next request may depend on the entire record
+of requests and replies. After finitely many rounds the player names
+an unopened box and predicts its bit. A missing or illegal guess
+counts as a failure. We allow the number of rounds to depend on the
+record.
 
 \subsection*{The score under a Fubini measure}
 
@@ -52,21 +52,17 @@
 \end{proof}
 
 \begin{theorem}\label{game:team}
-Suppose the boxes embed in $S$. Each of $n$ players must predict
-the bits in $k$ distinct unopened boxes, with $n,k$ positive
-integers. If there are at least $k$ boxes, the largest number of
-players who can be guaranteed to get their entire prediction right
-is $\lfloor n/2^k\rfloor$. In particular three players cannot
-guarantee two correct single-bit predictions.
+If the boxes embed in $S$, no finite team of $n$ players can
+guarantee more than $\lfloor n/2\rfloor$ correct single-bit
+predictions. For a nonempty set of boxes this bound is attained.
+In particular three players cannot guarantee two correct predictions.
 \end{theorem}
 \begin{proof}
-Identify the boxes with their image and use its marginal. The
-expected number of successes is at most $n2^{-k}$ by
-Lemma~\ref{game:fair}, regardless of dependence between the players.
-To attain the bound, divide the team into as many groups of $2^k$
-as possible and let each group predict all $2^k$ patterns on the
-same fixed list of boxes, one pattern per player. Remaining players
-may guess arbitrarily.
+Identify the boxes with their image and use its marginal. Each player is correct with
+probability at most $1/2$ by Lemma~\ref{game:fair}. Consequently
+the expected score is at most $n/2$, regardless of dependence
+between the players. Pair off the players, letting the two in each
+pair give opposite predictions for the same fixed box.
 \end{proof}
 
 \begin{corollary}\label{game:streams}
@@ -162,7 +158,8 @@
 each $\beta<\aleph(T)$ even $\omega\cdot(\beta+1)$ injects
 into $T$ by coding an element of $\beta+1$ and a number with
 prefixes. No simultaneous injections are needed. For $\Pow(T)$
-use $I=\mathcal U$ and embed the boxes by coding a subset on streams
+use $I=\mathcal U$ and
+embed the boxes in $\Pow(T)$ by coding a subset on streams
 beginning in zero and the two integer labels by a singleton on
 streams beginning in one. Extra boxes may be ignored.
 \end{proof}
@@ -173,9 +170,8 @@
 contains a whole stream.
 \end{proposition}
 \begin{proof}
-Use tables indexed by $i\in\N$ with row set $I=\aleph(T)$
-or $\Pow(T)$, respectively. Pair the player and column numbers
-into one integer in the preceding encodings. A useful observation is
+Use the same layout with players $i\in\N$ and row set
+$I=\aleph(T)$ or $\Pow(T)$, respectively. A useful observation is
 that for any equivalence relation on $T$, given one member of $T$
 for each index in $I$, we can select two distinct indices with
 equivalent values using only their classes. On $\aleph(T)$ take
```

```diff
--- D1/games.tex
+++ D0/games.tex
@@ -2,8 +2,8 @@
 
 Consider the box game of Glazer \cite{law:Glazer} with bits as
 values. A single arrangement of bits in the boxes is used for
-all players. The players agree on deterministic rules beforehand
-and receive no information about one another's play. In each round a player may
+all players. The players agree on their rules beforehand and receive
+no information about one another's play. In each round a player may
 open an arbitrary set of still closed boxes, possibly infinite, and
 see the bits there. The next request may depend on the entire record
 of requests and replies. After finitely many rounds the player names
@@ -27,7 +27,7 @@
 In particular the formula holds when a part is empty or finite.
 
 \begin{lemma}\label{game:fair}
-Allow a player to name a finite ordered list of $k$ distinct unopened
+Allow a player to name an ordered list of $k$ distinct unopened
 boxes in $B$ and predict all their bits. For any specified set of
 terminal records with a legal list and prediction, the probability
 of obtaining such a record and a prescribed pattern of correct
@@ -52,32 +52,17 @@
 \end{proof}
 
 \begin{theorem}\label{game:team}
-If the boxes embed in $S$, no finite team of $n$ players can
+If the set of boxes embeds in $S$, no team of $n$ players can
 guarantee more than $\lfloor n/2\rfloor$ correct single-bit
 predictions. For a nonempty set of boxes this bound is attained.
 In particular three players cannot guarantee two correct predictions.
 \end{theorem}
 \begin{proof}
-Identify the boxes with their image and use its marginal. Each player is correct with
+Use the marginal on the given boxes. Each player is correct with
 probability at most $1/2$ by Lemma~\ref{game:fair}. Consequently
 the expected score is at most $n/2$, regardless of dependence
 between the players. Pair off the players, letting the two in each
 pair give opposite predictions for the same fixed box.
-\end{proof}
-
-\begin{corollary}\label{game:streams}
-Suppose that the boxes embed in $S$ and each hides a whole stream
-in $T$. For any fixed well-ordered family of players predicting
-one stream each, there is a common arrangement on which every
-player fails.
-\end{corollary}
-\begin{proof}
-Give each box a disjoint sequence of bits using $S\cong\N\times S$.
-Run the strategy by reading entire sequences on request. For a
-given player, success requires the correct prediction of the first
-$k$ bits of the chosen stream. This has probability at most $2^{-k}$
-for every $k\ge1$ by Lemma~\ref{game:fair}. The union of the
-success events is null by Lemma~\ref{law:ordinal}.
 \end{proof}
 
 \subsection*{A collision that survives a missing column}
@@ -142,7 +127,7 @@
 let $a_i,b_i$ be the selected pair and let $r_i$ be the least
 integer from which the two rows agree.
 
-In the first round player $i$ opens all other tables and computes
+In the first round player $i$ opens all tables except table $i$ and computes
 \[
                         k_i=\max_{j\ne i}r_j .
 \]
@@ -154,49 +139,11 @@
 can cause failure.
 
 For $\aleph(T)$ use the ordinal case of Lemma~\ref{game:collision}
-and code $(i,\beta,j)$ by $\omega\cdot\beta+nj+i$. Indeed for
-each $\beta<\aleph(T)$ even $\omega\cdot(\beta+1)$ injects
-into $T$ by coding an element of $\beta+1$ and a number with
-prefixes. No simultaneous injections are needed. For $\Pow(T)$
-use $I=\mathcal U$ and
+and the fact that an infinite well-ordered cardinal absorbs
+countably many copies. For $\Pow(T)$ use $I=\mathcal U$ and
 embed the boxes in $\Pow(T)$ by coding a subset on streams
 beginning in zero and the two integer labels by a singleton on
 streams beginning in one. Extra boxes may be ignored.
-\end{proof}
-
-\begin{proposition}\label{game:countably}
-On either $\aleph(T)$ or $\Pow(T)$ boxes, countably many players
-can guarantee at most one error in three rounds even when each box
-contains a whole stream.
-\end{proposition}
-\begin{proof}
-Use the same layout with players $i\in\N$ and row set
-$I=\aleph(T)$ or $\Pow(T)$, respectively. A useful observation is
-that for any equivalence relation on $T$, given one member of $T$
-for each index in $I$, we can select two distinct indices with
-equivalent values using only their classes. On $\aleph(T)$ take
-the first such pair. On $\Pow(T)$ use the recursion of
-Lemma~\ref{game:collision}, since every union of classes is an
-available index. As before, the actual values would inject
-$\aleph(T)$ into $T$ if the recursion did not stop.
-
-Apply this observation twice as in
-\cite[\S4, Theorem~2]{law:Glazer}. For each $a\in I$ collect row
-$a$ over all tables into an array in $T^{\N\times\N}\cong T$.
-First select a common pair $a,b$ whose rows agree identically in
-all but finitely many tables, using this equivalence of arrays.
-The choice is unchanged on replacing one entire table.
-
-In each table $i$ use $a,b$ if the two rows there agree eventually.
-Otherwise select a local pair by the same observation with
-eventual equality in $T^\N\cong T$. The threshold $r_i$ for the
-chosen pair is zero outside finitely many tables. Hence
-$k_i=\max_{j\ne i}r_j$ exists. After opening all other tables
-player $i$ knows the common pair and $k_i$. Opening the rest of
-table $i$ except column $k_i$ determines which pair to use and
-identifies both its rows, since the missing column cannot affect
-eventual equality. The last opening, prediction and strict maximum
-argument are unchanged.
 \end{proof}
 
 \begin{corollary}\label{law:obstruction}
```
