# Conditional diffuseness from orbit separation

Independent simplification of the proposed Paper II matching lemma, 1 January 2027. An orbit-separating marker for an infinite explicitly enumerated group already has the conditional diffuseness required in the bisection step. The marker need not be an independent Bernoulli process.

Let $J$ denote the invariant conditional expectation, $[Y]=J1_Y$, and let $b$ take values in binary streams. Suppose the values $b(gx)$ for distinct group elements are pairwise different on a conull invariant set. Fix $k\ge1$ and the first $k$ distinct group elements $g_1,\dots,g_k$. Let $D_n$ be the event that two of the corresponding length-$n$ prefixes coincide. Then $D_n$ decreases to a null set. For any word $s$ of length $n$ one has
$$
 \sum_{i=1}^k 1_{\{b(g_i x)\in[s]\}}\le 1+k1_{D_n}(x).
$$
Applying $J$ and using $J(g_i f)=Jf$ gives
$$
 \max_{s\in 2^n}[b^{-1}([s])]\le 1/k+[D_n].
$$
The right side tends almost surely to $1/k$ by bounded monotone convergence for $J$. First take the limsup in $n$ and then all $k$. All identities involve one specified countable list. Hence the maximum tends to zero almost everywhere. This proves condition (b) of the preliminary matching draft from condition (a). It removes any need to compute the conditional distribution of a marker in the translated action.

For a direct conditional bisection of any event $A$, use the left-to-right order of the level-$n$ cylinders. Take in each invariant fiber the longest initial list of cylinders whose intersection with $A$ has conditional mass at most $[A]/2$. Formally, the event that this length equals $i$ is invariant since all the prefix sums are invariant. Pasting these finitary selections on the invariant cells gives an event $A_n\subseteq A$ with conditional mass between $[A]/2-\max_s[b^{-1}([s])]$ and $[A]/2$. The choices are nested after discarding the countable list of exceptional identities, since each selected cylinder splits into two consecutive children and their weights add. Taking their union bisects $A$. No choice of points from the invariant fibers is used.
