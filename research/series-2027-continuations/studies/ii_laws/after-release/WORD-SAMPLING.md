# A word sampling criterion and supported representatives

Research note UM21, 1 January 2027. Work in the actual symmetric classifier $M$ of Part IV over a CH ground, or in a sufficiently high usual classifier rank segment containing the data and old enumerations used below. Write $T=2^\omega$, $B=2^T$, $\Omega=\omega_1$, $U=2^\Omega$, and let $q$ be the prescribed full probability on $U$. An orientation chooses a direction on distinct pairs. Call a set a quotient of an oriented set if it is the range of a map on some subset of an oriented set. All probabilities are countably additive on the full power set. Compatibility means commutation on all tests with every unweighted fresh-extension law of UM16, on any support.

## 1. Sampling

Let $Z$ be a quotient of an oriented set. For a probability $\lambda$ on $Z$ whose null ideal is closed under wellordered unions, the following are equivalent.

1. $\lambda$ commutes with $q$.
2. $\lambda$ is compatible.
3. For some function $f:U\to Z$ one has $\lambda=f_*q$ on every subset of $Z$.

The implication from 1 to 2 uses the marked law theorem of TC3 with singleton first coordinate. The implication from 3 to 1 follows by self-commutation of $q$. For 2 to 3 apply UM20 over a support for the data. By uniqueness, $\lambda$ is its own commuting realization. It suffices to prove that every image in $Z$ of a fresh law admits sampling from $q$, retaining the weight and domain indicator as in UM20 §4. No selection of lifts on the whole of $Z$ is required.

In particular the equivalence applies to a self-commuting probability with condition 1, since self-commutation gives wellordered null closure. The image under **any** map into such a $Z$ of any probability satisfying the null condition and commuting with $q$ is therefore word-sampled. Both hypotheses pass to the image, and one can do the lifting on $Z$ even if the source law is not compatible.

## 2. Lifting one sampled point through a quotient

Take a surjection $p:I\to Z$ from an oriented domain. For a fresh law $\rho$ on a tuple $x$ and a map $a:x\mapsto a(x)\in Z$ there is a probability $\rho'$ on $I$ sampled from $q$ with
\[
                            p_*\rho'=a_*\rho.
\]
Include $p,I$ and its orientation, $Z,a$, and any defaults in a closed enlargement $C$ of the base. Take one fresh realization over the original base with all its extra raw positions and tags disjoint from this enlargement. Regard its literal extension by those data as an extension of $C$. Repeating it freshly over $C$ gives the original marginal $\rho$. For each outside test the countable list used in this repetition is also a legitimate list for the original frequency, avoiding the enlarged base as well.

Take one name $i\in I$ with $p(i)=a(x)$ in this realization. Use ccc mixing on an antichain in the choice ground, taking one symmetric name on each part. Enclose that name's support, the realization and $C$ in one larger small diagram. It may be ordered with the realization first after $C$, since its original memories are closed already. Use arbitrary additional raw positions as necessary. The orbit over $C$ of the entire new tuple gives a supported function of that tuple with value $i$, by IV local support. Use a fixed member of $I$ as default, included at the start.

Repeat the **larger** extension over $C$ as in UM16 §2, using disjoint copies of all added tags and added raw positions. At each copy the same orbit function gives a lift of its $a(x)$. Indeed the copies use the same declarations up to renaming, with exact memories preserved. These identifications extend by the matching and permutation argument of UM16. The frequency law of the whole tuple projects to the original law on $x$ by the same-list argument. Applying the orbit function gives $\rho'$ with the displayed identity and UM18 samples $\rho'$ by one word.

For weighted partial maps, retain the flag and nonnegative real weight by making the target a product with their oriented values. The product of finitely many oriented sets is oriented by first difference. Use the layer splitting and rejection argument of UM18 §4, setting the effective weight to zero when the flag is false. A countable mixture still uses only $\Omega$ bit slots. This completes §1.

More generally a compatible law with wellordered null closure on an arbitrary space $Y$ has the following lifting property. For every surjection $p:X\to Y$ there is a compatible law on $X$ projecting to the given one. In fact repeat the argument for its UM20 realization, replacing the oriented domain $I$ by $X$. An arbitrary image of a fresh law is compatible by substitution. No orientation was used for the lifting step itself. The lift obtained here is self-commuting by UM20's commutations among all weighted fresh images. It need not be given by a section of $p$.

## 3. Choosing representatives with the same support

Let $\nu$ be **any compatible** probability on a set $Y$. In this section wellordered null closure is unnecessary. Suppose $\nu,Y$ and a class $c$ of events modulo $\nu$-null symmetric difference have common support $d$. Then $c$ has a representative with that very support.

Indeed choose a representative $E$ with enlarged support by ccc mixing and let $e$ be the code of the extra graphs and raw positions. The orbit of $(e,E)$ over $d$ yields a family $E_u$ supported on $d$, using empty default outside the proper domain, by UM20 §4. Let $\rho$ be the unweighted fresh law of the extended tuple over $d$. Each renamed copy gives a member of the same class $c$, since that class is fixed, and the fresh indicator frequency gives $\rho\{u:E_u\in c\}=1$. Set
\[
                    F=\{y:\rho\{u:y\in E_u\}>1/2\}.
\]
This event has support $d$. Interchanging $\rho$ and $\nu$ on $y\in E_u\triangle E$ gives $\nu(F\triangle E)=0$.

The assertion holds on any supported gate. The chosen mixed representatives for a wellordered list of classes can all be treated in the choice ground. The resulting $F$'s have the same support and form an actual simultaneous family in the classifier. With wellordered null closure, UM20 §4 therefore gives
\[
       \text{every wellorderable subset of the measure algebra
                         of $\nu$ has size at most $\Omega$.}
\]
This bound uses **no initial list of representatives**. It applies in particular to every law in §1, every weighted fresh realization in UM20, and the prescribed board law. For a self-commuting competing law on boards without compatibility, the averaging in §3 may interchange the two orders illegitimately. We do not assert the bound there.

There is also a joint representative statement. If $x$ is the entire tuple of a fresh extension over a base supporting $Y,\nu$ and a map $a$ into the measure algebra of $\nu$, then $a(x)$ has a representative supported on the base and that tuple. The orbit table gives a joint predicate $R(x,y)$ representing $a(x)$ almost surely for that tuple's fresh law. Use the preceding argument at one realization and rename over the base. The resulting assertion about the sections holds by fresh frequencies. This works for the distinguished sample and the raw word, with their original tuples as parameters. It makes no assertion for a quotient of the tuple without its witnessing data. In the distinguished sample case take empty raw declarations and display that sample in the support, as in QM7 §3.

## 4. A qualification about wellordered unions

Compatibility alone does not in general imply word sampling, even on ordinals. For example, suppose the choice ground has a measurable cardinal $\zeta$ larger than the cardinality of the forcing probability algebra. Work in the full classifier. The ground $\zeta$-complete nonprincipal ultrafilter on $\zeta$ generates a $\zeta$-complete ultrafilter even in the full generic extension.
Indeed for a name for a sequence of $<\zeta$ subsets of $\zeta$, take the length to be a fixed ground ordinal on the piece in question. Partition the indices $\alpha<\zeta$ by the vectors of Boolean coefficients of membership of $\alpha$ in those names. There are fewer than $\zeta$ such vectors by the strong limit property and regularity in the ground. Some cell belongs to the old ultrafilter. In the extension each set on the list contains or misses that same cell. This proves both the ultrafilter assertion and completeness. The generated filter restricted to the symmetric model is internal there by definition from the old ultrafilter.

Every fresh tuple space here has cardinality $<\zeta$ in the full extension. Indeed the real names are bounded in number by the number of countable sequences from the forcing algebra, and a board name can be specified by a Boolean table on those real names. Thus a set-sized collection of $<\zeta$ names covers all boards, by the same strong limit bound. For a relation between $\zeta$ and a tuple, intersect in the full extension the chosen measure-one sides of its sections over all tuple inputs. On the resulting measure-one set the whole row is constant. This proves commutation in the classifier as well. Hence the zero-one ordinal probability is compatible, but its null singletons cover it in a wellordered union. It cannot be a pushforward of $q$. The example is conditional on the indicated larger ground cardinal.

## Inputs

```
16f6ebdeaee0b8de1c5816079efc21d9d2d6ef7c60aeaef6c90fc1bcba126bc5  UM16 COMMUTING-REALIZATIONS.md
b04d8d3d60795dd37b25a851b8792444d1dfae13f16859a712d5b96a13e719cc  UM18 ORIENTED-SAMPLERS.md
8eaa44e9fcde478ff4d56986b26fe6793e00e3fc5076e8e672cecfe652d1e112  UM20 ARBITRARY-REALIZATIONS.md
2e8b1e3055034b5f6ae6f776e278e199203ae5b89576f3d8351d43f670158f4c  TC3 ROWS-OF-TAGS.md
fb3049f54962aaa1e9ca8afc0ce4804f8a06270920071c9aee89ea852ab6d101  QM7 JOINT-REPRESENTATIVES.md
61cb2785950e748f072bd31756efa561ed1fa5f417d4a9a0b02157c64a49fd28  IV pure.tex
af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a  IV model.tex
```
