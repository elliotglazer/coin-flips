# Part II D9. Follow-up on chain continuity and Lebesgue measure

Mathematical review, 1 January 2027. Companion to LEBESGUE-D8-CHECK.md. All fifteen source hashes matched the D9 list. Eleven files are unchanged from D8.

* The opening of §15 now states the missing general closure for arbitrary real-indexed unions. This resolves the only wording issue recorded in the D8 review.
* The abstract's null-ideal determination assertion and the reconstruction in reflection.tex 61–74 are correct. For an arbitrary board law, row indicators of a fixed event have independent finite distributions by the section identities. The variance bound along the squares and interpolation in trials.tex 71–79 and 229–236 apply with the law of that event. The frequency test therefore has null complement at the true mass. Distinct limiting frequencies define disjoint events. Two disjoint events cannot both have null complement, even by finite additivity alone. Only one event is fixed at a time.
* The introduction to Lemma 4.1 and §5.4 now explicitly include finite additivity in the application, the union of an interval cover and the initial finite additivity of the interleaved probability. All prior mathematical checks apply. In §5.4 the reference at line 51 invokes the integral definition, and the one at line 84 supplies countable additivity.
* The added final paragraph of §5.4 is correct. If a countable sequence of countable ordinals is cofinal in the first uncountable ordinal, countable choice for sets of reals gives one real well-order code for each ordinal. The unique collapsing isomorphisms give simultaneous enumerations, contradicting uncountability by integer pairing. The cited finite-support Theorem 1.1 of *Lebesgue measurability and a charge on the integers*, v1.1.0, explicitly gives universal interval-cover measurability and countable cofinality of the first uncountable ordinal. I checked its statement and the definition of LM in the listed manuscript. I did not re-audit the forcing construction. Finally the simultaneous bisection theorem in subsets.tex 9–41 rules out a Fubini measure on the real positions under LM. Its conclusion would give a subset of the unit interval of inner measure zero and outer measure one.

No open issue in these revisions. SHA-256 values follow.

```
c7317f61e498345e25040a0ea62c0fb51e32e651d95a8c6551ca9e580dfca24c  LEBESGUE-D8-CHECK.md
d59ba838be5ec901108507158af1fac1f6428f24b1f0711c988c44c54d64663b  history/D9/SOURCES.sha256
4a3f0d03597d692820a9aef94a7baa5c7bc3a093f067ee0e9f2b0c34fc2eab23  lebesgue.tex
efc85b142457c6b0785a989c09a8ac2a638eba587da9c8bbe370d99998b9540d  main.tex
ee579562be301768f4190dfa0365a63ae2aade15b6fa6d42a7f233674a5e94b0  patterns.tex
fe9bb0c02ba663d46abea163d49c4e01a63c7239c26d95c506aa7487f4c82ca1  reflection.tex
29d02b0303fb503d97ba43ef543434a2dba0388b6316f4001b5d6a9719a6cb1b  lm-charge/manuscript/charge-and-lebesgue-measurability.tex
```
