# Original Borel replay materials

The [dated output folder](https://github.com/elliotglazer/prognostics/tree/07d67339c0e4601ef35cef5a06451d22f65e6686/research/study-2026-12-29/outputs) held the two programs **beside** the Borel project ZIP. Both are general to the Prognostics namespace. They are included here without editing them or changing the original ZIP. Both use the same Lean toolchain as the library.

| Source | Upstream Git blob | SHA-256 |
|---|---|---|
| [AuditAll.lean](AuditAll.lean) | `ff766eba52b1a9449e2310e5c979e57a9d9c2a6f` | `a3faa6e7029494ed01a81b1575f05f357414c795f5f9047ffc33ea26e821a7c9` |
| [ReplayLibrary.lean](ReplayLibrary.lean) | `525e057df885ead30bfd87d75b8a5fb8c3d06819` | `32ef58220daeeda1e01c6ab332c3d712f40dfd173c82f216f78f38316fec182b` |

The first program computes axiom dependencies, including for private declarations. It disables the timeout on its diagnostic traversal. It does not modify library theorems. The second reads the compiled library, rejects newly declared axioms, checks repeated names and replays the safe constants over a freshly loaded environment of the external dependencies. It checks additional proof terms of repeated statements under fresh names if needed.

## Historical extract

The following is an edited extract of [Audit-results.md, lines 53–63](https://github.com/elliotglazer/prognostics/blob/07d67339c0e4601ef35cef5a06451d22f65e6686/research/study-2026-12-29/outputs/Audit-results.md#L53-L63). Only the relative ZIP link changed. The rest of the original report concerns other projects or their combined build. The upstream file has Git blob `dcb6f4a61258ec786fb723fa5826e474a7ca0766` and SHA-256 `d0c5ba1cbdc00768c3dfa17e7f7cecea1d80210a0ebaa8dec8dfebaaeaf08650`. The original lines including the final LF have SHA-256 `b281d14f67d272ee49e034243e4a499fbd1a321d4a2a210e99f8925605deb950`. For this edition's own checks see the [current record](../../COMPUTATIONS.md).

---

## Borel characterization

The [Borel library](../../../BorelPrognostics.zip) proves `prognostic_iff`. Every Borel prognostic ranks Borel events by comparison of Bernoulli probabilities for a unique admissible bias. The converse and the bijection `bernoulliEquiv` are also verified.

SHA-256 `6f17a2e14812b73ed70be08f1ebe326885d6b0c18630e65849363de7627a6683`

```
Checked 1583 declarations in 95 project modules. Axioms used [Quot.sound, Classical.choice, propext]
Replaying 1576 constants (including 0 additional proof terms) from 95 modules
Kernel replay passed. Theorem entries 1238, including 7 repeated statements. Unsafe or partial entries skipped by the kernel 2.
```
