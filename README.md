# Borel prognostics and Bernoulli probability

[21-page manuscript](borel-prognostics.pdf) · [TeX](borel-prognostics.tex) · [Project scope](PROJECT.md)

The manuscript proves that section preorders on codable Borel events are unanimous comparisons over unique sets of Bernoulli biases. Weak independence and nontriviality together select one bias.

## Lean project

- [Original archive](BorelPrognostics.zip) and [build instructions](BorelPrognostics/README.md)
- [Definitions](BorelPrognostics/Prognostics/Borel/Basic.lean), [main theorems](BorelPrognostics/Prognostics/Borel/Characterization.lean) and [sample use](BorelPrognostics/Example.lean)
- [Source audit commands](BorelPrognostics/AuditBorel.lean) and [original check record](BorelPrognostics/Verification.txt)

This is the original Lean release for the earlier Borel theorem. It uses ordinary Mathlib measurable sets and classical choice. The choice-free claim about codable events in the supplied manuscript is a separate proof obligation.

**Private intake.** The attached PDF and the TeX rebuild agree in extracted text and all 21 page images. The original 103 Lean project files have been checked against the ZIP and its internal checksums. The Protocol A audit is in progress.
