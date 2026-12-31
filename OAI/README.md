# OpenAI's Lean sources

Every file under `OAI/` (993 modules) is copied unchanged from
[openai/math](https://github.com/openai/math), directory `lean/OAI/`, at commit
`0364b3e06d1c3b91010358658966a9ae79491f15` (26 December 2026). They are licensed under the
Apache License 2.0 ([LICENSE](LICENSE)); the copyright and all credit for these files belong to
their authors at OpenAI.

They are the import closure of the three OpenAI theorems used here,

* `OAI.NumberTheory.Vojta.Geometry.heightSpec` (`Vojta/Geometry/Height/HeightAndCounting.lean`),
* `OAI.NumberTheory.Vojta.Geometry.countSpec` (same file),
* `OAI.NumberTheory.Vojta.Geometry.closedPointTruncatedBound` (`Vojta/Geometry/TruncatedBound.lean`),

together with the OpenAI modules that the proof in `AmicableBoundedOmega/` imports directly
(resolution of singularities, the arc argument, heights). They are built with the Lean
(v4.34.1) and Mathlib (`d13f23b`, tag `v4.34.1`) versions that openai/math pins, and with
OpenAI's option `autoImplicit = false`. No other file of openai/math is included.
