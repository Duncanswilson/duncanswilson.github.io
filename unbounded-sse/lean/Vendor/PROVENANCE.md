# Vendored flag geometry

The files in `DegreeDiameter/` are from
<https://github.com/woutercvb/wewantmoore>, retrieved from its default branch
on 8 December 2026. They are distributed under Apache License 2.0; the full
upstream license is included as `LICENSE` in this directory.

They formalize results from W. Cames van Batenburg and S. Korsky,
*Asymptotically attaining the Moore bound* (2026). They do not assert that
the polarity-folded graphs in this project are sum-swap equilibria.

Original Git blob IDs:

| File | Git blob |
|---|---|
| CommonBasis.lean | 988f49974deee554a81e55ee55459be9bd80860e |
| OddEvenRoute.lean | ecc51ce2b133d83d7223cd5cd17d76c40f6f5b95 |
| Lemma21.lean | 4e12b74c83f9979ac814f1598a5de4b3a73ab300 |
| HalvedFlags.lean | ec1d8cbb192f2cc9dcf5cb1ff262d4333bd3cc29 |
| FlagEnumeration.lean | cfc9b8701bf907728807c35cc3684be6d56447cd |
| CompletionCount.lean | df0fde88fb8410e9907f0cc5e3a00ab06a632f25 |
| ExactOrder.lean | 7f40d1be9359840a36961e6d9c8c39012bb07200 |
| FlagSpace.lean | 915d840ff5dd67deadac82cdbe258a4966b8b8a5 |

Local changes: project-local imports now have the `Vendor.` prefix. The
mathematical statements and proofs are preserved, except for any explicitly
recorded compatibility edits needed by Lean/Mathlib 4.33.0.

Compatibility edit in `ExactOrder.lean`: a proof-local `letI` was changed to
`let` to follow Lean 4.33's style checker. The declared type and value are
unchanged.

New bridge modules in `Geometry/` identify the actual half-flags used by the
sum-swap construction with complete flags and transfer the alternating routes
to the polarity-folded graph. These bridge proofs are not part of upstream.
