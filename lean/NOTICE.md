# Third-party proof code

`ContinuousReformulation/ConicCaratheodory.lean` and
`ContinuousReformulation/ClosedCone.lean` are adapted from Shengyang Xu's
2024 Optlib files, at commit
`5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3`:

- https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean
- https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean

Their copyright notices are retained. The Apache-2.0 license is reproduced in
`third_party/optlib/LICENSE`.

Changes: ported to Lean/mathlib v4.34.0; namespaced declarations; generalized the
natural-number indices to arbitrary finite index types; generalized the ambient
Euclidean space to a real vector space (Carathéodory) or real normed space
(closedness); replaced the matrix-specific closedness argument by the closed
linear embedding of a finite-dimensional coefficient space; repaired proofs for
the current APIs. Both generalized results are checked by Lean as dependencies
of the project's Farkas lemma and KKT theorem.
