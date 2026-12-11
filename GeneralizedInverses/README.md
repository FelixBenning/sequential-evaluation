# Generalized inverses

Import `GeneralizedInverses`. The declarations use the namespace `GeneralizedInverses`.
This is a Lake library beside `SequentialEvaluation`, in the same pinned Lean project.

The algebra follows Ben-Israel and Greville, *Generalized Inverses: Theory and
Applications*, second edition (2003). It concerns singular and rectangular matrices.

| Book result | Lean declaration |
| --- | --- |
| Chapter 1, equations (1)-(4), p. 40 | `IsInnerInverse`, `IsOuterInverse`, `IsLeftHermitian`, `IsRightHermitian` |
| Chapter 1, Theorem 1: existence of inner inverses | `exists_innerInverse` |
| Chapter 1, Lemma 1: associated idempotents and conjugate transpose | `IsInnerInverse.left_idempotent`, `right_idempotent`, `conjTranspose` |
| Chapter 1, Exercise 1: Moore-Penrose uniqueness | `IsMoorePenroseInverse.unique` |
| Chapter 1, Theorems 3 and 4: Gram construction and existence | `exists_leftHermitian_reflexive`, `combine_moorePenrose`, `exists_moorePenroseInverse` |
| Chapter 2, Corollary 1, p. 52: full affine family of inner inverses | `isInnerInverse_iff_parameterize` |

`innerInverse` chooses an element of the generally nonunique family of inner inverses.
`moorePenrose` chooses the unique inverse satisfying all four Penrose equations.
The existence proof uses mathlib's linear-map splitting results and Gram-matrix
identities; it does not assume the existence of a generalized inverse.

To write the Moore-Penrose inverse as `A†`, enable its notation scope:

```lean
open scoped GeneralizedInverses
```

Enter `†` by typing `\dagger` in the Lean editor. The notation has the same
precedence as conjugate transpose: `(A * B)†` inverts the whole product,
whereas `A * B†` applies the inverse to `B`. The defining function and the
theorem names, such as `moorePenrose_spec`, remain available under their names.

The four-equation characterization and uniqueness apply over fields with an appropriate
star operation. Moore-Penrose existence additionally uses a star-compatible order,
covering real matrices and complex matrices with the `ComplexOrder` scope.

`measurable_moorePenrose` proves Borel measurability on all finite real matrices,
including rank changes. This proof uses the measurable graph of the four equations
and the standard Borel measurable-inverse theorem, rather than a regularization limit.

`Properties.lean` proves conjugate-transpose compatibility, Hermitian symmetry,
commutation with a Hermitian matrix, and annihilation of its null space. These
support the regression and pointwise factorization identities in
`GaussianConditionalDistribution`, used by the proved adaptive Gaussian corollary.
