# Gaussian conditional distributions

Import `GaussianConditionalDistribution`. The namespace is
`ProbabilityTheory.GaussianConditionalDistribution`.

## Proved results

For jointly Gaussian finite vectors `X` and `Y`, set

\[
L = \operatorname{Cov}(Y,X)\operatorname{Cov}(X,X)^\dagger,
\qquad R=Y-LX.
\]

`canonicalKernel P X Y x` is the law of `L x + R`. The following are proved:

- `covariance_normal_equation`: the covariance normal equations hold for every inner
  inverse of the observation covariance. This uses zero-variance linear combinations,
  without a nonsingularity assumption.
- `canonical_residual_covariance_zero`: the canonical residual is uncorrelated with
  the observed vector. Joint Gaussianity then supplies independence.
- `hasCondDistrib_canonicalKernel`: the residual representation gives a regular
  conditional distribution of `Y` given `X`, allowing singular covariances,
  repeated observations, deterministic observations, and zero-dimensional vectors.
- `canonicalKernel_markov` and `canonicalKernel_gaussian`: every section is a Gaussian
  probability measure, including conditioning values outside the observed support.
- `integral_canonicalKernel` and `covariance_canonicalKernel`: its mean is
  `E[Y] + L (y - E[X])`, and its covariance is
  `Cov(Y,Y) - Cov(Y,X) Cov(X,X)† Cov(X,Y)`, as displayed in the paper.
- `regressionMap_tower` and `canonicalKernel_factorization`: canonical conditioning
  factors at every conditioning value, including off-support values.
- `continuous_canonicalKernel`: weak continuity in future vectors with continuous
  sample functions, with the past observations fixed.
- `canonicalFamily`: a joint kernel in an additional measurable family parameter
  and the observed value. All covariance and inverse operations are jointly measurable.
- `evaluationKernel`: the joint kernel of observed locations, future locations, and
  observed values for finite evaluations of a jointly measurable Gaussian process.
- `continuousMap_measure_eq_of_fdd`: finite-dimensional distributions determine finite
  Borel measures on the continuous-function space under the paper's assumptions.

The libraries use mathlib's existing Gaussian-process theory, Gaussian independence
criterion, compact-open evaluation measurability, and projective-limit uniqueness.
Kolmogorov's extension theorem is not needed to construct a process: the random
functions are already supplied.

## File order

1. `Kernel.lean`: independent-residual conditional kernels.
2. `Covariance.lean`: singular normal equations and the canonical coefficient.
3. `Vector.lean`: correctness of the canonical finite-vector conditional law.
4. `Moments.lean`: the paper's conditional mean and covariance formulas.
5. `RegressionTower.lean` and `Factorization.lean`: compatibility with successive conditioning.
6. `Parameterized.lean` and `RandomFunction.lean`: joint families and finite evaluation kernels.
7. `Continuity.lean`: Gaussian covariance continuity and weakly continuous conditional laws.
8. `ContinuousFunctions.lean`: Polish/Borel function spaces and uniqueness from finite laws.

## Gaussian corollary

`ProbabilityTheory.SequentialEvaluation.canonical_gaussian_plugin_consistent` in
`SequentialEvaluation/CanonicalGaussian.lean` proves Corollary 3.14
[paper:cor: gaussian case]. It allows a family
`f : Ω → ∀ n, C(𝕏 n, Fin (d n) → ℝ)` with varying location spaces and output
dimensions. Its hypotheses are measurability, joint Gaussianity of all scalar
evaluation coordinates, and the paper's conditional-independence condition on
the sequential locations. No nonsingularity or extra tail-regularity assumption
is added.

The kernels use a translated residual-law representation rather than mathlib's
`multivariateGaussian`, whose vectors carry a Euclidean-space wrapper. Their
Gaussianity and the paper's mean and covariance formulas are proved directly.

The proof follows the paper's sequential-disintegration argument. Two supporting
arguments are organized differently:

- Factorization uses the regression identity and independence of Gaussian
  residuals, instead of comparing the mean and covariance of a simulated joint law.
  The null-space argument proves the identity even off the conditioning support.
- Covariance continuity follows from bounded convergence for characteristic
  functions: the modulus at one recovers a Gaussian variance. Polarization gives
  cross-covariance continuity, and the residual representation gives weak continuity.
  This avoids a separate Gaussian convergence-in-`L²` theorem.

## Validation

From `lean/`, run `lake build` and `lake env lean Audit.lean`. The audit includes the
new inverse, vector-kernel, evaluation-kernel, and finite-dimensional uniqueness results.
No `sorry` proofs or additional axioms are used.
