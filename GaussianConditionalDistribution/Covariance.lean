module

public import GeneralizedInverses
public import GaussianConditionalDistribution.Kernel
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Singular covariance normal equations. The kernel of the covariance matrix is
annihilated by every cross-covariance row. Thus an inner inverse suffices for the
regression equations; the Moore-Penrose inverse fixes the canonical extension. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Matrix GeneralizedInverses
open scoped ENNReal ProbabilityTheory GeneralizedInverses

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cross-covariance matrix; using the same vector twice gives its covariance matrix. -/
noncomputable def crossCovariance (P : Measure Ω) (Y : Ω → (κ → ℝ)) (X : Ω → (ι → ℝ)) :
    Matrix κ ι ℝ := fun j i ↦ cov[fun ω ↦ Y ω j, fun ω ↦ X ω i; P]

/-- A zero-variance linear combination has zero covariance with every square-integrable variable. -/
lemma crossCovariance_annihilates_ker {X : Ω → (ι → ℝ)} {Y : Ω → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : MemLp Y 2 P)
    (v : ι → ℝ) (hv : crossCovariance P X X *ᵥ v = 0) :
    ∑ i, cov[Y, fun ω ↦ X ω i; P] * v i = 0 := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i, v i * X ω i
  have hw : ∀ i, MemLp (fun ω ↦ v i * X ω i) 2 P := fun i ↦ (hX i).const_mul _
  have hZ : MemLp Z 2 P := by
    simpa only [Z, Finset.mem_univ, true_implies] using
      (memLp_finsetSum Finset.univ (fun i _ ↦ hw i))
  have hvar : Var[Z; P] = 0 := by
    rw [← covariance_self hZ.aemeasurable]
    change cov[fun ω ↦ ∑ i, v i * X ω i, fun ω ↦ ∑ i, v i * X ω i; P] = 0
    rw [covariance_fun_sum_fun_sum hw hw]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    have heq : (∑ i, ∑ j, v i * (v j * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])) =
        ∑ i, v i * (crossCovariance P X X *ᵥ v) i := by
      simp only [crossCovariance, Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hv]
    simp
  have hz := ae_eq_integral_of_variance_eq_zero hZ hvar
  have hc : cov[Y, Z; P] = 0 := by
    unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with ω hω
    rw [hω]
    simp
  change cov[Y, fun ω ↦ ∑ i, v i * X ω i; P] = 0 at hc
  rw [covariance_fun_sum_right hw hY] at hc
  simp only [covariance_const_mul_right] at hc
  simpa only [mul_comm] using hc

omit [Fintype κ] in
/-- The covariance normal equations remain valid for every inner inverse, including
when observations are redundant or deterministic. -/
theorem covariance_normal_equation {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    {G : Matrix ι ι ℝ} (hG : IsInnerInverse (crossCovariance P X X) G) :
    crossCovariance P Y X * G * crossCovariance P X X = crossCovariance P Y X := by
  classical
  let A := crossCovariance P X X
  let B := crossCovariance P Y X
  have hz : A * (1 - G * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, sub_self]
  have hb : B * (1 - G * A) = 0 := by
    ext j k
    let v : ι → ℝ := fun i ↦ (1 - G * A) i k
    have hv : A *ᵥ v = 0 := by
      ext i
      exact congrFun (congrFun hz i) k
    exact crossCovariance_annihilates_ker hX (hY j) v hv
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hb
  simpa only [A, B, Matrix.mul_assoc] using hb.symm

/-- The canonical regression coefficient uses the Moore-Penrose covariance inverse. -/
noncomputable def regressionMap (P : Measure Ω) (X : Ω → (ι → ℝ)) (Y : Ω → (κ → ℝ)) :
    (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  (crossCovariance P Y X * (crossCovariance P X X)†).mulVecLin.toContinuousLinearMap

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- Covariance matrices are Hermitian, including when some coordinates have zero variance. -/
lemma crossCovariance_self_isHermitian (X : Ω → (ι → ℝ)) :
    (crossCovariance P X X).IsHermitian := by
  ext i j
  simp [crossCovariance, Matrix.conjTranspose_apply, covariance_comm]

omit [Fintype κ] [IsProbabilityMeasure P] in
/-- The canonical regression coefficient annihilates every zero-variance direction. -/
lemma regressionMap_eq_zero_of_covariance_mulVec_eq_zero
    (X : Ω → (ι → ℝ)) (Y : Ω → (κ → ℝ)) {v : ι → ℝ}
    (hv : crossCovariance P X X *ᵥ v = 0) : regressionMap P X Y v = 0 := by
  change (crossCovariance P Y X * (crossCovariance P X X)†) *ᵥ v = 0
  rw [← Matrix.mulVec_mulVec,
    moorePenrose_mulVec_eq_zero (crossCovariance_self_isHermitian X) hv,
    Matrix.mulVec_zero]

/-- The canonical Gaussian conditional kernel, represented as a translated Gaussian residual.
The chosen coefficient is `Cov(Y,X) Cov(X,X)†`; singular observation covariances are allowed. -/
noncomputable def canonicalKernel (P : Measure Ω) (X : Ω → (ι → ℝ)) (Y : Ω → (κ → ℝ)) :
    Kernel (ι → ℝ) (κ → ℝ) :=
  affineKernel (regressionMap P X Y)
    (P.map (fun ω ↦ Y ω - regressionMap P X Y (X ω)))

end ProbabilityTheory.GaussianConditionalDistribution
