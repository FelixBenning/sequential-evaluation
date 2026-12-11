module

public import GaussianConditionalDistribution.Covariance

/-! Canonical Gaussian conditional distributions of finite vectors, including
singular conditioning covariances. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Matrix GeneralizedInverses
open scoped ENNReal ProbabilityTheory GeneralizedInverses

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The covariance-inverse regression residual is a Gaussian vector. -/
lemma canonical_residual_gaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasGaussianLaw (fun ω ↦ Y ω - regressionMap P X Y (X ω)) P := by
  exact hXY.map_fun (ContinuousLinearMap.snd ℝ _ _ -
    (regressionMap P X Y).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The canonical conditional kernel is a probability kernel at every conditioning value. -/
theorem canonicalKernel_markov (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    IsMarkovKernel (canonicalKernel P X Y) := by
  have := (canonical_residual_gaussian hXY).isGaussian_map
  unfold canonicalKernel
  infer_instance

omit [IsProbabilityMeasure P] in
/-- Every section of the canonical kernel is Gaussian, also at conditioning values outside
the support of the observed vector. -/
theorem canonicalKernel_gaussian (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (x : ι → ℝ) : IsGaussian (canonicalKernel P X Y x) := by
  have := (canonical_residual_gaussian hXY).isGaussian_map
  unfold canonicalKernel
  infer_instance

/-- The covariance normal equations make the canonical residual uncorrelated with the
observed vector. No positive-definiteness assumption is needed. -/
lemma canonical_residual_covariance_zero
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    ∀ i j, cov[fun ω ↦ X ω i,
      fun ω ↦ (Y ω - regressionMap P X Y (X ω)) j; P] = 0 := by
  let M := crossCovariance P Y X * (crossCovariance P X X)†
  have hx : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ (hXY.fst.eval i).memLp_two
  have hy : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P := fun j ↦ (hXY.snd.eval j).memLp_two
  have hn := covariance_normal_equation hx hy
    (moorePenrose_spec (crossCovariance P X X)).inner
  intro i j
  have hw : ∀ k, MemLp (fun ω ↦ M j k * X ω k) 2 P := fun k ↦ (hx k).const_mul _
  have hm : MemLp (fun ω ↦ ∑ k, M j k * X ω k) 2 P := by
    simpa using memLp_finsetSum Finset.univ (fun k _ ↦ hw k)
  change cov[fun ω ↦ X ω i, fun ω ↦ Y ω j - ∑ k, M j k * X ω k; P] = 0
  rw [covariance_fun_sub_right (hx i) (hy j) hm,
    covariance_fun_sum_right hw (hx i)]
  simp only [covariance_const_mul_right]
  have he := congrFun (congrFun hn j) i
  have hs : (∑ k, M j k * cov[fun ω ↦ X ω i, fun ω ↦ X ω k; P]) =
      cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] := by
    simpa only [M, Matrix.mul_assoc, Matrix.mul_apply, crossCovariance,
      covariance_comm] using he
  rw [hs, sub_self]

/-- The canonical Gaussian conditional kernel is a regular conditional distribution of
`Y` given `X`. The observation covariance may be singular, and zero-dimensional vectors
are included. -/
theorem hasCondDistrib_canonicalKernel
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasCondDistrib Y X (canonicalKernel P X Y) P := by
  exact hasCondDistrib_regression hX hY hXY (regressionMap P X Y)
    (canonical_residual_covariance_zero hXY)

/-- Evaluate the canonical kernel by resampling the unconditional regression residual.
This representation is valid at every conditioning value, not just almost everywhere. -/
theorem canonicalKernel_apply (hX : Measurable X) (hY : Measurable Y) (x : ι → ℝ) :
    canonicalKernel P X Y x =
      P.map (fun ω ↦ regressionMap P X Y x + (Y ω - regressionMap P X Y (X ω))) := by
  have hr : Measurable (fun ω ↦ Y ω - regressionMap P X Y (X ω)) :=
    hY.sub ((regressionMap P X Y).measurable.comp hX)
  rw [canonicalKernel, affineKernel_apply,
    Measure.map_map (by fun_prop) hr]
  rfl

/-- Conditioning on an empty observation vector leaves the unconditional law unchanged. -/
theorem canonicalKernel_empty (X : Ω → (Empty → ℝ)) (Y : Ω → (κ → ℝ))
    (hY : Measurable Y) (x : Empty → ℝ) : canonicalKernel P X Y x = P.map Y := by
  have hx : Measurable X := by
    apply Measurable.of_eval
    intro i
    exact isEmptyElim i
  have hz : regressionMap P X Y = 0 := by
    ext v j
    simp [regressionMap, Matrix.mulVec, dotProduct]
  rw [canonicalKernel_apply hx hY x]
  simp only [hz, zero_apply, sub_zero, zero_add]

end ProbabilityTheory.GaussianConditionalDistribution
