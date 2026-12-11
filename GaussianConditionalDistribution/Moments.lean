module

public import GaussianConditionalDistribution.Vector
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The canonical kernel has the conditional mean and Schur-complement covariance
displayed in the paper. These identities hold at every conditioning value. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Matrix GeneralizedInverses
open scoped ProbabilityTheory ENNReal GeneralizedInverses

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)}

/-- The mean of the canonical Gaussian conditional is the usual affine regression mean. -/
theorem integral_canonicalKernel (hX : Measurable X) (hY : Measurable Y)
    (hg : HasGaussianLaw (fun ω ↦ (X ω,Y ω)) P) (y : ι → ℝ) :
    ∫ z, z ∂canonicalKernel P X Y y =
      (∫ ω, Y ω ∂P) + regressionMap P X Y (y - ∫ ω, X ω ∂P) := by
  let L := regressionMap P X Y
  have hr : Integrable (fun ω ↦ Y ω - L (X ω)) P := (canonical_residual_gaussian hg).integrable
  have hl : Integrable (fun ω ↦ L (X ω)) P := (hg.fst.map_fun L).integrable
  rw [canonicalKernel_apply hX hY y, integral_map (by fun_prop) (by fun_prop)]
  change (∫ ω, L y + (Y ω - L (X ω)) ∂P) = _
  rw [integral_add (integrable_const _) hr, integral_const,
    integral_sub hg.snd.integrable hl, L.integral_comp_comm hg.fst.integrable, map_sub]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  abel

/-- The covariance of the canonical conditional is the Schur-complement formula,
with a Moore–Penrose inverse when the observation covariance is singular. -/
theorem covariance_canonicalKernel (hX : Measurable X) (hY : Measurable Y)
    (hg : HasGaussianLaw (fun ω ↦ (X ω,Y ω)) P) (y : ι → ℝ) (j k : κ) :
    cov[fun z ↦ z j, fun z ↦ z k; canonicalKernel P X Y y] =
      (crossCovariance P Y Y - crossCovariance P Y X * (crossCovariance P X X)† *
        crossCovariance P X Y) j k := by
  let L := regressionMap P X Y
  let M := crossCovariance P Y X * (crossCovariance P X X)†
  have hx : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ (hg.fst.eval i).memLp_two
  have hy : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P := fun i ↦ (hg.snd.eval i).memLp_two
  have hr : ∀ i, MemLp (fun ω ↦ (Y ω - L (X ω)) i) 2 P :=
    fun i ↦ ((canonical_residual_gaussian hg).eval i).memLp_two
  have hl : ∀ i, MemLp (fun ω ↦ L (X ω) i) 2 P :=
    fun i ↦ ((hg.fst.map_fun L).eval i).memLp_two
  have hzero : cov[fun ω ↦ (Y ω - L (X ω)) j, fun ω ↦ L (X ω) k; P] = 0 := by
    change cov[fun ω ↦ (Y ω - L (X ω)) j, fun ω ↦ ∑ i, M k i * X ω i; P] = 0
    rw [covariance_fun_sum_right (fun i ↦ (hx i).const_mul _) (hr j)]
    simp only [covariance_const_mul_right]
    apply Finset.sum_eq_zero
    intro i _
    rw [covariance_comm, canonical_residual_covariance_zero hg, mul_zero]
  have hcross : cov[fun ω ↦ L (X ω) j, fun ω ↦ Y ω k; P] =
      ∑ i, M j i * cov[fun ω ↦ X ω i, fun ω ↦ Y ω k; P] := by
    change cov[fun ω ↦ ∑ i, M j i * X ω i, fun ω ↦ Y ω k; P] = _
    rw [covariance_fun_sum_left (fun i ↦ (hx i).const_mul _) (hy k)]
    simp only [covariance_const_mul_left]
  rw [canonicalKernel_apply hX hY y,
    covariance_map_fun (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable (by fun_prop)]
  change cov[fun ω ↦ L y j + (Y ω - L (X ω)) j,
    fun ω ↦ L y k + (Y ω - L (X ω)) k; P] = _
  rw [covariance_const_add_left ((hr j).integrable (by norm_num)),
    covariance_const_add_right ((hr k).integrable (by norm_num))]
  change cov[fun ω ↦ (Y ω - L (X ω)) j,
    fun ω ↦ Y ω k - L (X ω) k; P] = _
  rw [covariance_fun_sub_right (hr j) (hy k) (hl k), hzero]
  change cov[fun ω ↦ Y ω j - L (X ω) j, fun ω ↦ Y ω k; P] - 0 = _
  rw [covariance_fun_sub_left (hy j) (hl j) (hy k), hcross, sub_zero]
  rfl

end ProbabilityTheory.GaussianConditionalDistribution
