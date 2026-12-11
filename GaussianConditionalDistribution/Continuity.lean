module

public import GaussianConditionalDistribution.RandomFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Weak continuity of canonical Gaussian conditionals in their future locations.
Only the observation covariance is inverted, so no constant-rank assumption on the
future locations is needed. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Filter Topology
open scoped ENNReal ProbabilityTheory

variable {Ω 𝔸 : Type*} [MeasurableSpace Ω] [TopologicalSpace 𝔸]
  [FirstCountableTopology 𝔸] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The variance of a Gaussian law can be recovered continuously from the modulus of
its characteristic function at one. This avoids assumptions on its mean. -/
lemma variance_eq_log_norm_charFun {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    Var[Z; P] = -2 * Real.log ‖charFun (P.map Z) (1 : ℝ)‖ := by
  rw [hZ.charFun_map_eq]
  rw [Complex.norm_exp]
  simp
  ring

/-- Gaussian marginal variances vary continuously when the sample functions do.
The proof uses bounded convergence for characteristic functions, rather than a
dominating random bound on the sample functions. -/
theorem continuous_gaussian_variance {Z : 𝔸 → Ω → ℝ}
    (hg : ∀ a, HasGaussianLaw (Z a) P) (hc : ∀ ω, Continuous (fun a ↦ Z a ω)) :
    Continuous (fun a ↦ Var[Z a; P]) := by
  have hφ : Continuous (fun a ↦ charFun (P.map (Z a)) (1 : ℝ)) := by
    have he : (fun a ↦ charFun (P.map (Z a)) (1 : ℝ)) =
        (fun a ↦ ∫ ω, Complex.exp ((Z a ω : ℂ) * Complex.I) ∂P) := by
      funext a
      rw [charFun_apply_real, integral_map (hg a).aemeasurable (by fun_prop)]
      simp
    rw [he]
    apply continuous_of_dominated (bound := fun _ ↦ 1)
    · intro a
      exact ((hg a).aemeasurable.complex_ofReal.mul_const Complex.I).cexp.aestronglyMeasurable
    · intro a
      exact ae_of_all _ (fun ω ↦ by simp [Complex.norm_exp])
    · exact integrable_const 1
    · exact ae_of_all _ (fun ω ↦ by fun_prop)
  have hn : ∀ a, ‖charFun (P.map (Z a)) (1 : ℝ)‖ ≠ 0 := by
    intro a
    rw [(hg a).charFun_map_eq, Complex.norm_exp]
    exact (Real.exp_pos _).ne'
  have he : (fun a ↦ Var[Z a; P]) =
      (fun a ↦ -2 * Real.log ‖charFun (P.map (Z a)) (1 : ℝ)‖) := by
    funext a
    exact variance_eq_log_norm_charFun (hg a)
  rw [he]
  exact continuous_const.mul (hφ.norm.log hn)

/-- Cross-covariance with a fixed Gaussian observation is continuous along continuous
sample functions of a jointly Gaussian family. -/
theorem continuous_gaussian_covariance {Z : 𝔸 → Ω → ℝ} {Y : Ω → ℝ}
    (hg : ∀ a, HasGaussianLaw (fun ω ↦ (Z a ω, Y ω)) P)
    (hc : ∀ ω, Continuous (fun a ↦ Z a ω)) :
    Continuous (fun a ↦ cov[Z a, Y; P]) := by
  have hsum := continuous_gaussian_variance (fun a ↦ (hg a).fun_add)
    (fun ω ↦ (hc ω).add continuous_const)
  have hz := continuous_gaussian_variance (fun a ↦ (hg a).fst) hc
  have he : (fun a ↦ cov[Z a, Y; P]) =
      (fun a ↦ (Var[fun ω ↦ Z a ω + Y ω; P] - Var[Z a; P] - Var[Y; P]) / 2) := by
    funext a
    have h := variance_add (hg a).fst.memLp_two (hg a).snd.memLp_two
    change Var[fun ω ↦ Z a ω + Y ω; P] = _ at h
    linarith
  rw [he]
  exact ((hsum.sub hz).sub continuous_const).div_const 2

/-- Laws of pointwise continuous measurable random functions vary weakly continuously.
Bounded continuous test functions supply a constant integrable dominating function. -/
theorem continuous_probabilityLaw {𝔼 : Type*} [TopologicalSpace 𝔼]
    [MeasurableSpace 𝔼] [BorelSpace 𝔼] {Z : 𝔸 → Ω → 𝔼}
    (hm : ∀ a, Measurable (Z a)) (hc : ∀ ω, Continuous (fun a ↦ Z a ω)) :
    Continuous (fun a ↦ P.toProbabilityMeasure.map (Z a)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
  intro g
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  have he : (fun a ↦ ∫ z, g z ∂P.map (Z a)) =
      (fun a ↦ ∫ ω, g (Z a ω) ∂P) := by
    funext a
    exact integral_map (hm a).aemeasurable g.continuous.aestronglyMeasurable
  rw [he]
  exact continuous_of_dominated
    (fun a ↦ (g.continuous.measurable.comp (hm a)).aestronglyMeasurable)
    (fun a ↦ ae_of_all _ (fun ω ↦ g.norm_coe_le_norm (Z a ω)))
    (integrable_const ‖g‖) (ae_of_all _ (fun ω ↦ g.continuous.comp (hc ω)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- With the observations fixed, the canonical regression matrix is continuous in any
family of future vectors with continuous sample functions and joint Gaussian laws. -/
theorem continuous_regressionCoefficient {X : Ω → (ι → ℝ)} {Y : 𝔸 → Ω → (κ → ℝ)}
    (hg : ∀ a, HasGaussianLaw (fun ω ↦ (X ω, Y a ω)) P)
    (hc : ∀ ω, Continuous (fun a ↦ Y a ω)) :
    Continuous (fun a ↦ crossCovariance P (Y a) X *
      GeneralizedInverses.moorePenrose (crossCovariance P X X)) := by
  apply Continuous.matrix_mul _ continuous_const
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  apply continuous_gaussian_covariance
  · intro a
    exact (hg a).map_fun
      (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)))
  · intro ω
    exact (continuous_apply j).comp (hc ω)

/-- Canonical Gaussian conditional laws are weakly continuous in the future vectors,
at every fixed observed value, even when the observation covariance is singular. -/
theorem continuous_canonicalKernel {X : Ω → (ι → ℝ)} {Y : 𝔸 → Ω → (κ → ℝ)}
    (hX : Measurable X) (hY : ∀ a, Measurable (Y a))
    (hg : ∀ a, HasGaussianLaw (fun ω ↦ (X ω, Y a ω)) P)
    (hc : ∀ ω, Continuous (fun a ↦ Y a ω)) (y : ι → ℝ) :
    letI : ∀ a, IsMarkovKernel (canonicalKernel P X (Y a)) := fun a ↦ canonicalKernel_markov (hg a)
    Continuous (fun a ↦ (canonicalKernel P X (Y a) y).toProbabilityMeasure) := by
  let : ∀ a, IsMarkovKernel (canonicalKernel P X (Y a)) := fun a ↦ canonicalKernel_markov (hg a)
  let R : 𝔸 → Ω → (κ → ℝ) := fun a ω ↦
    regressionMap P X (Y a) y + (Y a ω - regressionMap P X (Y a) (X ω))
  have hm : ∀ a, Measurable (R a) := fun a ↦
    measurable_const.add ((hY a).sub ((regressionMap P X (Y a)).measurable.comp hX))
  have hM := continuous_regressionCoefficient hg hc
  have hr : ∀ ω, Continuous (fun a ↦ R a ω) := by
    intro ω
    apply continuous_pi
    intro j
    change Continuous (fun a ↦
      (∑ i, (crossCovariance P (Y a) X *
        GeneralizedInverses.moorePenrose (crossCovariance P X X)) j i * y i) +
      (Y a ω j - ∑ i, (crossCovariance P (Y a) X *
        GeneralizedInverses.moorePenrose (crossCovariance P X X)) j i * X ω i))
    have hentry : ∀ i, Continuous (fun a ↦
        (crossCovariance P (Y a) X *
          GeneralizedInverses.moorePenrose (crossCovariance P X X)) j i) :=
      fun i ↦ (continuous_apply i).comp ((continuous_apply j).comp hM)
    exact (continuous_finsetSum _ (fun i _ ↦ (hentry i).mul continuous_const)).add
      (((continuous_apply j).comp (hc ω)).sub
        (continuous_finsetSum _ (fun i _ ↦ (hentry i).mul continuous_const)))
  have he : (fun a ↦ (canonicalKernel P X (Y a) y).toProbabilityMeasure) =
      (fun a ↦ P.toProbabilityMeasure.map (R a)) := by
    funext a
    apply Subtype.ext
    exact canonicalKernel_apply hX (hY a) y
  rw [he]
  exact continuous_probabilityLaw hm hr

end ProbabilityTheory.GaussianConditionalDistribution
