module

public import GaussianConditionalDistribution.Vector
public import Mathlib.MeasureTheory.Integral.Prod

/-! Joint kernels for parameterized families of Gaussian vectors. The parameter
may consist of observed and future evaluation locations. Measurability is proved
jointly, including covariance rank changes. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Matrix GeneralizedInverses
open scoped ENNReal ProbabilityTheory GeneralizedInverses

variable {𝔸 Ω ι κ : Type*} [MeasurableSpace 𝔸] [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : 𝔸 × Ω → (ι → ℝ)} {Y : 𝔸 × Ω → (κ → ℝ)}

omit [Fintype ι] [Fintype κ] in
/-- Cross-covariance matrices of jointly measurable families are measurable in the parameter. -/
lemma measurable_crossCovariance (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun a ↦ crossCovariance P (fun ω ↦ Y (a,ω)) (fun ω ↦ X (a,ω))) := by
  apply Measurable.of_eval_matrix
  intro j i
  have hx : Measurable (fun a ↦ ∫ ω, X (a,ω) i ∂P) :=
    ((measurable_pi_apply i).comp hX).stronglyMeasurable.integral_prod_right'.measurable
  have hy : Measurable (fun a ↦ ∫ ω, Y (a,ω) j ∂P) :=
    ((measurable_pi_apply j).comp hY).stronglyMeasurable.integral_prod_right'.measurable
  have hf : Measurable (fun p : 𝔸 × Ω ↦
      (Y p j - ∫ ω, Y (p.1,ω) j ∂P) * (X p i - ∫ ω, X (p.1,ω) i ∂P)) :=
    (((measurable_pi_apply j).comp hY).sub (hy.comp measurable_fst)).mul
      (((measurable_pi_apply i).comp hX).sub (hx.comp measurable_fst))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- The covariance-inverse coefficient is jointly measurable, including at rank changes. -/
lemma measurable_regressionCoefficient (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun a ↦ crossCovariance P (fun ω ↦ Y (a,ω)) (fun ω ↦ X (a,ω)) *
      (crossCovariance P (fun ω ↦ X (a,ω)) (fun ω ↦ X (a,ω)))†) := by
  have hb := measurable_crossCovariance (P := P) hX hY
  have hg := measurable_moorePenrose.comp (measurable_crossCovariance (P := P) hX hX)
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp (hb.prodMk hg)

/-- The residual representation as a function of family parameter, observed value, and sample. -/
noncomputable def conditionalValue (P : Measure Ω)
    (X : 𝔸 × Ω → (ι → ℝ)) (Y : 𝔸 × Ω → (κ → ℝ))
    (p : (𝔸 × (ι → ℝ)) × Ω) : κ → ℝ :=
  let L := regressionMap P (fun ω ↦ X (p.1.1,ω)) (fun ω ↦ Y (p.1.1,ω))
  L p.1.2 + (Y (p.1.1,p.2) - L (X (p.1.1,p.2)))

/-- The conditional residual representation is jointly measurable. -/
lemma measurable_conditionalValue (hX : Measurable X) (hY : Measurable Y) :
    Measurable (conditionalValue P X Y) := by
  let M := fun a ↦ crossCovariance P (fun ω ↦ Y (a,ω)) (fun ω ↦ X (a,ω)) *
      (crossCovariance P (fun ω ↦ X (a,ω)) (fun ω ↦ X (a,ω)))†
  have hm : Measurable M := measurable_regressionCoefficient (P := P) hX hY
  have hpx : Measurable (fun p : (𝔸 × (ι → ℝ)) × Ω ↦ X (p.1.1,p.2)) :=
    hX.comp (measurable_fst.fst.prodMk measurable_snd)
  have hpy : Measurable (fun p : (𝔸 × (ι → ℝ)) × Ω ↦ Y (p.1.1,p.2)) :=
    hY.comp (measurable_fst.fst.prodMk measurable_snd)
  have hmv : ∀ (v : ((𝔸 × (ι → ℝ)) × Ω) → (ι → ℝ)), Measurable v →
      Measurable (fun p : (𝔸 × (ι → ℝ)) × Ω ↦ M p.1.1 *ᵥ v p) := by
    intro v hv
    apply Measurable.of_eval
    intro j
    exact Finset.measurable_sum _ fun k _ ↦
      ((hm.comp measurable_fst.fst).eval_matrix (i := j) (j := k)).mul ((measurable_pi_apply k).comp hv)
  exact (hmv _ measurable_fst.snd).add (hpy.sub (hmv _ hpx))

/-- The canonical conditional kernel for a parameterized family. Its input contains both
the parameter and the observed vector, so it is a joint kernel in those arguments. -/
noncomputable def canonicalFamily (P : Measure Ω)
    (X : 𝔸 × Ω → (ι → ℝ)) (Y : 𝔸 × Ω → (κ → ℝ)) :
    Kernel (𝔸 × (ι → ℝ)) (κ → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (𝔸 × (ι → ℝ)) P).map (conditionalValue P X Y)

/-- Joint measurability makes the family kernel a probability kernel. -/
theorem canonicalFamily_markov (hX : Measurable X) (hY : Measurable Y) :
    IsMarkovKernel (canonicalFamily P X Y) := by
  exact Kernel.IsMarkovKernel.map _ (measurable_conditionalValue (P := P) hX hY)

/-- Fixing the family parameter recovers the finite-vector canonical conditional kernel. -/
theorem canonicalFamily_apply (hX : Measurable X) (hY : Measurable Y)
    (a : 𝔸) (x : ι → ℝ) :
    canonicalFamily P X Y (a,x) =
      canonicalKernel P (fun ω ↦ X (a,ω)) (fun ω ↦ Y (a,ω)) x := by
  have hf := measurable_conditionalValue (P := P) hX hY
  have hx : Measurable (fun ω ↦ X (a,ω)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun ω ↦ Y (a,ω)) :=
    hY.comp (measurable_const.prodMk measurable_id)
  let L := regressionMap P (fun ω ↦ X (a,ω)) (fun ω ↦ Y (a,ω))
  have hr : Measurable (fun ω ↦ Y (a,ω) - L (X (a,ω))) := hy.sub (L.measurable.comp hx)
  rw [canonicalKernel, affineKernel_apply, Measure.map_map (by fun_prop) hr]
  ext s hs
  rw [canonicalFamily, Kernel.map_apply' _ hf _ hs,
    Kernel.id_prod_apply' _ _ (hf hs), Measure.map_apply (by fun_prop) hs]
  rfl

/-- Every jointly Gaussian section has the canonical conditional law, with a single
joint kernel supplying all versions across the family parameters. -/
theorem hasCondDistrib_canonicalFamily (hX : Measurable X) (hY : Measurable Y)
    (hXY : ∀ a, HasGaussianLaw (fun ω ↦ (X (a,ω), Y (a,ω))) P) (a : 𝔸) :
    HasCondDistrib (fun ω ↦ Y (a,ω)) (fun ω ↦ X (a,ω))
      ((canonicalFamily P X Y).comap (fun x : ι → ℝ ↦ (a,x)) (measurable_const.prodMk measurable_id)) P := by
  have h := hasCondDistrib_canonicalKernel
    (hX.comp (measurable_const.prodMk measurable_id))
    (hY.comp (measurable_const.prodMk measurable_id)) (hXY a)
  have he : (canonicalFamily P X Y).comap (fun x : ι → ℝ ↦ (a,x)) (measurable_const.prodMk measurable_id) =
      canonicalKernel P (fun ω ↦ X (a,ω)) (fun ω ↦ Y (a,ω)) := by
    ext x
    rw [Kernel.comap_apply, canonicalFamily_apply (P := P) hX hY]
  rw [he]
  exact h

end ProbabilityTheory.GaussianConditionalDistribution
