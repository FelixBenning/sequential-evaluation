module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional kernels from independent Gaussian regression residuals.
This file treats vectors directly; function-space kernels are obtained later by evaluation. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory
open scoped ENNReal ProbabilityTheory

variable {Ω 𝔼 𝔽 : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [MeasurableSpace 𝔼] [BorelSpace 𝔼]
  [NormedAddCommGroup 𝔽] [NormedSpace ℝ 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
  [SecondCountableTopology 𝔼] [SecondCountableTopology 𝔽]

/-- Translate a residual distribution by the linear prediction at the conditioning value. -/
noncomputable def affineKernel (L : 𝔼 →L[ℝ] 𝔽) (Q : Measure 𝔽) : Kernel 𝔼 𝔽 :=
  (Kernel.id ×ₖ Kernel.const 𝔼 Q).map (fun p ↦ L p.1 + p.2)

/-- The affine kernel is a probability kernel when the residual distribution is a probability. -/
instance affineKernel_markov (L : 𝔼 →L[ℝ] 𝔽) (Q : Measure 𝔽) [IsProbabilityMeasure Q] :
    IsMarkovKernel (affineKernel L Q) := by
  unfold affineKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

omit [SecondCountableTopology 𝔼] in
/-- At each conditioning value, the affine kernel is the translated residual measure. -/
lemma affineKernel_apply (L : 𝔼 →L[ℝ] 𝔽) (Q : Measure 𝔽) [SFinite Q] (x : 𝔼) :
    affineKernel L Q x = Q.map (fun r ↦ L x + r) := by
  ext s hs
  have hf : Measurable (fun p : 𝔼 × 𝔽 ↦ L p.1 + p.2) := by fun_prop
  rw [affineKernel, Kernel.map_apply' _ hf _ hs,
    Kernel.id_prod_apply' _ _ (hf hs), Measure.map_apply (by fun_prop) hs]
  rfl

/-- Every section of the affine kernel is Gaussian if the residual measure is Gaussian. -/
instance affineKernel_gaussian (L : 𝔼 →L[ℝ] 𝔽) (Q : Measure 𝔽) [IsGaussian Q] (x : 𝔼) :
    IsGaussian (affineKernel L Q x) := by
  rw [affineKernel_apply]
  infer_instance

omit [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [BorelSpace 𝔼]
  [NormedAddCommGroup 𝔽] [NormedSpace ℝ 𝔽] [BorelSpace 𝔽]
  [SecondCountableTopology 𝔼] [SecondCountableTopology 𝔽] in
/-- Push a conditional law through a measurable transformation depending on its input. -/
lemma hasCondDistrib_mapWithInput {P : Measure Ω} [SFinite P]
    {R : Ω → 𝔽} {X : Ω → 𝔼} {κ : Kernel 𝔼 𝔽} [IsSFiniteKernel κ]
    (hκ : HasCondDistrib R X κ P) {𝔾 : Type*} [MeasurableSpace 𝔾]
    {f : 𝔼 × 𝔽 → 𝔾} (hf : Measurable f) :
    HasCondDistrib (fun ω ↦ f (X ω, R ω)) X ((Kernel.id ×ₖ κ).map f) P := by
  refine ⟨hκ.aemeasurable.fst.prodMk (hf.comp_aemeasurable hκ.aemeasurable), ?_⟩
  calc
    P.map (fun ω ↦ (X ω, f (X ω, R ω)))
        = (P.map (fun ω ↦ (X ω, R ω))).map (fun p ↦ (p.1, f p)) := by
            rw [AEMeasurable.map_map_of_aemeasurable
              (measurable_fst.prodMk hf).aemeasurable hκ.aemeasurable]
            rfl
    _ = (P.map X ⊗ₘ κ).map (fun p ↦ (p.1, f p)) := by rw [hκ.map_eq]
    _ = P.map X ⊗ₘ (Kernel.id ×ₖ κ).map f := by
      ext s hs
      rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
        Measure.compProd_apply ((measurable_fst.prodMk hf) hs), Measure.compProd_apply hs]
      apply lintegral_congr
      intro a
      rw [Kernel.map_apply' _ hf _ (measurable_prodMk_left hs),
        Kernel.id_prod_apply' _ _ (hf (measurable_prodMk_left hs))]
      rfl

omit [SecondCountableTopology 𝔼] in
/-- An independent residual gives the conditional distribution of a linear prediction
plus that residual. Independence is converted to the product-law identity, not assumed
as a conditional-distribution identity. -/
theorem hasCondDistrib_affine_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝔼} {R : Ω → 𝔽} (hX : Measurable X) (hR : Measurable R)
    (hXR : IndepFun X R P) (L : 𝔼 →L[ℝ] 𝔽) :
    HasCondDistrib (fun ω ↦ L (X ω) + R ω) X (affineKernel L (P.map R)) P := by
  have hb : HasCondDistrib R X (Kernel.const 𝔼 (P.map R)) P := by
    refine ⟨hX.aemeasurable.prodMk hR.aemeasurable, ?_⟩
    rw [Measure.compProd_const]
    exact hXR.map_prod_eq_prod_map_map hX.aemeasurable hR.aemeasurable
  exact hasCondDistrib_mapWithInput hb (f := fun p : 𝔼 × 𝔽 ↦ L p.1 + p.2) (by fun_prop)

/-- For jointly Gaussian finite vectors, a linear regression with uncorrelated residual
has the explicit affine conditional kernel. The matrix normal equations will supply
the zero-covariance hypothesis for the canonical coefficient. -/
theorem hasCondDistrib_regression {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hcov : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ (Y ω - L (X ω)) j; P] = 0) :
    HasCondDistrib Y X (affineKernel L (P.map (fun ω ↦ Y ω - L (X ω)))) P := by
  let S : ((ι → ℝ) × (κ → ℝ)) →L[ℝ] ((ι → ℝ) × (κ → ℝ)) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - L.comp (ContinuousLinearMap.fst ℝ _ _))
  have hXR : HasGaussianLaw (fun ω ↦ (X ω, Y ω - L (X ω))) P := by
    change HasGaussianLaw (fun ω ↦ S (X ω, Y ω)) P
    exact hXY.map_fun S
  have hind := hXR.indepFun_of_covariance_eval hcov
  have h := hasCondDistrib_affine_of_indep hX (hY.sub (L.measurable.comp hX)) hind L
  have he : (fun ω ↦ L (X ω) + (Y - L ∘ X) ω) = Y := by
    funext ω
    change L (X ω) + (Y ω - L (X ω)) = Y ω
    abel
  have hr : Y - L ∘ X = (fun ω ↦ Y ω - L (X ω)) := by rfl
  rw [he, hr] at h
  exact h

end ProbabilityTheory.GaussianConditionalDistribution
