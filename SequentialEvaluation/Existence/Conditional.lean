module

public import SequentialEvaluation.Definitions

@[expose] public section

/-! Conditional laws on arbitrary measurable sample and conditioning spaces.

We use Doob's characterization of conditional independence: observing `X` in addition to `H`
does not change the conditional law of `Θ`. This avoids the standard Borel assumption on the
sample space in mathlib's `CondIndepFun`, and imposes none on the range `𝕏` of `X`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

variable {Ω ℍ 𝕏 𝕋 𝕐 : Type*}
  [MeasurableSpace Ω] [MeasurableSpace ℍ] [MeasurableSpace 𝕏]
  [MeasurableSpace 𝕋] [MeasurableSpace 𝕐]

/-- Evaluate a transformed kernel at a fixed conditioning value `h`.
First adjoining the input to the parameter and then applying `f` gives the same measure as
pushing `κ h` forward by `θ ↦ f (h, θ)`. -/
lemma mapWithInput_apply (κ : Kernel ℍ 𝕋) [IsSFiniteKernel κ]
    {f : ℍ × 𝕋 → 𝕐} (hf : Measurable f) (h : ℍ) :
    ((Kernel.id ×ₖ κ).map f) h = (κ h).map (fun θ ↦ f (h,θ)) := by
  ext s hs
  rw [Kernel.map_apply' _ hf _ hs, Kernel.id_prod_apply' _ _ (hf hs),
    Measure.map_apply (show Measurable (fun θ ↦ f (h,θ)) from
      hf.comp (measurable_const.prodMk measurable_id)) hs]
  rfl

/-- Replace a conditional-distribution kernel by one that agrees along the random input.
If `κ (H ω) = η (H ω)` for `P`-almost every `ω`, then `η` represents the same conditional law
of `Θ` given `H`; its values away from the observed conditioning values do not matter. -/
lemma HasCondDistrib.congr_ae {P : Measure Ω} [SFinite P]
    {Θ : Ω → 𝕋} {H : Ω → ℍ} {κ η : Kernel ℍ 𝕋}
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : HasCondDistrib Θ H κ P) (heq : ∀ᵐ ω ∂P, κ (H ω) = η (H ω)) :
    HasCondDistrib Θ H η P := by
  refine ⟨hκ.aemeasurable, ?_⟩
  rw [hκ.map_eq]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
  apply lintegral_congr_ae
  apply (ae_map_iff hκ.aemeasurable_fst (measurableSet_eq_fun
    (κ.measurable_kernel_prodMk_left hs) (η.measurable_kernel_prodMk_left hs))).2
  filter_upwards [heq] with ω hω
  rw [hω]

/-- Transform a conditional law by a measurable function that may also depend on the input.
If `κ` is the conditional law of `Θ` given `H`, then mapping the joint kernel of `(h, θ)`
by `f` gives the conditional law of `f (H, Θ)` given `H`. -/
lemma hasCondDistrib_mapWithInput {P : Measure Ω} [SFinite P]
    {Θ : Ω → 𝕋} {H : Ω → ℍ} {κ : Kernel ℍ 𝕋} [IsSFiniteKernel κ]
    (hκ : HasCondDistrib Θ H κ P) {f : ℍ × 𝕋 → 𝕐} (hf : Measurable f) :
    HasCondDistrib (fun ω ↦ f (H ω, Θ ω)) H ((Kernel.id ×ₖ κ).map f) P := by
  refine ⟨hκ.aemeasurable.fst.prodMk (hf.comp_aemeasurable hκ.aemeasurable), ?_⟩
  calc
    P.map (fun ω ↦ (H ω, f (H ω, Θ ω)))
        = (P.map (fun ω ↦ (H ω, Θ ω))).map (fun p ↦ (p.1, f p)) := by
            rw [AEMeasurable.map_map_of_aemeasurable
              (measurable_fst.prodMk hf).aemeasurable hκ.aemeasurable]
            rfl
    _ = (P.map H ⊗ₘ κ).map (fun p ↦ (p.1, f p)) := by rw [hκ.map_eq]
    _ = P.map H ⊗ₘ (Kernel.id ×ₖ κ).map f := by
      ext s hs
      rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
        Measure.compProd_apply ((measurable_fst.prodMk hf) hs),
        Measure.compProd_apply hs]
      apply lintegral_congr
      intro a
      rw [Kernel.map_apply' _ hf _ (measurable_prodMk_left hs),
        Kernel.id_prod_apply' _ _ (hf (measurable_prodMk_left hs))]
      rfl

section StandardBorel

variable [StandardBorelSpace 𝕋] [Nonempty 𝕋]
  {P : Measure Ω} [IsFiniteMeasure P] {Θ : Ω → 𝕋} {H : Ω → ℍ} {X : Ω → 𝕏}

/-- The kernel chosen by mathlib's `condDistrib` is a conditional law of `Θ` given `H`
when both random variables are measurable. -/
lemma hasCondDistrib_condDistrib (hΘ : Measurable Θ) (hH : Measurable H) :
    HasCondDistrib Θ H (condDistrib Θ H P) P :=
  ⟨hH.aemeasurable.prodMk hΘ.aemeasurable,
    (compProd_map_condDistrib hH.aemeasurable hΘ.aemeasurable).symm⟩

omit [Nonempty 𝕋] in
/-- Two finite kernels representing the conditional law of `Θ` given `H` agree as measures
outside one null set for the law of `H`, namely `P.map H`. -/
lemma HasCondDistrib.unique {κ η : Kernel ℍ 𝕋} [IsFiniteKernel κ] [IsFiniteKernel η]
    (hκ : HasCondDistrib Θ H κ P) (hη : HasCondDistrib Θ H η P) :
    κ =ᵐ[P.map H] η :=
  Kernel.ae_eq_of_compProd_eq (hκ.map_eq.symm.trans hη.map_eq)

omit [StandardBorelSpace 𝕋] [Nonempty 𝕋] [IsFiniteMeasure P] in
/-- Replace a conditional-distribution kernel by one equal almost everywhere for the law
of the conditioning variable. This is the `P.map H` formulation of changing a version. -/
lemma HasCondDistrib.congr {κ η : Kernel ℍ 𝕋} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : HasCondDistrib Θ H κ P) (heq : κ =ᵐ[P.map H] η) :
    HasCondDistrib Θ H η P := by
  refine ⟨hκ.aemeasurable, ?_⟩
  rw [hκ.map_eq, Measure.compProd_congr heq]

/-- Add a conditionally independent observation `X` to the conditioning information.
If `κ` is the conditional law of `Θ` given `H`, it also gives the law given `(H, X)`:
`κ.prodMkRight` simply ignores the added `X` coordinate. This is the extension used before
evaluating the parameter at an adaptively chosen location. -/
lemma CondIndependent.extend {κ : Kernel ℍ 𝕋} [IsMarkovKernel κ]
    (hci : CondIndependent P Θ H X) (hκ : HasCondDistrib Θ H κ P)
    (hΘ : Measurable Θ) (hH : Measurable H) (hX : Measurable X) :
    HasCondDistrib Θ (fun ω ↦ (H ω, X ω)) (κ.prodMkRight 𝕏) P := by
  apply HasCondDistrib.congr hci
  have heq := HasCondDistrib.unique (hasCondDistrib_condDistrib (P := P) hΘ hH) hκ
  have ht := Measure.tendsto_ae_map
    (μ := P.map (fun ω ↦ (H ω, X ω))) measurable_fst.aemeasurable
  rw [Measure.map_map measurable_fst (hH.prodMk hX)] at ht
  exact heq.comp_tendsto ht

end StandardBorel
end ProbabilityTheory.SequentialEvaluation
