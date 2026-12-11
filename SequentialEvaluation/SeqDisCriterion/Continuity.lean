module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open MeasureTheory Filter Set Topology TopologicalSpace

namespace ProbabilityTheory.SequentialEvaluation

/-- Upgrade almost-sure equality at each fixed input to equality at every input outside
one common null set, when the sample functions are almost surely continuous and the input
space is separable. A countable dense subset first gives a countable union of null sets;
continuity then extends the equality to the entire input space. -/
theorem ae_forall_eq_of_continuous {Ω 𝔸 𝔹 : Type*} [MeasurableSpace Ω]
    [TopologicalSpace 𝔸] [SeparableSpace 𝔸] [TopologicalSpace 𝔹] [T2Space 𝔹]
    (P : Measure Ω) {f g : Ω → 𝔸 → 𝔹}
    (hf : ∀ᵐ ω ∂P, Continuous (f ω)) (hg : ∀ᵐ ω ∂P, Continuous (g ω))
    (heq : ∀ a, ∀ᵐ ω ∂P, f ω a = g ω a) :
    ∀ᵐ ω ∂P, ∀ a, f ω a = g ω a := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense 𝔸
  have h : ∀ᵐ ω ∂P, ∀ a ∈ s, f ω a = g ω a :=
    (ae_ball_iff hs).2 (fun a _ ↦ heq a)
  filter_upwards [hf, hg, h] with ω hf hg h
  exact congrFun (Continuous.ext_on hd hf hg h)

/-- Pointwise continuous evaluation induces weakly continuous pushforward probability measures.
No topology on the parameter space is required. -/
theorem continuous_pushforward {𝕋 𝔸 𝔹 : Type*}
    [MeasurableSpace 𝕋] [TopologicalSpace 𝔸] [FirstCountableTopology 𝔸]
    [MeasurableSpace 𝔹] [TopologicalSpace 𝔹] [BorelSpace 𝔹]
    (ν : ProbabilityMeasure 𝕋) (e : 𝔸 → 𝕋 → 𝔹)
    (hmeas : ∀ a, Measurable (e a)) (hcont : ∀ θ, Continuous (fun a ↦ e a θ)) :
    Continuous (fun a ↦ ν.map (e a)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
  intro f
  simp only [ProbabilityMeasure.toMeasure_map]
  have heq : (fun a ↦ ∫ b, f b ∂Measure.map (e a) (ν : Measure 𝕋)) =
      (fun a ↦ ∫ θ, f (e a θ) ∂(ν : Measure 𝕋)) := by
    funext a
    exact integral_map (hmeas a).aemeasurable f.continuous.aestronglyMeasurable
  rw [heq]
  exact continuous_of_dominated
    (fun a ↦ (f.continuous.measurable.comp (hmeas a)).aestronglyMeasurable)
    (fun a ↦ ae_of_all _ (fun θ ↦ f.norm_coe_le_norm (e a θ)))
    (integrable_const ‖f‖) (ae_of_all _ (fun θ ↦ f.continuous.comp (hcont θ)))

end ProbabilityTheory.SequentialEvaluation
