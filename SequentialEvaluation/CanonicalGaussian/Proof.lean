module

public import SequentialEvaluation.CanonicalGaussian.Tails
public import SequentialEvaluation.SeqDisCriterion

/-! Applying sequential disintegration to the canonical Gaussian kernels. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution
open scoped ProbabilityTheory ENNReal

universe v

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type} {𝕋 : Type v} {Ω : Type*}
  [MeasurableSpace 𝕋] [MeasurableSpace Ω] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
  {e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)}
  {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝕋}

local notation "ℍ" => History PUnit 𝕏 (fun n ↦ Fin (d n) → ℝ)

/-- The iterated one-step Gaussian tails are weakly continuous at every history. -/
theorem continuous_gaussian_tail
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (hc : ∀ n θ, Continuous (fun x ↦ e n (θ,x))) (k m : ℕ) (h : ℍ k) :
    letI : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
    Continuous (fun s ↦ (tail (gaussianPredictive e P Θ) k m (h,s)).toProbabilityMeasure) := by
  have : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
  have := gaussianTailKernel_markov e P Θ he hΘ k m
  apply (continuous_gaussianTailKernel he hΘ hg hc k m h).congr
  intro s
  apply Subtype.ext
  exact (gaussian_tail_eq he hΘ hg k m h s).symm

/-- Gaussian tail continuity supplies the criterion's regularity assumption uniformly
over all histories, so the exceptional null set can be chosen empty. -/
theorem gaussian_regularTails
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (hc : ∀ n θ, Continuous (fun x ↦ e n (θ,x))) :
    letI : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
    ∀ k m, RegularTails (gaussianPredictive e P Θ) P (fun _ ↦ PUnit.unit) k m := by
  have : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
  intro k m
  induction m generalizing k with
  | zero =>
    exact ae_of_all _ fun _ h _ ↦ continuous_gaussian_tail he hΘ hg hc k 0 h
  | succ m ih =>
    exact ⟨ae_of_all _ (fun _ h _ ↦ continuous_gaussian_tail he hΘ hg hc k (m+1) h), ih (k+1)⟩

variable [StandardBorelSpace 𝕋] [Nonempty 𝕋]

/-- Canonical Gaussian prediction is plug-in consistent for jointly Gaussian continuous
evaluations with finite, possibly varying output dimensions. This is the abstract
evaluation-map form of the paper's Gaussian corollary; no nonsingularity is assumed. -/
theorem gaussian_evaluation_plugin_consistent
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (hc : ∀ n θ, Continuous (fun x ↦ e n (θ,x)))
    (X : ∀ n, Ω → 𝕏 n) (hX : ∀ n, Measurable (X n))
    (hci : ∀ n, CondIndependent P Θ (history e Θ (fun _ ↦ PUnit.unit) X n) (X n))
    (n : ℕ) :
    HasCondDistrib (fun ω ↦ e n (Θ ω,X n ω))
      (fun ω ↦ (history e Θ (fun _ ↦ PUnit.unit) X n ω,X n ω))
      (gaussianPredictive e P Θ n) P := by
  have : ∀ k, IsMarkovKernel (gaussianPredictive e P Θ k) := gaussianPredictive_markov e P Θ he hΘ
  let Pi_init := Kernel.const PUnit (P.map Θ)
  have : IsMarkovKernel Pi_init := by dsimp [Pi_init]; infer_instance
  have h₀ : HasCondDistrib Θ (fun _ ↦ PUnit.unit) Pi_init P := by
    refine ⟨measurable_const.aemeasurable.prodMk hΘ.aemeasurable, ?_⟩
    rw [Measure.compProd_const]
    exact (indepFun_const_left PUnit.unit Θ).map_prod_eq_prod_map_map
      measurable_const.aemeasurable hΘ.aemeasurable
  have hdis : ∀ s, ∀ᵐ ω ∂P, tail (gaussianPredictive e P Θ) 0 (n+1) (PUnit.unit,s) =
      (Pi_init PUnit.unit).map (fun θ ↦ evaluate e 0 (n+1) (θ,s)) := by
    intro s
    apply ae_of_all
    intro ω
    rw [gaussian_tail_eq he hΘ hg, gaussianTailKernel_initial he hΘ]
    exact (Measure.map_map
      ((measurable_evaluate he 0 (n+1)).comp (measurable_id.prodMk measurable_const)) hΘ).symm
  have hpic := sequential_disintegration_criterion e he Pi_init (gaussianPredictive e P Θ)
    P Θ (fun _ ↦ PUnit.unit) X hΘ measurable_const hX h₀ hci n (fun j _ θ ↦ hc j θ)
      (gaussian_regularTails he hΘ hg hc 0 (n+1)) hdis
  let R : ℕ → Prop := fun j ↦ HasCondDistrib (fun ω ↦ e j (Θ ω,X j ω))
    (fun ω ↦ (history e Θ (fun _ ↦ PUnit.unit) X j ω,X j ω)) (gaussianPredictive e P Θ j) P
  exact Eq.mp (congrArg R (Nat.zero_add n)) (PICFrom.last 0 n hpic)

end ProbabilityTheory.SequentialEvaluation
