module

public import SequentialEvaluation.CanonicalGaussian.FunctionSpace
public import SequentialEvaluation.CanonicalGaussian.Proof

/-! Canonical Gaussian conditional distributions are plug-in consistent. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type} {Ω : Type*} [MeasurableSpace Ω]
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, LocallyCompactSpace (𝕏 n)]
  [∀ n, SecondCountableTopology (𝕏 n)] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, BorelSpace (𝕏 n)]

/-- Corollary 3.14 [paper:cor: gaussian case]: for a jointly Gaussian family of continuous random
functions, the canonical conditional kernels remain valid under sequential evaluation.
Domains and finite output dimensions may vary with the step. Singular covariances,
repeated observations, and zero-dimensional blocks are allowed. -/
theorem canonical_gaussian_plugin_consistent
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ∀ n, C(𝕏 n, Fin (d n) → ℝ)) (hf : Measurable f)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ f ω p.1 p.2.1 p.2.2) P)
    (X : ∀ n, Ω → 𝕏 n) (hX : ∀ n, Measurable (X n))
    (hci : ∀ n, CondIndependent P f
      (history functionSequenceEvaluation f (fun _ ↦ PUnit.unit) X n) (X n))
    (n : ℕ) :
    HasCondDistrib (fun ω ↦ f ω n (X n ω))
      (fun ω ↦ (history functionSequenceEvaluation f (fun _ ↦ PUnit.unit) X n ω,X n ω))
      (gaussianPredictive functionSequenceEvaluation P f n) P := by
  have : ∀ n, StandardBorelSpace C(𝕏 n, Fin (d n) → ℝ) :=
    fun n ↦ continuousMap_standardBorelSpace
  exact gaussian_evaluation_plugin_consistent measurable_functionSequenceEvaluation hf hg
    continuous_functionSequenceEvaluation X hX hci n

end ProbabilityTheory.SequentialEvaluation
