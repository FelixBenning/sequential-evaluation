module

public import SequentialEvaluation.Existence.Proof

/-! Existence of plug-in consistent kernels; the supporting proof is in `Existence/`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}
  [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋] [MeasurableSpace 𝕎]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)]
  [∀ n, StandardBorelSpace (𝕐 n)]

local notation "ℍ" => History 𝕎 𝕏 𝕐

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Plug-in consistent kernels exist (Theorem 3.9 in paper) -/
theorem exists_plugin_consistent
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init]
    (P : Measure Ω) [IsProbabilityMeasure P] (Θ : Ω → 𝕋) (W : Ω → 𝕎)
    (hΘ : Measurable Θ) (hW : Measurable W) (h₀ : HasCondDistrib Θ W Pi_init P) :
    ∃ Pi : ∀ n, Kernel (ℍ n) 𝕋,
    ∃ π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n),
      Pi 0 = Pi_init ∧ (∀ n, IsMarkovKernel (Pi n)) ∧ (∀ n, IsMarkovKernel (π n)) ∧
      (∀ n, π n ⊗ₖ Pi (n+1) = jointStep (Pi n) (e n)) ∧
      ∀ (X : ∀ n, Ω → 𝕏 n), (∀ n, Measurable (X n)) →
        (∀ n, CondIndependent P Θ (history e Θ W X n) (X n)) →
        ∀ n, HasCondDistrib Θ (history e Θ W X n) (Pi n) P ∧
          HasCondDistrib (fun ω ↦ e n (Θ ω,X n ω))
            (fun ω ↦ (history e Θ W X n ω,X n ω)) (π n) P := by
  refine ⟨posterior e Pi_init, predictive e Pi_init, posterior_zero e Pi_init,
    (fun n ↦ posterior_markov e Pi_init n), (fun n ↦ predictive_markov he Pi_init n),
    posterior_recursion e Pi_init, ?_⟩
  intro X hX hci
  exact posterior_predictive_correct e he Pi_init P Θ W X hΘ hW hX h₀ hci

end ProbabilityTheory.SequentialEvaluation
