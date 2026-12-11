module

public import SequentialEvaluation.Existence.Construction

/-! Conditional-law correctness of the recursive construction. -/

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

/-- The constructed posterior and predictive kernels represent the required conditional laws
for every policy satisfying conditional independence. Induction propagates posterior
correctness through each observation; conditional independence allows the chosen location
to be added to the conditioning information before evaluation. -/
lemma posterior_predictive_correct
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝕋) (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n)
    (hΘ : Measurable Θ) (hW : Measurable W) (hX : ∀ n, Measurable (X n))
    (h₀ : HasCondDistrib Θ W Pi_init P)
    (hci : ∀ n, CondIndependent P Θ (history e Θ W X n) (X n)) :
    ∀ n, HasCondDistrib Θ (history e Θ W X n) (posterior e Pi_init n) P ∧
      HasCondDistrib (fun ω ↦ e n (Θ ω, X n ω))
        (fun ω ↦ (history e Θ W X n ω, X n ω)) (predictive e Pi_init n) P := by
  have hp : ∀ n, HasCondDistrib Θ (history e Θ W X n) (posterior e Pi_init n) P := by
    intro n
    induction n with
    | zero => simpa [history, historyMeasurable] using h₀
    | succ n ih =>
      have h := (hci n).extend ih hΘ (measurable_history he hΘ hW hX n) (hX n)
      have hj := hasCondDistrib_mapWithInput h
        (((he n).comp (measurable_snd.prodMk measurable_fst.snd)).prodMk measurable_snd)
      change HasCondDistrib (fun ω ↦ (e n (Θ ω, X n ω), Θ ω))
        (fun ω ↦ (history e Θ W X n ω, X n ω))
        (jointStep (posterior e Pi_init n) (e n)) P at hj
      change HasCondDistrib Θ (history e Θ W X (n+1))
        (posterior e Pi_init (n+1)) P
      rw [← posterior_recursion e Pi_init n] at hj
      have : IsMarkovKernel (posterior e Pi_init (n+1)) := posterior_markov e Pi_init (n+1)
      exact HasCondDistrib.of_compProd (η := posterior e Pi_init (n+1)) hj
  intro n
  refine ⟨hp n, ?_⟩
  have h := (hci n).extend (hp n) hΘ (measurable_history he hΘ hW hX n) (hX n)
  exact (hasCondDistrib_mapWithInput h
    (((he n).comp (measurable_snd.prodMk measurable_fst.snd)).prodMk measurable_snd)).fst
end ProbabilityTheory.SequentialEvaluation
