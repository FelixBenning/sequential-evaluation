module

public import SequentialEvaluation.SeqDisCriterion.Proof

/-! Sequential disintegration criterion; the supporting proof is in `SeqDisCriterion/`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}

local notation "ℍ" => History 𝕎 𝕏 𝕐

variable {Ω : Type*}

variable [MeasurableSpace 𝕎] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, MeasurableSpace (𝕐 n)] [MeasurableSpace Ω]

variable [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋]
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
  [∀ n, TopologicalSpace (𝕐 n)] [∀ n, PolishSpace (𝕐 n)] [∀ n, BorelSpace (𝕐 n)]

/-- Sequential disintegration plus tail continuity implies plug-in consistent (PIC)
(Theorem 3.10 from the paper)
 -/
theorem sequential_disintegration_criterion
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init]
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) [∀ n, IsMarkovKernel (π n)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝕋) (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n)
    (hΘ : Measurable Θ) (hW : Measurable W) (hX : ∀ n, Measurable (X n))
    (h₀ : HasCondDistrib Θ W Pi_init P)
    (hci : ∀ n, CondIndependent P Θ (history e Θ W X n) (X n))
    /- (i) the evaluation functions are continuous -/
    (n : ℕ) (hc : ∀ j, j ≤ n → ∀ θ, Continuous (fun x ↦ e j (θ,x)))
    /- (iii) Continuity of tail kernels -/
    (hreg : RegularTails π P W 0 (n+1))
    /- (ii) Sequential disintegration -/
    (hdis : ∀ s, ∀ᵐ ω ∂P, tail π 0 (n+1) (W ω,s) =
      (Pi_init (W ω)).map (fun θ ↦ evaluate e 0 (n+1) (θ,s))) :
    /- plug-in consistency claim -/
    PICFrom e P Θ W X π 0 (n+1) := by
  obtain ⟨Pi, _, hPi_zero, hPi, _, _, hvalid⟩ :=
    exists_plugin_consistent e he Pi_init P Θ W hΘ hW h₀
  let : ∀ k, IsMarkovKernel (Pi k) := hPi
  have hp := fun k ↦ (hvalid X hX hci k).1
  have hcf := continuousEvaluations_of_bound
    (fun j (hj : j < n+1) ↦ hc j (Nat.le_of_lt_succ hj)) 0 (n+1) (by omega)
  apply criterion_induction e he Pi π P Θ W X hΘ hW hX hp hci 0 (n+1) hcf hreg
  apply uniform_tail_eq he π P 0 (n+1) hcf (Pi 0)
    (history e Θ W X 0) (hreg.at_history e Θ X)
  simpa [history, hPi_zero] using hdis

end ProbabilityTheory.SequentialEvaluation
