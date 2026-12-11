module

public import SequentialEvaluation.Definitions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Finite-horizon definitions used in the sequential disintegration criterion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

/-- A finite dependent product, starting at index `k`, with `m` coordinates. -/
@[reducible] def Future (𝔸 : ℕ → Type u) : ℕ → ℕ → Type u
  | _, 0 => PUnit
  | k, m+1 => 𝔸 k × Future 𝔸 (k+1) m

@[reducible] instance futureMeasurable (𝔸 : ℕ → Type u) [∀ n, MeasurableSpace (𝔸 n)] :
    ∀ k m, MeasurableSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (MeasurableSpace PUnit)
  | k, m+1 => by
    letI := futureMeasurable 𝔸 (k+1) m
    exact inferInstanceAs (MeasurableSpace (𝔸 k × Future 𝔸 (k+1) m))

@[reducible] instance futureTopology (𝔸 : ℕ → Type u) [∀ n, TopologicalSpace (𝔸 n)] :
    ∀ k m, TopologicalSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (TopologicalSpace PUnit)
  | k, m+1 => by
    letI := futureTopology 𝔸 (k+1) m
    exact inferInstanceAs (TopologicalSpace (𝔸 k × Future 𝔸 (k+1) m))

instance futureSeparable (𝔸 : ℕ → Type u) [∀ n, TopologicalSpace (𝔸 n)]
    [∀ n, SeparableSpace (𝔸 n)] : ∀ k m, SeparableSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (SeparableSpace PUnit)
  | k, m+1 => by
    have := futureSeparable 𝔸 (k+1) m
    exact inferInstanceAs (SeparableSpace (𝔸 k × Future 𝔸 (k+1) m))

instance futureSecondCountable (𝔸 : ℕ → Type u) [∀ n, TopologicalSpace (𝔸 n)]
    [∀ n, SecondCountableTopology (𝔸 n)] : ∀ k m, SecondCountableTopology (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (SecondCountableTopology PUnit)
  | k, m+1 => by
    have := futureSecondCountable 𝔸 (k+1) m
    exact inferInstanceAs (SecondCountableTopology (𝔸 k × Future 𝔸 (k+1) m))

instance futureBorel (𝔸 : ℕ → Type u) [∀ n, MeasurableSpace (𝔸 n)]
    [∀ n, TopologicalSpace (𝔸 n)] [∀ n, SecondCountableTopology (𝔸 n)]
    [∀ n, BorelSpace (𝔸 n)] : ∀ k m, BorelSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (BorelSpace PUnit)
  | k, m+1 => by
    have := futureBorel 𝔸 (k+1) m
    exact inferInstanceAs (BorelSpace (𝔸 k × Future 𝔸 (k+1) m))

instance futurePolish (𝔸 : ℕ → Type u) [∀ n, TopologicalSpace (𝔸 n)]
    [∀ n, PolishSpace (𝔸 n)] : ∀ k m, PolishSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (PolishSpace PUnit)
  | k, m+1 => by
    have := futurePolish 𝔸 (k+1) m
    exact inferInstanceAs (PolishSpace (𝔸 k × Future 𝔸 (k+1) m))

instance futureStandardBorel (𝔸 : ℕ → Type u) [∀ n, MeasurableSpace (𝔸 n)]
    [∀ n, StandardBorelSpace (𝔸 n)] : ∀ k m, StandardBorelSpace (Future 𝔸 k m)
  | _, 0 => inferInstanceAs (StandardBorelSpace PUnit)
  | k, m+1 => by
    have := futureStandardBorel 𝔸 (k+1) m
    exact inferInstanceAs (StandardBorelSpace (𝔸 k × Future 𝔸 (k+1) m))

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}
  [MeasurableSpace 𝕋] [MeasurableSpace 𝕎]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)]

local notation "ℍ" => History 𝕎 𝕏 𝕐

def evaluate (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) :
    ∀ k m, 𝕋 × Future 𝕏 k m → Future 𝕐 k m
  | _, 0 => fun _ ↦ PUnit.unit
  | k, m+1 => fun p ↦ (e k (p.1, p.2.1), evaluate e (k+1) m (p.1, p.2.2))

/-- Path continuity is required only on the active finite horizon. -/
def ContinuousEvaluations [∀ n, TopologicalSpace (𝕏 n)] [∀ n, TopologicalSpace (𝕐 n)]
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) : ℕ → ℕ → Prop
  | _, 0 => True
  | k, m+1 => (∀ θ, Continuous (fun x ↦ e k (θ,x))) ∧ ContinuousEvaluations e (k+1) m

/-- Iterated composition of the candidate prediction kernels (the paper's `Λ`). -/
noncomputable def tail
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) :
    ∀ k m, Kernel (ℍ k × Future 𝕏 k m) (Future 𝕐 k m)
  | _, 0 => Kernel.deterministic (fun _ ↦ PUnit.unit) measurable_const
  | k, m+1 =>
      (π k).comap (fun p ↦ (p.1, p.2.1)) (measurable_fst.prodMk measurable_snd.fst) ⊗ₖ
      (tail π (k+1) m).comap (fun p ↦ (((p.1.1, p.1.2.1), p.2), p.1.2.2))
        (by fun_prop)

/-- An iterated tail of probability kernels is again a probability kernel, including the
empty tail. This allows its values to be viewed as probability measures when stating
weak continuity. -/
theorem tail_markov (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n))
    [∀ n, IsMarkovKernel (π n)] : ∀ k m, IsMarkovKernel (tail π k m)
  | _, 0 => inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
  | k, m+1 => by
    have := tail_markov π (k+1) m
    unfold tail
    infer_instance

instance instTailMarkov (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n))
    [∀ n, IsMarkovKernel (π n)] (k m : ℕ) : IsMarkovKernel (tail π k m) :=
  tail_markov π k m

def initial : ∀ n, ℍ n → 𝕎
  | 0 => id
  | n+1 => fun h ↦ initial n h.1.1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The prediction at each of the next `m` steps has the specified conditional law. -/
def PICFrom (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (P : Measure Ω) (Θ : Ω → 𝕋)
    (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n)
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) : ℕ → ℕ → Prop
  | _, 0 => True
  | k, m+1 =>
      HasCondDistrib (fun ω ↦ e k (Θ ω, X k ω))
        (fun ω ↦ (history e Θ W X k ω,X k ω)) (π k) P ∧
      PICFrom e P Θ W X π (k+1) m

variable [StandardBorelSpace 𝕋] [Nonempty 𝕋]
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
  [∀ n, TopologicalSpace (𝕐 n)] [∀ n, PolishSpace (𝕐 n)] [∀ n, BorelSpace (𝕐 n)]

/-- Assumption (iii), for all histories over an initial state outside a null set.
The recursive formulation includes just the tails of this finite horizon. -/
def RegularTails (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n))
    [hπ : ∀ n, IsMarkovKernel (π n)] (P : Measure Ω) (W : Ω → 𝕎) : ℕ → ℕ → Prop
  | k, 0 =>
      letI := hπ
      letI := tail_markov π k 0
      ∀ᵐ ω ∂P, ∀ h : ℍ k, initial k h = W ω →
      Continuous (fun s ↦ (tail π k 0 (h,s)).toProbabilityMeasure)
  | k, m+1 =>
      letI := hπ
      letI := tail_markov π k (m+1)
      (∀ᵐ ω ∂P, ∀ h : ℍ k, initial k h = W ω →
        Continuous (fun s ↦ (tail π k (m+1) (h,s)).toProbabilityMeasure)) ∧
      RegularTails π P W (k+1) m

end ProbabilityTheory.SequentialEvaluation
