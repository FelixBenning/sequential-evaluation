module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! Basic definitions used in the main theorem statements. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

section ConditionalIndependence

variable {Ω ℍ 𝕏 𝕋 : Type*}
  [MeasurableSpace Ω] [MeasurableSpace ℍ] [MeasurableSpace 𝕏]
  [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋]

/-- Conditional independence in its conditional-law (Doob) form.

mathlib assumes StandardBorelSpaces for its definition.
Subject to this assumption it is shown in `condIndependent_iff_condIndepFun`
in `MathlibDefEquivalence.lean` that these definitions are equivalent.
-/
def CondIndependent (P : Measure Ω) [IsFiniteMeasure P]
    (Θ : Ω → 𝕋) (H : Ω → ℍ) (X : Ω → 𝕏) : Prop :=
  HasCondDistrib Θ (fun ω ↦ (H ω, X ω))
    ((condDistrib Θ H P).prodMkRight 𝕏) P

end ConditionalIndependence

universe u v

/-- Histories are nested products, measurably equivalent to the paper's flat histories. -/
@[reducible] def History (𝕎 : Type u) (𝕏 𝕐 : ℕ → Type u) : ℕ → Type u
  | 0 => 𝕎
  | n + 1 => (History 𝕎 𝕏 𝕐 n × 𝕏 n) × 𝕐 n

@[reducible] instance historyMeasurable (𝕎 : Type u) (𝕏 𝕐 : ℕ → Type u)
    [MeasurableSpace 𝕎] [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)] :
    ∀ n, MeasurableSpace (History 𝕎 𝕏 𝕐 n)
  | 0 => inferInstanceAs (MeasurableSpace 𝕎)
  | n + 1 => by
    letI := historyMeasurable 𝕎 𝕏 𝕐 n
    exact inferInstanceAs (MeasurableSpace ((History 𝕎 𝕏 𝕐 n × 𝕏 n) × 𝕐 n))

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}
  [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋] [MeasurableSpace 𝕎]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)]
  [∀ n, StandardBorelSpace (𝕐 n)]

abbrev Hist (n : ℕ) := History 𝕎 𝕏 𝕐 n

local notation "ℍ" => History 𝕎 𝕏 𝕐

/-- The joint law of the next observation and parameter, given a history and location. -/
noncomputable def jointStep {𝕊 𝔸 𝔹 : Type*}
    [MeasurableSpace 𝕊] [MeasurableSpace 𝔸] [MeasurableSpace 𝔹]
    (κ : Kernel 𝕊 𝕋) (e : 𝕋 × 𝔸 → 𝔹) : Kernel (𝕊 × 𝔸) (𝔹 × 𝕋) :=
  (Kernel.id ×ₖ κ.prodMkRight 𝔸).map (fun p ↦ (e (p.2, p.1.2), p.2))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The random evaluation history `Hₙ` in the paper. -/
def history (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (Θ : Ω → 𝕋)
    (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n) : ∀ n, Ω → ℍ n
  | 0 => W
  | n + 1 => fun ω ↦ ((history e Θ W X n ω, X n ω), e n (Θ ω, X n ω))

end ProbabilityTheory.SequentialEvaluation
