module

public import SequentialEvaluation.Definitions
public import Mathlib.Probability.Independence.Conditional

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory.SequentialEvaluation

/-- The conditional-law definition `CondIndependent` agrees with mathlib's `CondIndepFun`
when the random variables are measurable and the additional standard Borel and nonemptiness
assumptions required by mathlib's characterization hold. -/
theorem condIndependent_iff_condIndepFun {Ω ℍ 𝕏 𝕋 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℍ]
    [MeasurableSpace 𝕏] [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Θ : Ω → 𝕋} {H : Ω → ℍ} {X : Ω → 𝕏}
    (hΘ : Measurable Θ) (hH : Measurable H) (hX : Measurable X) :
    CondIndependent P Θ H X ↔ X ⟂ᵢ[H, hH; P] Θ := by
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hΘ hX hH]
  constructor
  · intro hci
    exact condDistrib_ae_eq_of_measure_eq_compProd
      (hH.prodMk hX).aemeasurable hΘ.aemeasurable hci.map_eq
  · intro hci
    exact ⟨(hH.prodMk hX).aemeasurable.prodMk hΘ.aemeasurable,
      (condDistrib_ae_eq_iff_measure_eq_compProd
        (hH.prodMk hX).aemeasurable hΘ.aemeasurable _).mp hci⟩

end ProbabilityTheory.SequentialEvaluation
