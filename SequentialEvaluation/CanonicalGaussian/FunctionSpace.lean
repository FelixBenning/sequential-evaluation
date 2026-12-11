module

public import GaussianConditionalDistribution.RandomFunction
public import GaussianConditionalDistribution.ContinuousFunctions

/-! Function-space foundations and evaluation maps for the paper's Gaussian corollary.
The adaptive result is stated in `SequentialEvaluation.CanonicalGaussian`; its
factorization and continuity arguments are in the other files of this folder. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution

variable {𝕏 Ω ι κ : Type*} [TopologicalSpace 𝕏] [LocallyCompactSpace 𝕏]
  [SecondCountableTopology 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
  [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → C(𝕏,ℝ)}

/-- The canonical evaluation kernel for a continuous random function, with observed and
future locations and observed values included in its input. -/
noncomputable def canonicalGaussianEvaluationKernel (P : Measure Ω) (f : Ω → C(𝕏,ℝ)) :
    Kernel (((ι → 𝕏) × (κ → 𝕏)) × (ι → ℝ)) (κ → ℝ) :=
  evaluationKernel P (fun (x,ω) ↦ f ω x)

/-- A measurable continuous random function gives a joint probability kernel for its
canonical finite-dimensional predictions, including repeated locations. -/
theorem canonicalGaussianEvaluationKernel_markov (hf : Measurable f) :
    IsMarkovKernel (canonicalGaussianEvaluationKernel (ι := ι) (κ := κ) P f) :=
  evaluationKernel_markov (measurable_randomFunction_evaluation hf)

/-- At fixed observed and future locations, the function-space evaluation kernel is the
conditional Gaussian law. This is the deterministic-location input to the adaptive corollary. -/
theorem canonicalGaussian_fixed_locations (hf : Measurable f)
    (hg : IsGaussianProcess (fun x ω ↦ f ω x) P)
    (a : (ι → 𝕏) × (κ → 𝕏)) :
    HasCondDistrib (fun ω j ↦ f ω (a.2 j)) (fun ω i ↦ f ω (a.1 i))
      ((canonicalGaussianEvaluationKernel P f).comap
        (fun x : ι → ℝ ↦ (a,x)) (measurable_const.prodMk measurable_id)) P :=
  hasCondDistrib_evaluationKernel (measurable_randomFunction_evaluation hf) hg a

end ProbabilityTheory.SequentialEvaluation

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type}
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, LocallyCompactSpace (𝕏 n)]
  [∀ n, SecondCountableTopology (𝕏 n)] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, BorelSpace (𝕏 n)]

/-- Evaluate the `n`th continuous function of a family at a location in its own domain. -/
def functionSequenceEvaluation (n : ℕ) :
    ((∀ j, C(𝕏 j, Fin (d j) → ℝ)) × 𝕏 n) → (Fin (d n) → ℝ)
  | (f,x) => f n x

/-- Joint evaluation is measurable for continuous-function families with varying domains. -/
lemma measurable_functionSequenceEvaluation (n : ℕ) :
    Measurable (functionSequenceEvaluation (𝕏 := 𝕏) (d := d) n) :=
  continuous_eval.measurable.comp
    (((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd)

omit [∀ n, LocallyCompactSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, BorelSpace (𝕏 n)] in
/-- Each member of a continuous-function family is continuous in its location. -/
lemma continuous_functionSequenceEvaluation (n : ℕ) (f : ∀ j, C(𝕏 j, Fin (d j) → ℝ)) :
    Continuous (fun x ↦ functionSequenceEvaluation n (f,x)) := (f n).continuous

end ProbabilityTheory.SequentialEvaluation
