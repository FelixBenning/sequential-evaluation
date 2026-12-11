module

public import GaussianConditionalDistribution.Parameterized
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Joint canonical kernels for finite observations of a Gaussian random function.
Repeated locations are permitted. All versions are supplied by one measurable kernel. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory
open scoped ENNReal ProbabilityTheory

variable {𝕏 Ω ι κ : Type*} [MeasurableSpace 𝕏] [MeasurableSpace Ω]

/-- Observations at the first component of a pair of finite location vectors. -/
def observedVector (f : 𝕏 × Ω → ℝ) :
    (((ι → 𝕏) × (κ → 𝕏)) × Ω) → (ι → ℝ)
  | ((xPast,_),ω) => fun i ↦ f (xPast i,ω)

/-- Evaluations at the second, future-location component. -/
def futureVector (f : 𝕏 × Ω → ℝ) :
    (((ι → 𝕏) × (κ → 𝕏)) × Ω) → (κ → ℝ)
  | ((_,xFuture),ω) => fun j ↦ f (xFuture j,ω)

/-- Jointly measurable evaluation gives a jointly measurable observed vector. -/
lemma measurable_observedVector {f : 𝕏 × Ω → ℝ} (hf : Measurable f) :
    Measurable (observedVector (ι := ι) (κ := κ) f) := by
  apply Measurable.of_eval
  intro i
  exact hf.comp (((measurable_pi_apply i).comp measurable_fst.fst).prodMk measurable_snd)

/-- Jointly measurable evaluation gives a jointly measurable future vector. -/
lemma measurable_futureVector {f : 𝕏 × Ω → ℝ} (hf : Measurable f) :
    Measurable (futureVector (ι := ι) (κ := κ) f) := by
  apply Measurable.of_eval
  intro j
  exact hf.comp (((measurable_pi_apply j).comp measurable_fst.snd).prodMk measurable_snd)

variable [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace 𝕏] [IsProbabilityMeasure P] in
/-- Any two finite vectors of evaluations of a Gaussian process are jointly Gaussian,
including when locations repeat or the two vectors overlap. -/
lemma gaussian_observed_future {f : 𝕏 × Ω → ℝ}
    (hf : IsGaussianProcess (fun x ω ↦ f (x,ω)) P)
    (a : (ι → 𝕏) × (κ → 𝕏)) :
    HasGaussianLaw (fun ω ↦ (observedVector f (a,ω), futureVector f (a,ω))) P := by
  classical
  let s : ι ⊕ κ → 𝕏 := Sum.elim a.1 a.2
  have h := hf.comp_right s
  let I : Finset (ι ⊕ κ) := Finset.univ
  let L : (I → ℝ) →L[ℝ] ((ι → ℝ) × (κ → ℝ)) :=
    { toFun v := (fun i ↦ v ⟨Sum.inl i, by simp [I]⟩,
                  fun j ↦ v ⟨Sum.inr j, by simp [I]⟩)
      map_add' u v := rfl
      map_smul' c v := rfl }
  exact (h.hasGaussianLaw I).map_fun L

/-- A single kernel containing the observed locations, future locations, and observed
values as inputs. It uses the Moore-Penrose canonical coefficient from the vector theorem. -/
noncomputable def evaluationKernel (P : Measure Ω) (f : 𝕏 × Ω → ℝ) :
    Kernel (((ι → 𝕏) × (κ → 𝕏)) × (ι → ℝ)) (κ → ℝ) :=
  canonicalFamily P (observedVector f) (futureVector f)

/-- The Gaussian evaluation family is a joint probability kernel. -/
theorem evaluationKernel_markov {f : 𝕏 × Ω → ℝ} (hf : Measurable f) :
    IsMarkovKernel (evaluationKernel (ι := ι) (κ := κ) P f) :=
  canonicalFamily_markov (P := P) (measurable_observedVector hf) (measurable_futureVector hf)

/-- At every deterministic choice of observed and future locations, the joint kernel gives
the conditional Gaussian law of the future evaluations given the observed evaluations. -/
theorem hasCondDistrib_evaluationKernel {f : 𝕏 × Ω → ℝ} (hm : Measurable f)
    (hg : IsGaussianProcess (fun x ω ↦ f (x,ω)) P) (a : (ι → 𝕏) × (κ → 𝕏)) :
    HasCondDistrib (fun ω ↦ futureVector f (a,ω)) (fun ω ↦ observedVector f (a,ω))
      ((evaluationKernel P f).comap (fun x : ι → ℝ ↦ (a,x)) (measurable_const.prodMk measurable_id)) P :=
  hasCondDistrib_canonicalFamily (P := P) (measurable_observedVector hm)
    (measurable_futureVector hm) (gaussian_observed_future hg) a

end ProbabilityTheory.GaussianConditionalDistribution
