module

public import SequentialEvaluation.CanonicalGaussian.Definitions

/-! Joint canonical Gaussian kernels on sequential histories. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution
open scoped ProbabilityTheory ENNReal

universe v

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type} {𝕋 : Type v} {Ω : Type*}
  [MeasurableSpace 𝕋] [MeasurableSpace Ω] [∀ n, MeasurableSpace (𝕏 n)]

local notation "ℍ" => History PUnit 𝕏 (fun n ↦ Fin (d n) → ℝ)

/-- Extracting the past numerical observation vector is measurable. -/
lemma measurable_gaussianPastValues : ∀ n, Measurable (gaussianPastValues (𝕏 := 𝕏) (d := d) n)
  | 0 => by
    apply Measurable.of_eval
    intro i
    exact isEmptyElim i
  | n+1 => by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i =>
      exact ((measurable_pi_apply i).comp (measurable_gaussianPastValues n)).comp
        measurable_fst.fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

/-- Past evaluations are jointly measurable in the recorded history and random parameter. -/
lemma measurable_gaussianPastEval
    {e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)} (he : ∀ n, Measurable (e n))
    {Θ : Ω → 𝕋} (hΘ : Measurable Θ) :
    ∀ n, Measurable (fun p : ℍ n × Ω ↦ gaussianPastEval e n p.1 (Θ p.2))
  | 0 => by
    apply Measurable.of_eval
    intro i
    exact isEmptyElim i
  | n+1 => by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i =>
      exact ((measurable_pi_apply i).comp (measurable_gaussianPastEval he hΘ n)).comp
        (measurable_fst.fst.fst.prodMk measurable_snd)
    | inr i =>
      exact (measurable_pi_apply i).comp
        ((he n).comp ((hΘ.comp measurable_snd).prodMk measurable_fst.fst.snd))

/-- Future evaluations are jointly measurable in the future locations and random parameter. -/
lemma measurable_gaussianFutureEval
    {e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)} (he : ∀ n, Measurable (e n))
    {Θ : Ω → 𝕋} (hΘ : Measurable Θ) :
    ∀ k m, Measurable (fun p : Future 𝕏 k m × Ω ↦ gaussianFutureEval e k m p.1 (Θ p.2))
  | _, 0 => by
    apply Measurable.of_eval
    intro i
    exact isEmptyElim i
  | k, m+1 => by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i =>
      exact (measurable_pi_apply i).comp
        ((he k).comp ((hΘ.comp measurable_snd).prodMk measurable_fst.fst))
    | inr i =>
      exact ((measurable_pi_apply i).comp (measurable_gaussianFutureEval he hΘ (k+1) m)).comp
        (measurable_fst.snd.prodMk measurable_snd)

omit [MeasurableSpace 𝕋] [∀ n, MeasurableSpace (𝕏 n)] in
/-- Finite past and future evaluation blocks are jointly Gaussian, regardless of
repeated locations, overlaps, or zero-dimensional observation blocks. -/
lemma gaussian_past_future
    {e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)} {Θ : Ω → 𝕋} {P : Measure Ω}
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (n k m : ℕ) (h : ℍ n) (s : Future 𝕏 k m) :
    HasGaussianLaw (fun ω ↦
      (gaussianPastEval e n h (Θ ω), gaussianFutureEval e k m s (Θ ω))) P := by
  have hg' := gaussian_observed_future
    (f := fun p : (Σ n, 𝕏 n × Fin (d n)) × Ω ↦ e p.1.1 (Θ p.2,p.1.2.1) p.1.2.2) hg
    (gaussianPastPoint n h, gaussianFuturePoint k m s)
  convert hg' using 1
  funext ω
  apply Prod.ext
  · funext i
    exact gaussianPastEval_point e n h (Θ ω) i
  · funext i
    exact gaussianFutureEval_point e k m s (Θ ω) i

variable (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ))
  (P : Measure Ω) (Θ : Ω → 𝕋)

/-- The canonical one-step Gaussian kernel, using all past location and value blocks. -/
noncomputable def gaussianPredictive (n : ℕ) : Kernel (ℍ n × 𝕏 n) (Fin (d n) → ℝ) :=
  (canonicalFamily P
    (fun p : (ℍ n × 𝕏 n) × Ω ↦ gaussianPastEval e n p.1.1 (Θ p.2))
    (fun p : (ℍ n × 𝕏 n) × Ω ↦ e n (Θ p.2,p.1.2))).comap
      (fun p ↦ (p,gaussianPastValues n p.1))
      (measurable_id.prodMk ((measurable_gaussianPastValues n).comp measurable_fst))

/-- The canonical joint Gaussian conditional for a finite future of observation blocks. -/
noncomputable def gaussianTailKernel (k m : ℕ) :
    Kernel (ℍ k × Future 𝕏 k m) (Future (fun n ↦ Fin (d n) → ℝ) k m) :=
  ((canonicalFamily P
    (fun p : (ℍ k × Future 𝕏 k m) × Ω ↦ gaussianPastEval e k p.1.1 (Θ p.2))
    (fun p : (ℍ k × Future 𝕏 k m) × Ω ↦ gaussianFutureEval e k m p.1.2 (Θ p.2))).comap
      (fun p ↦ (p,gaussianPastValues k p.1))
      (measurable_id.prodMk ((measurable_gaussianPastValues k).comp measurable_fst))).map
        (gaussianFutureSplit d k m)

variable [IsProbabilityMeasure P]

/-- The canonical prediction kernels are probability kernels at every history. -/
theorem gaussianPredictive_markov (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ) (n : ℕ) :
    IsMarkovKernel (gaussianPredictive e P Θ n) := by
  have hx : Measurable (fun p : (ℍ n × 𝕏 n) × Ω ↦ gaussianPastEval e n p.1.1 (Θ p.2)) :=
    (measurable_gaussianPastEval he hΘ n).comp (measurable_fst.fst.prodMk measurable_snd)
  have hy : Measurable (fun p : (ℍ n × 𝕏 n) × Ω ↦ e n (Θ p.2,p.1.2)) :=
    (he n).comp ((hΘ.comp measurable_snd).prodMk measurable_fst.snd)
  have := canonicalFamily_markov (P := P) hx hy
  unfold gaussianPredictive
  infer_instance

/-- Every finite canonical Gaussian future is a probability kernel at every history. -/
theorem gaussianTailKernel_markov (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ) (k m : ℕ) :
    IsMarkovKernel (gaussianTailKernel e P Θ k m) := by
  have hx : Measurable (fun p : (ℍ k × Future 𝕏 k m) × Ω ↦ gaussianPastEval e k p.1.1 (Θ p.2)) :=
    (measurable_gaussianPastEval he hΘ k).comp (measurable_fst.fst.prodMk measurable_snd)
  have hy : Measurable (fun p : (ℍ k × Future 𝕏 k m) × Ω ↦ gaussianFutureEval e k m p.1.2 (Θ p.2)) :=
    (measurable_gaussianFutureEval he hΘ k m).comp (measurable_fst.snd.prodMk measurable_snd)
  have := canonicalFamily_markov (P := P) hx hy
  unfold gaussianTailKernel
  exact Kernel.IsMarkovKernel.map _ (gaussianFutureSplit d k m).continuous.measurable

/-- At a fixed history and next location, the history kernel is the finite-vector canonical law. -/
theorem gaussianPredictive_apply (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (n : ℕ) (h : ℍ n) (x : 𝕏 n) :
    gaussianPredictive e P Θ n (h,x) =
      canonicalKernel P (fun ω ↦ gaussianPastEval e n h (Θ ω))
        (fun ω ↦ e n (Θ ω,x)) (gaussianPastValues n h) := by
  unfold gaussianPredictive
  rw [Kernel.comap_apply]
  exact canonicalFamily_apply
    ((measurable_gaussianPastEval he hΘ n).comp (measurable_fst.fst.prodMk measurable_snd))
    ((he n).comp ((hΘ.comp measurable_snd).prodMk measurable_fst.snd)) (h,x) _

/-- At fixed history and future locations, the tail kernel is the finite-vector canonical
conditional law, with its coordinates reassembled into observation blocks. -/
theorem gaussianTailKernel_apply (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (k m : ℕ) (h : ℍ k) (s : Future 𝕏 k m) :
    gaussianTailKernel e P Θ k m (h,s) =
      (canonicalKernel P (fun ω ↦ gaussianPastEval e k h (Θ ω))
        (fun ω ↦ gaussianFutureEval e k m s (Θ ω)) (gaussianPastValues k h)).map
          (gaussianFutureSplit d k m) := by
  unfold gaussianTailKernel
  rw [Kernel.map_apply _ (gaussianFutureSplit d k m).continuous.measurable, Kernel.comap_apply]
  congr 1
  exact canonicalFamily_apply
    ((measurable_gaussianPastEval he hΘ k).comp (measurable_fst.fst.prodMk measurable_snd))
    ((measurable_gaussianFutureEval he hΘ k m).comp (measurable_fst.snd.prodMk measurable_snd)) (h,s) _

end ProbabilityTheory.SequentialEvaluation
