module

public import SequentialEvaluation.CanonicalGaussian.Construction
public import SequentialEvaluation.SeqDisCriterion.Tails
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Factorization and weak continuity of the Gaussian tail kernels. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution
open scoped ProbabilityTheory ENNReal

universe v

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type} {𝕋 : Type v} {Ω : Type*}
  [MeasurableSpace 𝕋] [MeasurableSpace Ω] [∀ n, MeasurableSpace (𝕏 n)]
  {e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)}
  {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝕋}

local notation "ℍ" => History PUnit 𝕏 (fun n ↦ Fin (d n) → ℝ)

/-- Separate the first block of a canonical Gaussian tail. The identity holds at
every history, including histories with impossible numerical observations. -/
theorem gaussianTailKernel_succ
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (k m : ℕ) (h : ℍ k) (x : 𝕏 k) (s : Future 𝕏 (k+1) m) :
    gaussianTailKernel e P Θ k (m+1) (h,(x,s)) =
      gaussianPredictive e P Θ k (h,x) ⊗ₘ
        (gaussianTailKernel e P Θ (k+1) m).comap
          (fun y ↦ (((h,x),y),s)) (by fun_prop) := by
  let X : Ω → (GaussianPastIndex d k → ℝ) := fun ω ↦ gaussianPastEval e k h (Θ ω)
  let Y : Ω → (Fin (d k) → ℝ) := fun ω ↦ e k (Θ ω,x)
  let Z : Ω → (GaussianFutureIndex d (k+1) m → ℝ) :=
    fun ω ↦ gaussianFutureEval e (k+1) m s (Θ ω)
  have hx : Measurable X :=
    (measurable_gaussianPastEval he hΘ k).comp (measurable_const.prodMk measurable_id)
  have hy : Measurable Y := (he k).comp (hΘ.prodMk measurable_const)
  have hz : Measurable Z :=
    (measurable_gaussianFutureEval he hΘ (k+1) m).comp (measurable_const.prodMk measurable_id)
  have hxyz : HasGaussianLaw (fun ω ↦ (Sum.elim (X ω) (Y ω), Z ω)) P :=
    gaussian_past_future hg (k+1) (k+1) m ((h,x),0) s
  have hxy : HasGaussianLaw (fun ω ↦ (X ω,Y ω)) P :=
    hxyz.fst.map_fun splitVector.toContinuousLinearMap
  let : IsMarkovKernel (canonicalKernel P X Y) := canonicalKernel_markov hxy
  let : IsMarkovKernel (canonicalKernel P (fun ω ↦ Sum.elim (X ω) (Y ω)) Z) :=
    canonicalKernel_markov hxyz
  let η := (canonicalJoinedKernel P X Y Z).comap
    (fun y ↦ (gaussianPastValues k h,y)) (measurable_const.prodMk measurable_id)
  have hη : IsMarkovKernel η := by
    dsimp [η, canonicalJoinedKernel]
    infer_instance
  let := hη
  have hf := canonicalKernel_factorization hx hy hz hxyz (gaussianPastValues k h)
  have hsplit : ⇑(gaussianFutureSplit d k (m+1)) =
      (Prod.map id (gaussianFutureSplit d (k+1) m)) ∘ splitVector := rfl
  rw [gaussianTailKernel_apply e P Θ he hΘ, hsplit,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hpair : canonicalPairKernel P X Y Z (gaussianPastValues k h) =
      (canonicalKernel P X (fun ω ↦ Sum.elim (Y ω) (Z ω)) (gaussianPastValues k h)).map
        splitVector := Kernel.map_apply _ splitVector.continuous.measurable _
  change ((canonicalKernel P X (fun ω ↦ Sum.elim (Y ω) (Z ω)) (gaussianPastValues k h)).map
    splitVector).map (Prod.map id (gaussianFutureSplit d (k+1) m)) = _
  rw [← hpair]
  rw [hf, ← Measure.compProd_map (gaussianFutureSplit d (k+1) m).continuous.measurable,
    gaussianPredictive_apply e P Θ he hΘ]
  congr 1
  ext1 y
  rw [Kernel.map_apply _ (gaussianFutureSplit d (k+1) m).continuous.measurable]
  simp only [Kernel.comap_apply]
  rw [gaussianTailKernel_apply e P Θ he hΘ]
  rfl

/-- Iterating the canonical one-step kernels gives the canonical joint Gaussian tail. -/
theorem gaussian_tail_eq
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P) :
    letI : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
    ∀ k m h s, tail (gaussianPredictive e P Θ) k m (h,s) = gaussianTailKernel e P Θ k m (h,s) := by
  have : ∀ n, IsMarkovKernel (gaussianPredictive e P Θ n) := gaussianPredictive_markov e P Θ he hΘ
  intro k m
  induction m generalizing k with
  | zero =>
    intro h s
    have := gaussianTailKernel_markov e P Θ he hΘ k 0
    have := tail_markov (gaussianPredictive e P Θ) k 0
    ext t ht
    by_cases hmem : PUnit.unit ∈ t
    · have heq : t = Set.univ := by
        ext u
        cases u
        simp [hmem]
      rw [heq]
      simp
    · have heq : t = ∅ := by
        ext u
        cases u
        simp [hmem]
      rw [heq]
      simp
  | succ m ih =>
    intro h s
    rcases s with ⟨x,s⟩
    rw [tail_succ_apply, gaussianTailKernel_succ he hΘ hg]
    congr 1
    ext1 y
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact ih (k+1) _ s

/-- With no observations, a canonical Gaussian tail is the unconditional evaluation law. -/
theorem gaussianTailKernel_initial
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (m : ℕ) (h : ℍ 0) (s : Future 𝕏 0 m) :
    gaussianTailKernel e P Θ 0 m (h,s) = P.map (fun ω ↦ evaluate e 0 m (Θ ω,s)) := by
  have hy : Measurable (fun ω ↦ gaussianFutureEval e 0 m s (Θ ω)) :=
    (measurable_gaussianFutureEval he hΘ 0 m).comp (measurable_const.prodMk measurable_id)
  rw [gaussianTailKernel_apply e P Θ he hΘ, canonicalKernel_empty _ _ hy,
    Measure.map_map (gaussianFutureSplit d 0 m).continuous.measurable hy]
  congr 1
  funext ω
  exact gaussianFutureSplit_eval e 0 m s (Θ ω)

variable [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]

omit [MeasurableSpace 𝕋] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, SecondCountableTopology (𝕏 n)] in
/-- A flat finite vector of future evaluations has continuous sample functions. -/
lemma continuous_gaussianFutureEval
    (hc : ∀ n θ, Continuous (fun x ↦ e n (θ,x))) :
    ∀ k m θ, Continuous (fun s : Future 𝕏 k m ↦ gaussianFutureEval e k m s θ)
  | _, 0, _ => by
    apply continuous_pi
    intro i
    exact isEmptyElim i
  | k, m+1, θ => by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp ((hc k θ).comp continuous_fst)
    | inr i =>
      exact (continuous_apply i).comp
        ((continuous_gaussianFutureEval hc (k+1) m θ).comp continuous_snd)

/-- Canonical Gaussian tails vary weakly continuously in all future locations at
every fixed history. Past locations and observed numerical values stay fixed. -/
theorem continuous_gaussianTailKernel
    (he : ∀ n, Measurable (e n)) (hΘ : Measurable Θ)
    (hg : IsGaussianProcess (fun p : (Σ n, 𝕏 n × Fin (d n)) ↦
      fun ω ↦ e p.1 (Θ ω,p.2.1) p.2.2) P)
    (hc : ∀ n θ, Continuous (fun x ↦ e n (θ,x))) (k m : ℕ) (h : ℍ k) :
    letI := gaussianTailKernel_markov e P Θ he hΘ k m
    Continuous (fun s ↦ (gaussianTailKernel e P Θ k m (h,s)).toProbabilityMeasure) := by
  let := gaussianTailKernel_markov e P Θ he hΘ k m
  have hx : Measurable (fun ω ↦ gaussianPastEval e k h (Θ ω)) :=
    (measurable_gaussianPastEval he hΘ k).comp (measurable_const.prodMk measurable_id)
  have hy : ∀ s, Measurable (fun ω ↦ gaussianFutureEval e k m s (Θ ω)) := fun s ↦
    (measurable_gaussianFutureEval he hΘ k m).comp (measurable_const.prodMk measurable_id)
  have hg' := fun s ↦ gaussian_past_future hg k k m h s
  have hcont := continuous_canonicalKernel hx hy hg'
    (fun ω ↦ continuous_gaussianFutureEval hc k m (Θ ω)) (gaussianPastValues k h)
  have : ∀ s, IsMarkovKernel (canonicalKernel P (fun ω ↦ gaussianPastEval e k h (Θ ω))
      (fun ω ↦ gaussianFutureEval e k m s (Θ ω))) := fun s ↦ canonicalKernel_markov (hg' s)
  have hmap := (ProbabilityMeasure.continuous_map
    (gaussianFutureSplit d k m).continuous).comp hcont
  convert hmap using 1
  funext s
  apply Subtype.ext
  exact gaussianTailKernel_apply e P Θ he hΘ k m h s

end ProbabilityTheory.SequentialEvaluation
