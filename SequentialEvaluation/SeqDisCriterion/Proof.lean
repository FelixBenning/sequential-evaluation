module

public import SequentialEvaluation.Existence
public import SequentialEvaluation.SeqDisCriterion.Tails

/-! Supporting arguments for the sequential disintegration criterion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}

local notation "ℍ" => History 𝕎 𝕏 𝕐

variable {Ω : Type*}

/-- Extracting the initial-information coordinate from an actual evaluation history
recovers `W`, regardless of how many observations have been appended. -/
@[simp] lemma initial_history (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Θ : Ω → 𝕋) (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n) :
    ∀ n ω, initial n (history e Θ W X n ω) = W ω
  | 0, _ => rfl
  | n+1, ω => initial_history e Θ W X n ω

variable [MeasurableSpace 𝕎] [∀ n, MeasurableSpace (𝕏 n)]
  [∀ n, MeasurableSpace (𝕐 n)] [MeasurableSpace Ω]

/-- Extract the conditional-law conclusion at the last step `k + n` from plug-in consistency
for the `n + 1` steps starting at `k`. -/
lemma PICFrom.last {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} {P : Measure Ω} {Θ : Ω → 𝕋}
    {W : Ω → 𝕎} {X : ∀ n, Ω → 𝕏 n}
    {π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)} (k n : ℕ)
    (hpic : PICFrom e P Θ W X π k (n+1)) :
    HasCondDistrib (fun ω ↦ e (k+n) (Θ ω,X (k+n) ω))
      (fun ω ↦ (history e Θ W X (k+n) ω,X (k+n) ω)) (π (k+n)) P := by
  induction n generalizing k with
  | zero => simpa using hpic.1
  | succ n ih =>
    let R : ℕ → Prop := fun j ↦ HasCondDistrib (fun ω ↦ e j (Θ ω,X j ω))
      (fun ω ↦ (history e Θ W X j ω,X j ω)) (π j) P
    exact Eq.mp (congrArg R (show (k+1)+n = k+(n+1) from by omega)) (ih (k+1) hpic.2)

variable [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋]
  [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
  [∀ n, TopologicalSpace (𝕐 n)] [∀ n, PolishSpace (𝕐 n)] [∀ n, BorelSpace (𝕐 n)]

omit [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋]
  [∀ n, SecondCountableTopology (𝕏 n)] in
/-- Specialize tail continuity over all histories with a given initial state to the actual
random history. Since its initial coordinate is `W`, the same exceptional null set applies. -/
lemma RegularTails.at_history {π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)}
    [∀ n, IsMarkovKernel (π n)] {P : Measure Ω} {W : Ω → 𝕎} {k m : ℕ}
    (hreg : RegularTails π P W k m) (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Θ : Ω → 𝕋) (X : ∀ n, Ω → 𝕏 n) :
    ∀ᵐ ω ∂P, Continuous
      (fun s ↦ (tail π k m (history e Θ W X k ω,s)).toProbabilityMeasure) := by
  have h : ∀ᵐ ω ∂P, ∀ h : ℍ k, initial k h = W ω →
      Continuous (fun s ↦ (tail π k m (h,s)).toProbabilityMeasure) := by
    cases m with
    | zero => exact hreg
    | succ m => exact hreg.1
  filter_upwards [h] with ω hω
  exact hω _ (initial_history e Θ W X k ω)

/-- The constructed predictive kernels satisfy `RegularTails` on any finite window where
the evaluations are continuous. Their tail continuity holds at every history, so it supplies
the required almost-sure statement for any initial-information map and measure. -/
theorem canonical_regularTails
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (P : Measure Ω) (W : Ω → 𝕎) :
    letI : ∀ n, IsMarkovKernel (predictive e Pi_init n) := fun n ↦ predictive_markov he Pi_init n
    ∀ k m, ContinuousEvaluations e k m → RegularTails (predictive e Pi_init) P W k m := by
  have : ∀ n, IsMarkovKernel (predictive e Pi_init n) := fun n ↦ predictive_markov he Pi_init n
  intro k m
  induction m generalizing k with
  | zero =>
    intro hc
    exact ae_of_all _ fun _ h _ ↦ canonical_tails_continuous e he Pi_init k 0 hc h
  | succ m ih =>
    intro hc
    exact ⟨ae_of_all _ (fun _ h _ ↦ canonical_tails_continuous e he Pi_init k (m+1) hc h),
      ih (k+1) hc.2⟩

omit [StandardBorelSpace 𝕋] [Nonempty 𝕋] in
/-- Make the exceptional null set independent of the future locations.
Equality between a candidate tail and a posterior pushforward for each fixed location vector
extends to simultaneous equality for all such vectors, using continuity and separability. -/
lemma uniform_tail_eq
    {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} (he : ∀ n, Measurable (e n))
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) [∀ n, IsMarkovKernel (π n)]
    (P : Measure Ω) (k m : ℕ) (hc : ContinuousEvaluations e k m)
    (Pi : Kernel (ℍ k) 𝕋) [IsMarkovKernel Pi]
    (h : Ω → ℍ k)
    (hπ : ∀ᵐ ω ∂P, Continuous (fun s ↦ (tail π k m (h ω,s)).toProbabilityMeasure))
    (heq : ∀ s, ∀ᵐ ω ∂P,
      tail π k m (h ω,s) = (Pi (h ω)).map (fun θ ↦ evaluate e k m (θ,s))) :
    ∀ᵐ ω ∂P, ∀ s, tail π k m (h ω,s) =
      (Pi (h ω)).map (fun θ ↦ evaluate e k m (θ,s)) := by
  have hPi : ∀ ω, Continuous (fun s ↦ (Pi (h ω)).toProbabilityMeasure.map
      (fun θ ↦ evaluate e k m (θ,s))) := fun ω ↦
    continuous_pushforward _ _
      (fun s ↦ (measurable_evaluate he k m).comp (measurable_id.prodMk measurable_const))
      (continuous_evaluate_finite hc)
  have hp := ae_forall_eq_of_continuous P hπ (ae_of_all _ hPi) (fun s ↦ ?_)
  · filter_upwards [hp] with ω hω s
    exact congrArg ProbabilityMeasure.toMeasure (hω s)
  · filter_upwards [heq s] with ω hω
    exact Subtype.ext hω

/-- Collect the coordinates of an indexed location family into a finite future-location vector. -/
def tuple (f : ∀ n, 𝕏 n) : ∀ k m, Future 𝕏 k m
  | _, 0 => PUnit.unit
  | k, m+1 => (f k, tuple f (k+1) m)

/-- Propagate plug-in consistency over the remaining finite horizon.
Assume the candidate tail at the current random history agrees with the posterior
pushforward simultaneously for all future locations. At each step, identify and disintegrate
the joint conditional law of the next observation and remaining evaluations, then use
continuity to obtain simultaneous tail equality for the next induction step. -/
theorem criterion_induction
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi : ∀ n, Kernel (ℍ n) 𝕋) [∀ n, IsMarkovKernel (Pi n)]
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) [∀ n, IsMarkovKernel (π n)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝕋) (W : Ω → 𝕎) (X : ∀ n, Ω → 𝕏 n)
    (hΘ : Measurable Θ) (hW : Measurable W) (hX : ∀ n, Measurable (X n))
    (hp : ∀ n, HasCondDistrib Θ (history e Θ W X n) (Pi n) P)
    (hci : ∀ n, CondIndependent P Θ (history e Θ W X n) (X n))
    (k m : ℕ) (hc : ContinuousEvaluations e k m) (hreg : RegularTails π P W k m)
    (heq : ∀ᵐ ω ∂P, ∀ s, tail π k m (history e Θ W X k ω,s) =
      (Pi k (history e Θ W X k ω)).map (fun θ ↦ evaluate e k m (θ,s))) :
    PICFrom e P Θ W X π k m := by
  classical
  induction m generalizing k with
  | zero => trivial
  | succ m ih =>
    have := tail_markov π k (m+1)
    have := tail_markov π (k+1) m
    have hh := measurable_history he hΘ hW hX
    have hbase := (hci k).extend (hp k) hΘ (hh k) (hX k)
    have hjoint : ∀ s : Future 𝕏 (k+1) m,
        HasCondDistrib (fun ω ↦ (e k (Θ ω,X k ω), evaluate e (k+1) m (Θ ω,s)))
          (fun ω ↦ (history e Θ W X k ω,X k ω))
          (π k ⊗ₖ (tail π (k+1) m).comap (fun h ↦ (h,s)) (by fun_prop)) P := by
      intro s
      have hfm : Measurable (fun θ ↦ evaluate e (k+1) m (θ,s)) :=
        (measurable_evaluate he (k+1) m).comp (measurable_id.prodMk measurable_const)
      let f : (ℍ k × 𝕏 k) × 𝕋 → 𝕐 k × Future 𝕐 (k+1) m :=
        fun p ↦ (e k (p.2,p.1.2), evaluate e (k+1) m (p.2,s))
      have hf : Measurable f :=
        ((he k).comp (measurable_snd.prodMk measurable_fst.snd)).prodMk
          (hfm.comp measurable_snd)
      have hj := hasCondDistrib_mapWithInput hbase hf
      have hj' : HasCondDistrib
          (fun ω ↦ (e k (Θ ω,X k ω), evaluate e (k+1) m (Θ ω,s)))
          (fun ω ↦ (history e Θ W X k ω,X k ω))
          ((tail π k (m+1)).comap (fun p ↦ (p.1,(p.2,s))) (by fun_prop)) P := by
        apply HasCondDistrib.congr_ae hj
        filter_upwards [heq] with ω hω
        rw [mapWithInput_apply _ hf, Kernel.prodMkRight_apply, Kernel.comap_apply]
        exact (hω (X k ω,s)).symm
      rw [tail_section] at hj'
      exact hj'
    let ω₀ := (nonempty_of_isProbabilityMeasure P).some
    have hpred := (hjoint (tuple (fun n ↦ X n ω₀) (k+1) m)).fst
    rw [Kernel.fst_compProd] at hpred
    refine ⟨hpred, ih (k+1) hc.2 hreg.2 ?_⟩
    apply uniform_tail_eq he π P (k+1) m hc.2 (Pi (k+1))
      (history e Θ W X (k+1)) (hreg.2.at_history e Θ X)
    intro s
    have hm : Measurable (fun θ ↦ evaluate e (k+1) m (θ,s)) :=
      (measurable_evaluate he (k+1) m).comp (measurable_id.prodMk measurable_const)
    have hnext : HasCondDistrib (fun ω ↦ evaluate e (k+1) m (Θ ω,s))
        (history e Θ W X (k+1))
        ((tail π (k+1) m).comap (fun h ↦ (h,s)) (by fun_prop)) P :=
      (hjoint s).of_compProd
    have hcan := (hp (k+1)).comp_left hm
    have hnext_eq := ae_of_ae_map (hh (k+1)).aemeasurable
      (HasCondDistrib.unique hnext hcan)
    filter_upwards [hnext_eq] with ω hω
    rw [Kernel.comap_apply, Kernel.map_apply _ hm] at hω
    exact hω

end ProbabilityTheory.SequentialEvaluation
