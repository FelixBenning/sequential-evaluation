module

public import SequentialEvaluation.Existence.Construction
public import SequentialEvaluation.SeqDisCriterion.Definitions
public import SequentialEvaluation.SeqDisCriterion.Continuity

/-! Evaluation pushforwards, tail identities, and weak continuity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}
  [MeasurableSpace 𝕋] [MeasurableSpace 𝕎]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)]

local notation "ℍ" => History 𝕎 𝕏 𝕐

/-- Combining finitely many measurable evaluation maps gives a jointly measurable map
from the parameter and future locations to the vector of their evaluations. -/
lemma measurable_evaluate {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} (he : ∀ n, Measurable (e n)) :
    ∀ k m, Measurable (evaluate e k m)
  | _, 0 => measurable_const
  | k, m+1 => ((he k).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((measurable_evaluate he (k+1) m).comp (measurable_fst.prodMk measurable_snd.snd))

omit [MeasurableSpace 𝕋] [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)] in
/-- Convert continuity at every index below `N` into `ContinuousEvaluations` on any finite
window starting at `k` with `m` steps and satisfying `k + m ≤ N`. -/
lemma continuousEvaluations_of_bound
    [∀ n, TopologicalSpace (𝕏 n)] [∀ n, TopologicalSpace (𝕐 n)]
    {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} {N : ℕ}
    (hc : ∀ j, j < N → ∀ θ, Continuous (fun x ↦ e j (θ,x))) :
    ∀ k m, k+m ≤ N → ContinuousEvaluations e k m := by
  intro k m
  induction m generalizing k with
  | zero => intro _; trivial
  | succ m ih =>
    intro h
    exact ⟨hc k (by omega), ih (k+1) (by omega)⟩

omit [MeasurableSpace 𝕋] [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)] in
/-- For each fixed parameter, the finite vector of evaluations varies continuously with
the future locations whenever the individual evaluation maps are continuous on that window.
No topology on the parameter space is required. -/
lemma continuous_evaluate_finite
    [∀ n, TopologicalSpace (𝕏 n)] [∀ n, TopologicalSpace (𝕐 n)]
    {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} {k m : ℕ} (hc : ContinuousEvaluations e k m) :
    ∀ θ, Continuous (fun s ↦ evaluate e k m (θ,s)) := by
  induction m generalizing k with
  | zero => exact fun _ ↦ continuous_const
  | succ m ih =>
    exact fun θ ↦ ((hc.1 θ).comp continuous_fst).prodMk ((ih hc.2 θ).comp continuous_snd)

/-- Fixing the later locations factors the tail kernel into its first prediction and the
remaining tail at the updated history. This equality of kernels is used to disintegrate
the joint conditional law into the first observation and the remaining evaluations. -/
lemma tail_section (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n))
    [∀ n, IsMarkovKernel (π n)] (k m : ℕ) (s : Future 𝕏 (k+1) m) :
    (tail π k (m+1)).comap (fun p ↦ (p.1, (p.2, s))) (by fun_prop) =
      π k ⊗ₖ (tail π (k+1) m).comap (fun p ↦ (p, s)) (by fun_prop) := by
  have := tail_markov π (k+1) m
  ext p u hu
  rw [Kernel.comap_apply]
  change (((π k).comap (fun p ↦ (p.1,p.2.1)) (by fun_prop)) ⊗ₖ
    (tail π (k+1) m).comap (fun p ↦ (((p.1.1,p.1.2.1),p.2),p.1.2.2)) (by fun_prop))
      (p.1,(p.2,s)) u = _
  rw [Kernel.compProd_apply hu, Kernel.compProd_apply hu]
  rfl

/-- At a fixed history and location, the joint-step law is the pushforward of the parameter
law by `θ ↦ (e (θ, x), θ)`: evaluate the parameter and retain it as the second coordinate. -/
lemma jointStep_apply [StandardBorelSpace 𝕋] [Nonempty 𝕋]
    {𝕊 𝔸 𝔹 : Type*} [MeasurableSpace 𝕊] [MeasurableSpace 𝔸] [MeasurableSpace 𝔹]
    (κ : Kernel 𝕊 𝕋) [IsMarkovKernel κ] {e : 𝕋 × 𝔸 → 𝔹} (he : Measurable e)
    (p : 𝕊 × 𝔸) :
    jointStep κ e p = (κ p.1).map (fun θ ↦ (e (θ,p.2),θ)) := by
  exact mapWithInput_apply (κ.prodMkRight 𝔸)
    (show Measurable (fun q : (𝕊 × 𝔸) × 𝕋 ↦ (e (q.2,q.1.2),q.2)) from by fun_prop) p

/-- Expand a tail law at a fixed history, first location, and remaining future locations.
First draw the next observation from `π k`; then apply the remaining tail kernel to the
history extended by that location and observation. -/
lemma tail_succ_apply (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n))
    [∀ n, IsMarkovKernel (π n)] (k m : ℕ)
    (h : ℍ k) (x : 𝕏 k) (s : Future 𝕏 (k+1) m) :
    tail π k (m+1) (h,(x,s)) = π k (h,x) ⊗ₘ
      (tail π (k+1) m).comap (fun y ↦ (((h,x),y),s)) (by fun_prop) := by
  have := tail_markov π (k+1) m
  have heq := congrArg (fun κ ↦ κ (h,x)) (tail_section π k m s)
  rw [Kernel.comap_apply, Kernel.compProd_apply_eq_compProd_sectR] at heq
  exact heq

/-- The posterior recursion identifies every iterated predictive tail with the pushforward
of the current posterior by the finite evaluation map. The equality holds for all histories
and future locations; backward induction is implemented by induction on the tail length. -/
theorem tail_pushforward [StandardBorelSpace 𝕋] [Nonempty 𝕋]
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi : ∀ n, Kernel (ℍ n) 𝕋) [∀ n, IsMarkovKernel (Pi n)]
    (π : ∀ n, Kernel (ℍ n × 𝕏 n) (𝕐 n)) [∀ n, IsMarkovKernel (π n)]
    (hrec : ∀ n, π n ⊗ₖ Pi (n+1) = jointStep (Pi n) (e n)) :
    ∀ k m h s, tail π k m (h,s) = (Pi k h).map (fun θ ↦ evaluate e k m (θ,s)) := by
  intro k m
  induction m generalizing k with
  | zero =>
    intro h s
    simp [tail, evaluate, Kernel.deterministic_apply, Measure.map_const]
  | succ m ih =>
    intro h s
    rcases s with ⟨x,s⟩
    have hf : Measurable (fun θ ↦ evaluate e (k+1) m (θ,s)) :=
      (measurable_evaluate he (k+1) m).comp (measurable_id.prodMk measurable_const)
    have hrest : (tail π (k+1) m).comap (fun y ↦ (((h,x),y),s)) (by fun_prop) =
        ((Pi (k+1)).sectR (h,x)).map (fun θ ↦ evaluate e (k+1) m (θ,s)) := by
      apply Kernel.ext
      intro y
      rw [Kernel.comap_apply, Kernel.map_apply _ hf, Kernel.sectR_apply]
      exact ih (k+1) ((h,x),y) s
    have hr := congrArg (fun κ ↦ κ (h,x)) (hrec k)
    rw [Kernel.compProd_apply_eq_compProd_sectR, jointStep_apply _ (he k)] at hr
    rw [tail_succ_apply, hrest, Measure.compProd_map hf, hr,
      Measure.map_map (measurable_id.prodMap hf)
        (show Measurable (fun θ ↦ (e k (θ,x),θ)) from by fun_prop)]
    rfl

/-- Tails of the constructed predictive kernels are weakly continuous in the future
locations at every fixed history, provided the evaluations are continuous on that window.
This follows by expressing each tail as a posterior pushforward. -/
theorem canonical_tails_continuous [StandardBorelSpace 𝕋] [Nonempty 𝕋]
    [∀ n, StandardBorelSpace (𝕐 n)]
    [∀ n, TopologicalSpace (𝕏 n)] [∀ n, SecondCountableTopology (𝕏 n)]
    [∀ n, TopologicalSpace (𝕐 n)] [∀ n, PolishSpace (𝕐 n)] [∀ n, BorelSpace (𝕐 n)]
    (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n) (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] :
    letI : ∀ n, IsMarkovKernel (predictive e Pi_init n) := fun n ↦ predictive_markov he Pi_init n
    ∀ k m, ContinuousEvaluations e k m → ∀ h,
      Continuous (fun s ↦ (tail (predictive e Pi_init) k m (h,s)).toProbabilityMeasure) := by
  have : ∀ n, IsMarkovKernel (predictive e Pi_init n) := fun n ↦ predictive_markov he Pi_init n
  intro k m hc h
  have hpush := tail_pushforward e he (posterior e Pi_init) (predictive e Pi_init)
    (posterior_recursion e Pi_init)
  have hcont := continuous_pushforward (posterior e Pi_init k h).toProbabilityMeasure
    (fun s θ ↦ evaluate e k m (θ,s))
    (fun s ↦ (measurable_evaluate he k m).comp (measurable_id.prodMk measurable_const))
    (continuous_evaluate_finite hc)
  convert hcont using 1
  funext s
  exact Subtype.ext (hpush k m h s)

end ProbabilityTheory.SequentialEvaluation
