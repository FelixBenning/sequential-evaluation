module

public import SequentialEvaluation.Existence.Conditional

/-! Recursive kernel construction and its elementary properties. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory.SequentialEvaluation

universe u v

variable {𝕋 : Type v} {𝕎 : Type u} {𝕏 𝕐 : ℕ → Type u}
  [MeasurableSpace 𝕋] [StandardBorelSpace 𝕋] [Nonempty 𝕋] [MeasurableSpace 𝕎]
  [∀ n, MeasurableSpace (𝕏 n)] [∀ n, MeasurableSpace (𝕐 n)]
  [∀ n, StandardBorelSpace (𝕐 n)]

local notation "ℍ" => History 𝕎 𝕏 𝕐

omit [StandardBorelSpace 𝕋] [Nonempty 𝕋] in
/-- The joint-step kernel is a probability kernel when the parameter kernel is a probability
kernel and the evaluation map is measurable. Pairing an evaluation with its parameter and
pushing forward preserves total mass one. -/
lemma jointStep_markov {𝕊 𝔸 𝔹 : Type*}
    [MeasurableSpace 𝕊] [MeasurableSpace 𝔸] [MeasurableSpace 𝔹]
    (κ : Kernel 𝕊 𝕋) [IsMarkovKernel κ] {e : 𝕋 × 𝔸 → 𝔹} (he : Measurable e) :
    IsMarkovKernel (jointStep κ e) :=
  Kernel.IsMarkovKernel.map _ ((he.comp (measurable_snd.prodMk measurable_fst.snd)).prodMk
    measurable_snd)

/-- The joint-step kernel is finite whenever the parameter kernel is finite. -/
instance jointStep_finite {𝕊 𝔸 𝔹 : Type*}
    [MeasurableSpace 𝕊] [MeasurableSpace 𝔸] [MeasurableSpace 𝔹]
    (κ : Kernel 𝕊 𝕋) [IsFiniteKernel κ] (e : 𝕋 × 𝔸 → 𝔹) :
    IsFiniteKernel (jointStep κ e) := by
  unfold jointStep
  infer_instance

/-- Construct the posterior kernels recursively by disintegrating each joint-step kernel.
The returned pair stores each kernel together with its Markov property, so the next step
can use it as a probability kernel. -/
noncomputable def posteriorWithProof (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [hPi_init : IsMarkovKernel Pi_init] :
    ∀ n, {κ : Kernel (ℍ n) 𝕋 // IsMarkovKernel κ}
  | 0 => ⟨Pi_init, hPi_init⟩
  | n+1 =>
    let κ := posteriorWithProof e Pi_init n
    haveI := κ.property
    ⟨(jointStep κ.val (e n)).condKernel,
      Kernel.instIsMarkovKernelCondKernel (jointStep κ.val (e n))⟩

/-- The recursively constructed posterior kernels `Πₙ` in the paper. -/
noncomputable def posterior (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) : Kernel (ℍ n) 𝕋 :=
  (posteriorWithProof e Pi_init n).val

/-- Every recursively constructed posterior kernel has total mass one at every history. -/
instance posterior_markov (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) : IsMarkovKernel (posterior e Pi_init n) :=
  (posteriorWithProof e Pi_init n).property

/-- The recursively constructed posterior at step zero is the prescribed initial kernel. -/
@[simp] lemma posterior_zero (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] : posterior e Pi_init 0 = Pi_init := rfl

/-- Unfold one step of the posterior construction: the next posterior is the conditional
kernel obtained by disintegrating the joint law of the next observation and parameter. -/
lemma posterior_succ (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) :
    posterior e Pi_init (n+1) = (jointStep (posterior e Pi_init n) (e n)).condKernel := rfl

/-- The corresponding prediction kernels `πₙ` in the paper. -/
noncomputable def predictive (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) :
    Kernel (ℍ n × 𝕏 n) (𝕐 n) :=
  (jointStep (posterior e Pi_init n) (e n)).fst

/-- The predictive kernel is finite as a marginal of the finite joint-step kernel. -/
instance predictive_finite (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) :
    IsFiniteKernel (predictive e Pi_init n) := by
  unfold predictive
  infer_instance

/-- The predictive kernel is a probability kernel when the evaluation maps are measurable.
It is the observation marginal of the joint-step probability kernel. -/
lemma predictive_markov {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} (he : ∀ n, Measurable (e n))
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) :
    IsMarkovKernel (predictive e Pi_init n) := by
  have := jointStep_markov (posterior e Pi_init n) (he n)
  unfold predictive
  infer_instance

/-- Factor the joint-step kernel into the predictive kernel and the updated posterior.
This is the paper's recursion identity, holding as an equality of kernels at every history
and location, independently of any evaluation policy. -/
theorem posterior_recursion (e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n)
    (Pi_init : Kernel 𝕎 𝕋) [IsMarkovKernel Pi_init] (n : ℕ) :
    predictive e Pi_init n ⊗ₖ posterior e Pi_init (n+1) =
      jointStep (posterior e Pi_init n) (e n) := by
  rw [posterior_succ]
  exact Kernel.disintegrate _ _

variable {Ω : Type*} [MeasurableSpace Ω]

omit [StandardBorelSpace 𝕋] [Nonempty 𝕋] [∀ n, StandardBorelSpace (𝕐 n)] in
/-- The history through, but excluding, step `n` is measurable when the initial information,
parameter, locations, and evaluation maps are measurable. No standard Borel assumption
on the location spaces is needed. -/
lemma measurable_history {e : ∀ n, 𝕋 × 𝕏 n → 𝕐 n} (he : ∀ n, Measurable (e n))
    {Θ : Ω → 𝕋} {W : Ω → 𝕎} {X : ∀ n, Ω → 𝕏 n}
    (hΘ : Measurable Θ) (hW : Measurable W) (hX : ∀ n, Measurable (X n)) :
    ∀ n, Measurable (history e Θ W X n)
  | 0 => hW
  | n + 1 => (measurable_history he hΘ hW hX n |>.prodMk (hX n)).prodMk
      ((he n).comp (hΘ.prodMk (hX n)))

end ProbabilityTheory.SequentialEvaluation
