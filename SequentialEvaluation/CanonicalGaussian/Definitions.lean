module

public import SequentialEvaluation.SeqDisCriterion.Definitions
public import GaussianConditionalDistribution.Factorization
public import GaussianConditionalDistribution.Continuity

/-! Finite coordinate vectors for Gaussian observations with varying block dimensions. -/

@[expose] public section

namespace ProbabilityTheory.SequentialEvaluation

open MeasureTheory
open GaussianConditionalDistribution

universe v

/-- Coordinate labels of all observations strictly before step `n`. -/
@[reducible] def GaussianPastIndex (d : ℕ → ℕ) : ℕ → Type
  | 0 => Empty
  | n+1 => GaussianPastIndex d n ⊕ Fin (d n)

/-- Coordinate labels of the next `m` observation blocks, starting at step `k`. -/
@[reducible] def GaussianFutureIndex (d : ℕ → ℕ) : ℕ → ℕ → Type
  | _, 0 => Empty
  | k, m+1 => Fin (d k) ⊕ GaussianFutureIndex d (k+1) m

instance gaussianPastIndexFintype (d : ℕ → ℕ) : ∀ n, Fintype (GaussianPastIndex d n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n+1 => by
    letI := gaussianPastIndexFintype d n
    exact inferInstanceAs (Fintype (GaussianPastIndex d n ⊕ Fin (d n)))

instance gaussianFutureIndexFintype (d : ℕ → ℕ) : ∀ k m, Fintype (GaussianFutureIndex d k m)
  | _, 0 => inferInstanceAs (Fintype Empty)
  | k, m+1 => by
    letI := gaussianFutureIndexFintype d (k+1) m
    exact inferInstanceAs (Fintype (Fin (d k) ⊕ GaussianFutureIndex d (k+1) m))

/-- Reassemble a flat finite coordinate vector into the criterion's nested future blocks. -/
noncomputable def gaussianFutureSplit (d : ℕ → ℕ) : ∀ k m,
    (GaussianFutureIndex d k m → ℝ) ≃ₜ Future (fun n ↦ Fin (d n) → ℝ) k m
  | _, 0 => Homeomorph.homeomorphOfUnique _ _
  | k, m+1 =>
    Homeomorph.sumArrowHomeomorphProdArrow.trans
      ((Homeomorph.refl _).prodCongr (gaussianFutureSplit d (k+1) m))

variable {d : ℕ → ℕ} {𝕏 : ℕ → Type} {𝕋 : Type v}

local notation "ℍ" => History PUnit 𝕏 (fun n ↦ Fin (d n) → ℝ)

/-- Collect the observed numerical values from a history into one finite vector. -/
def gaussianPastValues : ∀ n, ℍ n → (GaussianPastIndex d n → ℝ)
  | 0, _ => fun i ↦ isEmptyElim i
  | n+1, h => Sum.elim (gaussianPastValues n h.1.1) h.2

/-- Evaluate a parameter at all past locations recorded in a history. -/
def gaussianPastEval (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)) :
    ∀ n, ℍ n → 𝕋 → (GaussianPastIndex d n → ℝ)
  | 0, _, _ => fun i ↦ isEmptyElim i
  | n+1, h, θ => Sum.elim (gaussianPastEval e n h.1.1 θ) (e n (θ,h.1.2))

/-- Evaluate a parameter at all coordinates of a finite future-location vector. -/
def gaussianFutureEval (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)) :
    ∀ k m, Future 𝕏 k m → 𝕋 → (GaussianFutureIndex d k m → ℝ)
  | _, 0, _, _ => fun i ↦ isEmptyElim i
  | k, m+1, s, θ => Sum.elim (e k (θ,s.1)) (gaussianFutureEval e (k+1) m s.2 θ)

/-- The process index corresponding to a past observation coordinate. -/
def gaussianPastPoint : ∀ n, ℍ n → GaussianPastIndex d n → (Σ j, 𝕏 j × Fin (d j))
  | 0, _, i => isEmptyElim i
  | n+1, h, Sum.inl i => gaussianPastPoint n h.1.1 i
  | n+1, h, Sum.inr i => ⟨n,h.1.2,i⟩

/-- The process index corresponding to a future observation coordinate. -/
def gaussianFuturePoint : ∀ k m, Future 𝕏 k m → GaussianFutureIndex d k m → (Σ j, 𝕏 j × Fin (d j))
  | _, 0, _, i => isEmptyElim i
  | k, _m+1, s, Sum.inl i => ⟨k,s.1,i⟩
  | k, m+1, s, Sum.inr i => gaussianFuturePoint (k+1) m s.2 i

/-- Reading a past coordinate agrees with evaluation at its labelled process point. -/
lemma gaussianPastEval_point (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)) :
    ∀ n (h : ℍ n) θ i, gaussianPastEval e n h θ i =
      e (gaussianPastPoint n h i).1 (θ,(gaussianPastPoint n h i).2.1)
        (gaussianPastPoint n h i).2.2
  | 0, _, _, i => isEmptyElim i
  | n+1, h, θ, Sum.inl i => gaussianPastEval_point e n h.1.1 θ i
  | _n+1, _, _, Sum.inr _ => rfl

/-- Reading a future coordinate agrees with evaluation at its labelled process point. -/
lemma gaussianFutureEval_point (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)) :
    ∀ k m (s : Future 𝕏 k m) θ i, gaussianFutureEval e k m s θ i =
      e (gaussianFuturePoint k m s i).1 (θ,(gaussianFuturePoint k m s i).2.1)
        (gaussianFuturePoint k m s i).2.2
  | _, 0, _, _, i => isEmptyElim i
  | _, _+1, _, _, Sum.inl _ => rfl
  | k, m+1, s, θ, Sum.inr i => gaussianFutureEval_point e (k+1) m s.2 θ i

/-- Flat Gaussian future vectors represent exactly the evaluations used by the criterion. -/
lemma gaussianFutureSplit_eval (e : ∀ n, 𝕋 × 𝕏 n → (Fin (d n) → ℝ)) :
    ∀ k m (s : Future 𝕏 k m) θ,
      gaussianFutureSplit d k m (gaussianFutureEval e k m s θ) = evaluate e k m (θ,s)
  | _, 0, _, _ => rfl
  | k, m+1, s, θ => by
    change (e k (θ,s.1),
      gaussianFutureSplit d (k+1) m (gaussianFutureEval e (k+1) m s.2 θ)) = _
    rw [gaussianFutureSplit_eval]
    rfl

end ProbabilityTheory.SequentialEvaluation
