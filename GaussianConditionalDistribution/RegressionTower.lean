module

public import GaussianConditionalDistribution.Vector

/-! Compatibility of canonical regression under nested finite observations. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory Matrix GeneralizedInverses
open scoped ENNReal ProbabilityTheory GeneralizedInverses

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] [Fintype ζ]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Splitting a finite vector indexed by a disjoint union is a continuous linear equivalence. -/
noncomputable def splitVector : (ι ⊕ κ → ℝ) ≃L[ℝ] (ι → ℝ) × (κ → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).toContinuousLinearEquiv

omit [Fintype ζ] in
/-- Regressing on the old and new observations agrees with first predicting the new
observations from the old ones. The identity holds at every old observation value,
including values outside the support of a singular observation covariance. -/
theorem regressionMap_tower
    {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)} {Z : Ω → (ζ → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hZ : ∀ k, MemLp (fun ω ↦ Z ω k) 2 P) (x : ι → ℝ) :
    regressionMap P (fun ω ↦ Sum.elim (X ω) (Y ω)) Z
      (Sum.elim x (regressionMap P X Y x)) = regressionMap P X Z x := by
  classical
  let U : Ω → (ι ⊕ κ → ℝ) := fun ω ↦ Sum.elim (X ω) (Y ω)
  have hU : ∀ q, MemLp (fun ω ↦ U ω q) 2 P := by
    intro q
    cases q with
    | inl i => exact hX i
    | inr j => exact hY j
  let A := crossCovariance P X X
  let B := crossCovariance P Z U * (crossCovariance P U U)†
  let w := A† *ᵥ x
  let v := x - A *ᵥ w
  let u : ι ⊕ κ → ℝ := Sum.elim v 0
  have hA : A.IsHermitian := crossCovariance_self_isHermitian X
  have hproj : A * (A * A†) = A := by
    rw [mul_moorePenrose_comm hA, ← Matrix.mul_assoc]
    exact (moorePenrose_spec A).inner
  have hv : A *ᵥ v = 0 := by
    change A *ᵥ (x - A *ᵥ (A† *ᵥ x)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hproj, sub_self]
  have hu : crossCovariance P U U *ᵥ u = 0 := by
    ext q
    change (∑ r, cov[fun ω ↦ U ω q, fun ω ↦ U ω r; P] * u r) = 0
    rw [Fintype.sum_sum_type]
    simp only [u, U, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact crossCovariance_annihilates_ker hX (hU q) v hv
  have hnull : regressionMap P U Z u = 0 :=
    regressionMap_eq_zero_of_covariance_mulVec_eq_zero U Z hu
  have hn : B * crossCovariance P U X = crossCovariance P Z X := by
    have h := covariance_normal_equation hU hZ
      (moorePenrose_spec (crossCovariance P U U)).inner
    ext k i
    have he := congrFun (congrFun h k) (Sum.inl i)
    simpa only [B, Matrix.mul_apply, crossCovariance, U, Sum.elim_inl] using he
  have he : Sum.elim x (regressionMap P X Y x) = crossCovariance P U X *ᵥ w + u := by
    funext q
    cases q with
    | inl i =>
      change x i = (A *ᵥ w) i + (x i - (A *ᵥ w) i)
      ring
    | inr j =>
      change ((crossCovariance P Y X * A†) *ᵥ x) j =
        (crossCovariance P Y X *ᵥ w) j + 0
      rw [← Matrix.mulVec_mulVec, add_zero]
  change regressionMap P U Z (Sum.elim x (regressionMap P X Y x)) = _
  rw [he, map_add, hnull, add_zero]
  change B *ᵥ (crossCovariance P U X *ᵥ w) =
    (crossCovariance P Z X * A†) *ᵥ x
  rw [Matrix.mulVec_mulVec, hn, ← Matrix.mulVec_mulVec]

end ProbabilityTheory.GaussianConditionalDistribution
