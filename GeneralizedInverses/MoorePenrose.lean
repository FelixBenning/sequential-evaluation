module

public import GeneralizedInverses.Basic

/-! Existence of the Moore-Penrose inverse via the constructions in
Ben-Israel and Greville, Chapter 1, Theorems 3 and 4. -/

@[expose] public section

namespace GeneralizedInverses

open Matrix

variable {𝕜 m n : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype n]

/-- An inner inverse of the Gram matrix solves the associated normal equation on the left. -/
lemma gram_innerInverse_left (A : Matrix m n 𝕜) {B : Matrix n n 𝕜}
    (hB : IsInnerInverse (Aᴴ * A) B) : A * B * (Aᴴ * A) = A := by
  classical
  have hz : (Aᴴ * A) * (B * (Aᴴ * A) - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hB, sub_self]
  have := (Matrix.conjTranspose_mul_self_mul_eq_zero A _).1 hz
  simpa only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] using this

/-- The companion normal equation, with the Gram matrix on the left. -/
lemma gram_innerInverse_right (A : Matrix m n 𝕜) {B : Matrix n n 𝕜}
    (hB : IsInnerInverse (Aᴴ * A) B) : (Aᴴ * A) * B * Aᴴ = Aᴴ := by
  classical
  have hz : ((Aᴴ * A) * B - 1) * (Aᴴ * A) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hB, sub_self]
  have := (Matrix.mul_conjTranspose_mul_self_eq_zero A _).1 hz
  simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using this

/-- The Gram construction gives a reflexive inverse satisfying Penrose equation (3)
(Chapter 1, Theorem 3). -/
theorem exists_leftHermitian_reflexive (A : Matrix m n 𝕜) :
    ∃ Y, IsReflexiveInverse A Y ∧ IsLeftHermitian A Y := by
  obtain ⟨B, hB⟩ := exists_innerInverse (Aᴴ * A)
  let U := B * Aᴴ
  have hHU : (Aᴴ * A) * U = Aᴴ := by
    simpa only [U, Matrix.mul_assoc] using gram_innerInverse_right A hB
  have hAU : A = Uᴴ * (Aᴴ * A) := by
    have ht := congrArg Matrix.conjTranspose hHU
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using ht.symm
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · change A * (B * Aᴴ) * A = A
    simpa only [Matrix.mul_assoc] using gram_innerInverse_left A hB
  · change (B * Aᴴ) * A * (B * Aᴴ) = B * Aᴴ
    calc
      (B * Aᴴ) * A * (B * Aᴴ) = B * ((Aᴴ * A) * B * Aᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = B * Aᴴ := by rw [gram_innerInverse_right A hB]
  · change (A * U)ᴴ = A * U
    calc
      (A * U)ᴴ = (Uᴴ * (Aᴴ * A) * U)ᴴ := congrArg Matrix.conjTranspose
        (congrArg (· * U) hAU)
      _ = Uᴴ * (Aᴴ * A) * U := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = A * U := (congrArg (· * U) hAU).symm

omit [PartialOrder 𝕜] [StarOrderedRing 𝕜] in
/-- Combining a `{1,4}`-inverse and a `{1,3}`-inverse produces the Moore-Penrose inverse
(Chapter 1, Theorem 4). -/
theorem combine_moorePenrose {A : Matrix m n 𝕜} {Y Z : Matrix n m 𝕜}
    (hY : IsInnerInverse A Y) (hZ : IsInnerInverse A Z)
    (h3 : IsLeftHermitian A Y) (h4 : IsRightHermitian A Z) :
    IsMoorePenroseInverse A (Z * A * Y) := by
  have hl : A * (Z * A * Y) = A * Y := by
    calc
      A * (Z * A * Y) = (A * Z * A) * Y := by simp only [Matrix.mul_assoc]
      _ = A * Y := by rw [hZ]
  have hr : (Z * A * Y) * A = Z * A := by
    calc
      (Z * A * Y) * A = Z * (A * Y * A) := by simp only [Matrix.mul_assoc]
      _ = Z * A := by rw [hY]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change A * (Z * A * Y) * A = A
    rw [hl, hY]
  · change (Z * A * Y) * A * (Z * A * Y) = Z * A * Y
    rw [hr]
    calc
      (Z * A) * (Z * A * Y) = Z * (A * Z * A) * Y := by
        simp only [Matrix.mul_assoc]
      _ = Z * A * Y := by rw [hZ]
  · change (A * (Z * A * Y))ᴴ = A * (Z * A * Y)
    rw [hl]
    exact h3
  · change ((Z * A * Y) * A)ᴴ = (Z * A * Y) * A
    rw [hr]
    exact h4

/-- Every finite rectangular matrix has a Moore-Penrose inverse. -/
theorem exists_moorePenroseInverse (A : Matrix m n 𝕜) : ∃ G, IsMoorePenroseInverse A G := by
  obtain ⟨Y, hY, h3⟩ := exists_leftHermitian_reflexive A
  obtain ⟨V, hV, hV3⟩ := exists_leftHermitian_reflexive Aᴴ
  have hZ : IsInnerInverse A Vᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hV.inner.conjTranspose
  have h4 : IsRightHermitian A Vᴴ := by
    have hh : (Aᴴ * V)ᴴ = Aᴴ * V := hV3
    change (Vᴴ * A)ᴴ = Vᴴ * A
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hh.symm
  exact ⟨_, combine_moorePenrose hY.inner hZ h3 h4⟩

/-- The unique Moore-Penrose inverse, defined for rectangular and singular matrices. -/
noncomputable def moorePenrose (A : Matrix m n 𝕜) : Matrix n m 𝕜 :=
  (exists_moorePenroseInverse A).choose

@[inherit_doc]
scoped postfix:1024 "†" => GeneralizedInverses.moorePenrose

/-- The chosen Moore-Penrose inverse satisfies all four Penrose equations. -/
theorem moorePenrose_spec (A : Matrix m n 𝕜) : IsMoorePenroseInverse A A† :=
  (exists_moorePenroseInverse A).choose_spec

end GeneralizedInverses
