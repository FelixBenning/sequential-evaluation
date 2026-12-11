module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-! Generalized inverses in the sense of Ben-Israel and Greville, Chapter 1.
The four Penrose equations are separate predicates so that families of inverses
can be studied without imposing uniqueness or nonsingularity. -/

@[expose] public section

namespace GeneralizedInverses

open Matrix

variable {𝕜 m n : Type*} [Field 𝕜] [StarRing 𝕜]
  [Fintype m] [Fintype n]

/-- Penrose equation (1): an inner inverse, allowing singular rectangular matrices. -/
def IsInnerInverse (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop := A * G * A = A

/-- Penrose equation (2): an outer inverse. -/
def IsOuterInverse (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop := G * A * G = G

/-- Penrose equation (3): the projection on the observation space is Hermitian. -/
def IsLeftHermitian (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop := (A * G)ᴴ = A * G

/-- Penrose equation (4): the projection on the parameter space is Hermitian. -/
def IsRightHermitian (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop := (G * A)ᴴ = G * A

/-- A reflexive generalized inverse satisfies Penrose equations (1) and (2). -/
structure IsReflexiveInverse (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop where
  inner : IsInnerInverse A G
  outer : IsOuterInverse A G

/-- The Moore-Penrose inverse is characterized by all four Penrose equations. -/
structure IsMoorePenroseInverse (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) : Prop
    extends IsReflexiveInverse A G where
  left_hermitian : IsLeftHermitian A G
  right_hermitian : IsRightHermitian A G

/-- The family `A{1}` of inner inverses, in the notation of Chapter 1. -/
def innerInverses (A : Matrix m n 𝕜) : Set (Matrix n m 𝕜) := {G | IsInnerInverse A G}

omit [StarRing 𝕜] in
/-- The product `A G` associated with an inner inverse is idempotent. -/
lemma IsInnerInverse.left_idempotent {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsInnerInverse A G) : (A * G) * (A * G) = A * G := by
  change A * G * A = A at h
  rw [← Matrix.mul_assoc, h]

omit [StarRing 𝕜] in
/-- The product `G A` associated with an inner inverse is idempotent. -/
lemma IsInnerInverse.right_idempotent {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsInnerInverse A G) : (G * A) * (G * A) = G * A := by
  change A * G * A = A at h
  simpa only [Matrix.mul_assoc] using congrArg (G * ·) h

/-- Conjugate transposition preserves the inner-inverse equation (Chapter 1, Lemma 1(a)). -/
lemma IsInnerInverse.conjTranspose {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsInnerInverse A G) : IsInnerInverse Aᴴ Gᴴ := by
  change A * G * A = A at h
  have := congrArg Matrix.conjTranspose h
  simpa [IsInnerInverse, Matrix.conjTranspose_mul, Matrix.mul_assoc] using this

omit [StarRing 𝕜] in
/-- Any inner inverse yields a reflexive inverse by replacing `G` with `G A G`. -/
lemma IsInnerInverse.reflexive {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsInnerInverse A G) : IsReflexiveInverse A (G * A * G) := by
  change A * G * A = A at h
  constructor
  · change A * (G * A * G) * A = A
    calc
      A * (G * A * G) * A = (A * G * A) * G * A := by simp [Matrix.mul_assoc]
      _ = A := by rw [h, h]
  · change (G * A * G) * A * (G * A * G) = G * A * G
    calc
      (G * A * G) * A * (G * A * G) = G * (A * G * A) * G * A * G := by
        simp [Matrix.mul_assoc]
      _ = G * A * G * A * G := by rw [h]
      _ = G * (A * G * A) * G := by simp [Matrix.mul_assoc]
      _ = G * A * G := by rw [h]

omit [StarRing 𝕜] in
/-- Every linear map over a field admits an inner inverse, by splitting its range and
extending that section to the whole codomain. No finite-dimensional assumption is needed. -/
lemma exists_linear_innerInverse {𝕍 𝕎 : Type*} [AddCommGroup 𝕍] [Module 𝕜 𝕍]
    [AddCommGroup 𝕎] [Module 𝕜 𝕎] (f : 𝕍 →ₗ[𝕜] 𝕎) :
    ∃ g : 𝕎 →ₗ[𝕜] 𝕍, (f.comp g).comp f = f := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, ?_⟩
  ext v
  have hgv := LinearMap.congr_fun hg (f.rangeRestrict v)
  have hsv := LinearMap.congr_fun hs (f.rangeRestrict v)
  exact (congrArg f hgv).trans (congrArg Subtype.val hsv)

omit [StarRing 𝕜] in
/-- Every finite rectangular matrix over a field has an inner inverse (Chapter 1, Theorem 1). -/
theorem exists_innerInverse (A : Matrix m n 𝕜) : ∃ G, IsInnerInverse A G := by
  classical
  obtain ⟨g, hg⟩ := exists_linear_innerInverse (Matrix.toLin' A)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  simpa [IsInnerInverse, Matrix.toLin'_mul] using hg

/-- Choose one inner inverse; the family is generally not a singleton. -/
noncomputable def innerInverse (A : Matrix m n 𝕜) : Matrix n m 𝕜 :=
  (exists_innerInverse A).choose

omit [StarRing 𝕜] in
/-- The chosen inner inverse satisfies the defining equation, including at singular matrices. -/
theorem innerInverse_spec (A : Matrix m n 𝕜) : IsInnerInverse A (innerInverse A) :=
  (exists_innerInverse A).choose_spec


omit [StarRing 𝕜] in
/-- The affine formula from Chapter 2, Corollary 1 always gives another inner inverse. -/
lemma IsInnerInverse.parameterize {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsInnerInverse A G) (Z : Matrix n m 𝕜) :
    IsInnerInverse A (G + Z - G * A * Z * A * G) := by
  change A * G * A = A at h
  change A * (G + Z - G * A * Z * A * G) * A = A
  calc
    A * (G + Z - G * A * Z * A * G) * A =
        A * G * A + A * Z * A - (A * G * A) * Z * (A * G * A) := by
          simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = A := by rw [h]; abel

omit [StarRing 𝕜] in
/-- The affine formula describes all inner inverses, not only a subclass
(Ben-Israel and Greville, Chapter 2, Corollary 1). -/
theorem isInnerInverse_iff_parameterize {A : Matrix m n 𝕜} {G H : Matrix n m 𝕜}
    (hG : IsInnerInverse A G) :
    IsInnerInverse A H ↔ ∃ Z, H = G + Z - G * A * Z * A * G := by
  constructor
  · intro hH
    refine ⟨H - G, ?_⟩
    have hz : G * A * (H - G) * A * G = 0 := by
      calc
        G * A * (H - G) * A * G =
            G * (A * H * A) * G - G * (A * G * A) * G := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hH, hG]; simp
    rw [hz]
    abel
  · rintro ⟨Z, rfl⟩
    exact hG.parameterize Z

/-- All four Penrose equations characterize at most one matrix
(Chapter 1, Exercise 1). Existence is a separate assertion. -/
theorem IsMoorePenroseInverse.unique {A : Matrix m n 𝕜} {G H : Matrix n m 𝕜}
    (hG : IsMoorePenroseInverse A G) (hH : IsMoorePenroseInverse A H) : G = H := by
  have g3 : (A * G)ᴴ = A * G := hG.left_hermitian
  have h3 : (A * H)ᴴ = A * H := hH.left_hermitian
  have g4 : (G * A)ᴴ = G * A := hG.right_hermitian
  have h4 : (H * A)ᴴ = H * A := hH.right_hermitian
  have hl1 : (A * G) * (A * H) = A * H := by
    rw [← Matrix.mul_assoc, hG.inner]
  have hl2 : (A * H) * (A * G) = A * G := by
    rw [← Matrix.mul_assoc, hH.inner]
  have hl3 : (A * H) * (A * G) = A * H := by
    simpa only [Matrix.conjTranspose_mul, g3, h3] using congrArg Matrix.conjTranspose hl1
  have hl : A * G = A * H := hl2.symm.trans hl3
  have hr1 : (G * A) * (H * A) = G * A := by
    simpa only [Matrix.mul_assoc] using congrArg (G * ·) hH.inner
  have hr2 : (H * A) * (G * A) = H * A := by
    simpa only [Matrix.mul_assoc] using congrArg (H * ·) hG.inner
  have hr3 : (H * A) * (G * A) = G * A := by
    simpa only [Matrix.conjTranspose_mul, g4, h4] using congrArg Matrix.conjTranspose hr1
  have hr : G * A = H * A := hr3.symm.trans hr2
  calc
    G = G * A * G := hG.outer.symm
    _ = H * A * G := by rw [hr]
    _ = H * A * H := by rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc]
    _ = H := hH.outer

end GeneralizedInverses
