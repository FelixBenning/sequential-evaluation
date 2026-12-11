module

public import GeneralizedInverses.MoorePenrose

/-! Projection and null-space identities for the Moore–Penrose inverse. -/

@[expose] public section

namespace GeneralizedInverses

open Matrix

variable {𝕜 m n : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype n]

omit [PartialOrder 𝕜] [StarOrderedRing 𝕜] in
/-- Conjugate transposition preserves all four Penrose equations. -/
lemma IsMoorePenroseInverse.conjTranspose {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    (h : IsMoorePenroseInverse A G) : IsMoorePenroseInverse Aᴴ Gᴴ := by
  refine ⟨⟨h.inner.conjTranspose, ?_⟩, ?_, ?_⟩
  · have hh := congrArg Matrix.conjTranspose h.outer
    simpa [IsOuterInverse, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hh
  · change (Aᴴ * Gᴴ)ᴴ = Aᴴ * Gᴴ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      h.right_hermitian.symm
  · change (Gᴴ * Aᴴ)ᴴ = Gᴴ * Aᴴ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      h.left_hermitian.symm

/-- The Moore–Penrose inverse commutes with conjugate transposition. -/
lemma moorePenrose_conjTranspose (A : Matrix m n 𝕜) : (Aᴴ)† = (A†)ᴴ :=
  (moorePenrose_spec Aᴴ).unique (moorePenrose_spec A).conjTranspose

/-- The Moore–Penrose inverse of a Hermitian matrix is Hermitian. -/
lemma moorePenrose_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A†).IsHermitian := by
  change (A†)ᴴ = A†
  rw [← moorePenrose_conjTranspose, hA.eq]

/-- A Hermitian matrix commutes with its Moore–Penrose inverse. -/
lemma mul_moorePenrose_comm {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * A† = A† * A := by
  have h := (moorePenrose_spec A).left_hermitian
  change (A * A†)ᴴ = A * A† at h
  rw [Matrix.conjTranspose_mul, (moorePenrose_isHermitian hA).eq, hA.eq] at h
  exact h.symm

/-- The inverse of a Hermitian matrix annihilates its null space, including in singular cases. -/
lemma moorePenrose_mulVec_eq_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v : n → 𝕜} (hv : A *ᵥ v = 0) : A† *ᵥ v = 0 := by
  have h : A† * A† * A = A† := by
    calc
      A† * A† * A = A† * (A * A†) := by rw [Matrix.mul_assoc, mul_moorePenrose_comm hA]
      _ = A† := by
        simpa only [IsOuterInverse, ← Matrix.mul_assoc] using (moorePenrose_spec A).outer
  calc
    A† *ᵥ v = (A† * A† * A) *ᵥ v := by rw [h]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end GeneralizedInverses
