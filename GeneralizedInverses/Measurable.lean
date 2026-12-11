module

public import GeneralizedInverses.MoorePenrose
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurability of the Moore-Penrose inverse, including across rank changes.
The graph is given by the four polynomial Penrose equations. Its projection
onto the first coordinate is a measurable bijection of standard Borel spaces. -/

@[expose] public section

namespace GeneralizedInverses

open Matrix MeasureTheory

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Finite real matrices inherit second countability from their entries. -/
instance matrixSecondCountableReal : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

/-- Finite real matrices, with the entrywise Borel sigma-algebra, are standard Borel. -/
instance matrixStandardBorelReal : StandardBorelSpace (Matrix m n ℝ) :=
  inferInstanceAs (StandardBorelSpace (m → n → ℝ))

/-- Expand the four-equation characterization into an intersection of equality sets. -/
lemma isMoorePenroseInverse_iff {A : Matrix m n ℝ} {G : Matrix n m ℝ} :
    IsMoorePenroseInverse A G ↔
      A * G * A = A ∧ G * A * G = G ∧ (A * G)ᴴ = A * G ∧ (G * A)ᴴ = G * A := by
  constructor
  · intro h
    exact ⟨h.inner, h.outer, h.left_hermitian, h.right_hermitian⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The Moore-Penrose inverse is Borel measurable on all real matrices.
No fixed-rank or nonsingularity restriction is imposed. -/
theorem measurable_moorePenrose :
    Measurable (moorePenrose : Matrix m n ℝ → Matrix n m ℝ) := by
  let S : Set (Matrix m n ℝ × Matrix n m ℝ) :=
    {p | IsMoorePenroseInverse p.1 p.2}
  have hs : MeasurableSet S := by
    simp only [S, isMoorePenroseInverse_iff]
    have hAG : Continuous (fun p : Matrix m n ℝ × Matrix n m ℝ ↦ p.1 * p.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hGA : Continuous (fun p : Matrix m n ℝ × Matrix n m ℝ ↦ p.2 * p.1) :=
      continuous_snd.matrix_mul continuous_fst
    exact (measurableSet_eq_fun (hAG.matrix_mul continuous_fst).measurable
      continuous_fst.measurable).inter
      ((measurableSet_eq_fun (hGA.matrix_mul continuous_snd).measurable
        continuous_snd.measurable).inter
        ((measurableSet_eq_fun hAG.matrix_conjTranspose.measurable hAG.measurable).inter
          (measurableSet_eq_fun hGA.matrix_conjTranspose.measurable hGA.measurable)))
  let : StandardBorelSpace S := hs.standardBorel
  let f : S → Matrix m n ℝ := fun p ↦ p.1.1
  have hf : Measurable f := measurable_fst.comp measurable_subtype_coe
  have hsurj : Function.Surjective f := by
    intro A
    exact ⟨⟨(A, A†), moorePenrose_spec A⟩, rfl⟩
  apply (Measurable.measurable_comp_iff_of_surjective hf hsurj).1
  have heq : moorePenrose ∘ f = fun p : S ↦ p.1.2 := by
    funext p
    exact (moorePenrose_spec p.1.1).unique p.2
  rw [heq]
  exact measurable_snd.comp measurable_subtype_coe

end GeneralizedInverses
