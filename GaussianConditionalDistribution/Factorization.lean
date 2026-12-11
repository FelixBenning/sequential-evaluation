module

public import GaussianConditionalDistribution.RegressionTower

/-! Pointwise factorization of canonical Gaussian conditional kernels. -/

@[expose] public section

namespace ProbabilityTheory.GaussianConditionalDistribution

open MeasureTheory
open scoped ENNReal ProbabilityTheory

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] [Fintype ζ]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype κ] [Fintype ζ] [IsProbabilityMeasure P] in
/-- Canonical regression commutes with joining two vectors of outputs. -/
lemma regressionMap_sum_output (X : Ω → (ι → ℝ)) (Y : Ω → (κ → ℝ))
    (Z : Ω → (ζ → ℝ)) (x : ι → ℝ) :
    regressionMap P X (fun ω ↦ Sum.elim (Y ω) (Z ω)) x =
      Sum.elim (regressionMap P X Y x) (regressionMap P X Z x) := by
  ext q
  cases q <;> rfl

/-- The conditional law of two output vectors, with the output split into a product. -/
noncomputable def canonicalPairKernel (P : Measure Ω) (X : Ω → (ι → ℝ))
    (Y : Ω → (κ → ℝ)) (Z : Ω → (ζ → ℝ)) :
    Kernel (ι → ℝ) ((κ → ℝ) × (ζ → ℝ)) :=
  (canonicalKernel P X (fun ω ↦ Sum.elim (Y ω) (Z ω))).map splitVector

/-- The second conditional kernel takes both observation blocks as its input. -/
noncomputable def canonicalJoinedKernel (P : Measure Ω) (X : Ω → (ι → ℝ))
    (Y : Ω → (κ → ℝ)) (Z : Ω → (ζ → ℝ)) :
    Kernel ((ι → ℝ) × (κ → ℝ)) (ζ → ℝ) :=
  (canonicalKernel P (fun ω ↦ Sum.elim (X ω) (Y ω)) Z).comap
    splitVector.symm (by fun_prop)

/-- Canonical conditioning on two successive finite blocks factors the joint
conditional law at every first-block value. Singular and inconsistent conditioning
values are included; no full-support assumption is imposed. -/
theorem canonicalKernel_factorization
    {X : Ω → (ι → ℝ)} {Y : Ω → (κ → ℝ)} {Z : Ω → (ζ → ℝ)}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hg : HasGaussianLaw (fun ω ↦ (Sum.elim (X ω) (Y ω), Z ω)) P)
    (x : ι → ℝ) :
    canonicalPairKernel P X Y Z x =
      canonicalKernel P X Y x ⊗ₘ
        (canonicalJoinedKernel P X Y Z).comap (fun y ↦ (x,y))
          (measurable_const.prodMk measurable_id) := by
  let U : Ω → (ι ⊕ κ → ℝ) := fun ω ↦ Sum.elim (X ω) (Y ω)
  have hU : Measurable U := by
    apply Measurable.of_eval
    intro q
    cases q with
    | inl i => exact (measurable_pi_apply i).comp hX
    | inr j => exact (measurable_pi_apply j).comp hY
  let L := regressionMap P X Y
  let M := regressionMap P X Z
  let B := regressionMap P U Z
  let S : Ω → (ζ → ℝ) := fun ω ↦ Z ω - B (U ω)
  let Y' : Ω → (κ → ℝ) := fun ω ↦ L x + (Y ω - L (X ω))
  let Z' : Ω → (ζ → ℝ) := fun ω ↦ M x + (Z ω - M (X ω))
  have hs : Measurable S := hZ.sub (B.measurable.comp hU)
  have hy : Measurable Y' := measurable_const.add (hY.sub (L.measurable.comp hX))
  have hUR : HasGaussianLaw (fun ω ↦ (U ω, S ω)) P :=
    hg.map_fun ((ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - B.comp (ContinuousLinearMap.fst ℝ _ _)))
  have hind : IndepFun U S P :=
    hUR.indepFun_of_covariance_eval (canonical_residual_covariance_zero hg)
  have hind' : IndepFun Y' S P := by
    let g : (ι ⊕ κ → ℝ) → (κ → ℝ) := fun u ↦
      L x + ((splitVector u).2 - L (splitVector u).1)
    exact hind.comp (φ := g) (ψ := id) (by fun_prop) measurable_id
  have hb : HasCondDistrib S Y' (Kernel.const (κ → ℝ) (P.map S)) P := by
    refine ⟨hy.aemeasurable.prodMk hs.aemeasurable, ?_⟩
    rw [Measure.compProd_const]
    exact hind'.map_prod_eq_prod_map_map hy.aemeasurable hs.aemeasurable
  let η := (canonicalJoinedKernel P X Y Z).comap (fun y ↦ (x,y))
    (measurable_const.prodMk measurable_id)
  have hf : Measurable (fun p : (κ → ℝ) × (ζ → ℝ) ↦ B (Sum.elim x p.1) + p.2) :=
    (B.measurable.comp (splitVector.symm.continuous.measurable.comp
      (measurable_const.prodMk measurable_fst))).add measurable_snd
  have hη :
      ((Kernel.id ×ₖ Kernel.const (κ → ℝ) (P.map S)).map
        (fun p : (κ → ℝ) × (ζ → ℝ) ↦ B (Sum.elim x p.1) + p.2)) = η := by
    ext y s hs'
    rw [Kernel.map_apply' _ hf _ hs', Kernel.id_prod_apply' _ _ (hf hs')]
    change (P.map S) ((fun r ↦ B (Sum.elim x y) + r) ⁻¹' s) =
      canonicalKernel P U Z (Sum.elim x y) s
    rw [canonicalKernel, affineKernel_apply, Measure.map_apply (by fun_prop) hs']
  have hp := hasCondDistrib_mapWithInput hb
    (f := fun p : (κ → ℝ) × (ζ → ℝ) ↦ B (Sum.elim x p.1) + p.2) hf
  rw [hη] at hp
  have hxlp : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (hg.fst.eval (Sum.inl i)).memLp_two
  have hylp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P := fun j ↦
    (hg.fst.eval (Sum.inr j)).memLp_two
  have hzlp : ∀ k, MemLp (fun ω ↦ Z ω k) 2 P := fun k ↦ (hg.snd.eval k).memLp_two
  have ht : ∀ v, B (Sum.elim v (L v)) = M v :=
    regressionMap_tower hxlp hylp hzlp
  have he : (fun ω ↦ B (Sum.elim x (Y' ω)) + S ω) = Z' := by
    funext ω
    have hinput : Sum.elim x (Y' ω) =
        Sum.elim x (L x) + U ω - Sum.elim (X ω) (L (X ω)) := by
      ext q
      cases q <;> simp only [Y', U, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply]
      · abel
      · abel
    rw [hinput, map_sub, map_add, ht, ht]
    change M x + B (U ω) - M (X ω) + (Z ω - B (U ω)) =
      M x + (Z ω - M (X ω))
    abel
  rw [he] at hp
  have hj : canonicalPairKernel P X Y Z x = P.map (fun ω ↦ (Y' ω, Z' ω)) := by
    have hyz : Measurable (fun ω ↦ Sum.elim (Y ω) (Z ω)) := by
      apply Measurable.of_eval
      intro q
      cases q with
      | inl j => exact (measurable_pi_apply j).comp hY
      | inr k => exact (measurable_pi_apply k).comp hZ
    rw [canonicalPairKernel, Kernel.map_apply _ (by fun_prop), canonicalKernel_apply hX hyz x,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  have hmap := hp.map_eq
  have hyLaw : P.map Y' = canonicalKernel P X Y x := (canonicalKernel_apply hX hY x).symm
  rw [hyLaw] at hmap
  exact hj.trans hmap

end ProbabilityTheory.GaussianConditionalDistribution
