import Mathlib

/-! A one-coordinate clipping and repair coupling. If a fraction c
of the source on the good set is dominated by the target, retain a
good input with probability c and otherwise use an independent draw
from the normalized residual law. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section

variable {E : Type} [MeasurableSpace E] {ν μ : Measure E} {G : Set E} {c : ℝ≥0}

def repair (G : Set E) (x : E × (Bool × E)) :=
  if x.1 ∈ G ∧ x.2.1 = true then x.1 else x.2.2

theorem repair_measurable (hg : MeasurableSet G) : Measurable (repair G) :=
  Measurable.ite ((hg.preimage measurable_fst).inter
    ((measurableSet_singleton true).preimage measurable_snd.fst))
    measurable_fst measurable_snd.snd

omit [MeasurableSpace E] in
theorem repair_keep {x : E} (hx : x ∈ G) (z : Bool × E) (hz : z.1 = true) :
    repair G (x,z) = x := by simp [repair,hx,hz]

private theorem coin_exists (hc : c < 1) :
    ∃ β : ProbabilityMeasure Bool, (β : Measure Bool).real {true} = c := by
  let β := c • Measure.dirac true + (1-c) • Measure.dirac false
  have hp : IsProbabilityMeasure β := by
    constructor
    simp [β]
    exact add_tsub_cancel_of_le (show (c:ℝ≥0∞) ≤ 1 by exact_mod_cast hc.le)
  exact ⟨⟨β,hp⟩,show β.real {true} = c by simp [β,measureReal_def]⟩

private theorem residual_exists [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hc : c < 1) (h : c • ν.restrict G ≤ μ) :
    ∃ κ : ProbabilityMeasure E, ∀ A : Set E, MeasurableSet A →
      μ.real A = (c:ℝ)*ν.real (A ∩ G) + (1-(c:ℝ)*ν.real G)*(κ : Measure E).real A := by
  let ρ := μ - c • ν.restrict G
  have he (A : Set E) (hA : MeasurableSet A) :
      ρ.real A + (c:ℝ)*ν.real (A ∩ G) = μ.real A := by
    rw [← measureReal_restrict_apply hA,← measureReal_nnreal_smul_apply,
      ← measureReal_add_apply]
    exact congrArg (fun η' : Measure E ↦ η'.real A) (Measure.sub_add_cancel_of_le h)
  have ht : ρ.real Set.univ = 1-(c:ℝ)*ν.real G := by
    have hh := he Set.univ MeasurableSet.univ
    rw [Set.univ_inter,(show μ.real Set.univ = 1 from probReal_univ)] at hh
    linarith only [hh]
  have hp : 0 < ρ.real Set.univ := by
    rw [ht]
    exact sub_pos.mpr ((mul_le_of_le_one_right c.coe_nonneg measureReal_le_one).trans_lt
      (show (c:ℝ) < 1 from hc))
  have hz : ρ Set.univ ≠ 0 := by
    intro hz
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hp
    exact (lt_irrefl _ hp)
  let κ := (ρ Set.univ)⁻¹ • ρ
  have hk : IsProbabilityMeasure κ := ⟨by
    rw [show κ Set.univ = (ρ Set.univ)⁻¹ * ρ Set.univ from rfl,
      ENNReal.inv_mul_cancel hz (measure_ne_top ρ _)]⟩
  refine ⟨⟨κ,hk⟩,fun A hA ↦ ?_⟩
  have hm : ρ.real Set.univ * κ.real A = ρ.real A := by
    unfold κ
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv]
    exact mul_inv_cancel_left₀ hp.ne' _
  change μ.real A = _ + _ * κ.real A
  rw [← ht,hm,add_comm]
  exact (he A hA).symm

theorem repair_law [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hg : MeasurableSet G) (hc : c < 1) (h : c • ν.restrict G ≤ μ) :
    ∃ ξ : ProbabilityMeasure (Bool × E),
      (ξ : Measure (Bool × E)).real {z | z.1 = true} = c ∧
      (ν.prod (ξ : Measure (Bool × E))).map (repair G) = μ := by
  obtain ⟨β,hβ⟩ := coin_exists hc
  obtain ⟨κ,hκ⟩ := residual_exists hc h
  let ξ := (β : Measure Bool).prod (κ : Measure E)
  refine ⟨⟨ξ,inferInstance⟩,?_,?_⟩
  · have he : {z : Bool × E | z.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by ext; simp
    change ξ.real {z | z.1 = true} = c
    rw [he,measureReal_prod_prod,hβ,probReal_univ,mul_one]
  change (ν.prod ξ).map (repair G) = μ
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (repair_measurable hg) hA]
  let S := (A ∩ G) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ : Set E))
  let T := G ×ˢ (({true} : Set Bool)ᶜ ×ˢ A)
  let U := Gᶜ ×ˢ ((Set.univ : Set Bool) ×ˢ A)
  have he : repair G ⁻¹' A = S ∪ T ∪ U := by
    ext ⟨x,b,y⟩
    by_cases hx : x ∈ G <;> cases b <;> simp [S,T,U,repair,hx]
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    exact fun _ hs ht ↦ ht.2.1 hs.2.1
  have hd' : Disjoint (S ∪ T) U := by
    apply Set.disjoint_left.mpr
    exact fun _ hs ht ↦ ht.1 (hs.elim (fun h ↦ h.1.2) (fun h ↦ h.1))
  have hm : MeasurableSet T :=
    hg.prod ((measurableSet_singleton true).compl.prod hA)
  have hm' : MeasurableSet U := hg.compl.prod (MeasurableSet.univ.prod hA)
  rw [he,← ofReal_measureReal (measure_ne_top (ν.prod ξ) (S ∪ T ∪ U)),
    ← ofReal_measureReal (measure_ne_top μ A)]
  apply congrArg ENNReal.ofReal
  rw [measureReal_union hd' hm',measureReal_union hd hm]
  unfold S T U ξ
  rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
    measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
    probReal_univ,probReal_univ,probReal_compl_eq_one_sub (measurableSet_singleton true),
    probReal_compl_eq_one_sub hg,hβ,hκ A hA]
  ring

#print axioms repair_law
end
end KiwiLean.P5d
