module

public import KiwiLean.P1aSupport.P1aMarkers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

noncomputable def colorMass {X C : Type*} [Fintype X] [DecidableEq C]
    (color : X → C) (f : X → ℝ) (i : C) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => color x=i), f x

theorem colored_sum {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (color : X → C) (f : X → ℝ) : ∑ i, colorMass color f i = ∑ x, f x := by
  unfold colorMass
  simpa only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ color f

noncomputable def witnessAt {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (d : ℝ) (color : X → C) (f : X → ℝ) (x : X) : ℝ :=
  (d/cappedMass (colorMass color f)) *
    (min (colorMass color f (color x)) 1 / colorMass color f (color x)) * f x

theorem witnessAt_color {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (d : ℝ) (color : X → C) (f : X → ℝ) (i : C) :
    colorMass color (witnessAt d color f) i =
      (d/cappedMass (colorMass color f))*min (colorMass color f i) 1 := by
  let s := colorMass color f i
  let lam : ℝ := d/cappedMass (colorMass color f)
  have H : colorMass color (witnessAt d color f) i = (lam*(min s 1/s))*s := by
    change (∑ x ∈ Finset.univ.filter (fun x => color x=i), witnessAt d color f x) =
      (lam*(min s 1/s))*(∑ x ∈ Finset.univ.filter (fun x => color x=i), f x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have H := (Finset.mem_filter.mp hx).2
    unfold witnessAt lam s
    rw [H]
  rw [H]
  change (lam*(min s 1/s))*s = lam*min s 1
  by_cases hh : s=0
  · simp [hh]
  · field_simp [hh]

theorem witnessAt_bound {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (d : ℝ) (hd : 0 < d) (color : X → C) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hCap : d ≤ cappedMass (colorMass color f)) (x : X) :
    0 ≤ witnessAt d color f x ∧ witnessAt d color f x ≤ f x := by
  let s := colorMass color f (color x)
  let lam := d/cappedMass (colorMass color f)
  have hs : 0 ≤ s := Finset.sum_nonneg (fun a _ => hf a)
  have hC : 0 < cappedMass (colorMass color f) := hd.trans_le hCap
  have Hlam : 0 ≤ lam := div_nonneg hd.le hC.le
  have Hlam' : lam ≤ 1 := (div_le_iff₀ hC).mpr (by simpa using hCap)
  have Hβ : 0 ≤ min s 1/s := div_nonneg (le_min hs zero_le_one) hs
  have Hβ' : min s 1/s ≤ 1 := by
    by_cases hz : s=0
    · simp [hz]
    · exact (div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm hz))).mpr
        (by simp)
  have HH : lam*(min s 1/s) ≤ 1 := by
    simpa using mul_le_mul Hlam' Hβ' Hβ zero_le_one
  refine ⟨mul_nonneg (mul_nonneg Hlam Hβ) (hf x),?_⟩
  exact (mul_le_mul_of_nonneg_right HH (hf x)).trans_eq (one_mul _)

/-- The actual fractional witness/filler split used before applying
integral network flow. No new positive eligible arc is introduced. -/
theorem fractional_witness_filler {X C P : Type*} [Fintype X] [Fintype C] [Fintype P]
    [DecidableEq C] (color : X → C) (mass : P → X → ℝ) (d k : ℝ) (hd : 0 < d)
    (hm : ∀ l x, 0 ≤ mass l x) (hPoint : ∀ x, ∑ l, mass l x = 1)
    (hCell : ∀ l, ∑ x, mass l x = k) (hCap : ∀ l, d ≤ cappedMass (colorMass color (mass l))) :
    ∃ (w g : P → X → ℝ),
      (∀ l x, 0 ≤ w l x ∧ 0 ≤ g l x ∧ w l x+g l x = mass l x) ∧
      (∀ x, ∑ l, (w l x+g l x) = 1) ∧
      (∀ l i, colorMass color (w l) i ≤ 1) ∧
      (∀ l, (∑ x, w l x)=d ∧ (∑ x, g l x)=k-d) := by
  let w (l : P) := witnessAt d color (mass l)
  let g (l : P) (x : X) := mass l x-w l x
  have hW (l : P) (x : X) : 0 ≤ w l x ∧ w l x ≤ mass l x :=
    witnessAt_bound d hd color (mass l) (hm l) (hCap l) x
  have hWC (l : P) (i : C) := witnessAt_color d color (mass l) i
  refine ⟨w,g,fun l x => ⟨(hW l x).1,sub_nonneg.mpr (hW l x).2,by dsimp [g]; ring⟩,?_ ,?_ ,?_⟩
  · intro x
    simpa [g] using hPoint x
  · intro l i
    change colorMass color (witnessAt d color (mass l)) i ≤ 1
    rw [hWC]
    have hC : 0 < cappedMass (colorMass color (mass l)) := hd.trans_le (hCap l)
    have hlam : d/cappedMass (colorMass color (mass l)) ≤ 1 :=
      (div_le_iff₀ hC).mpr (by simpa using hCap l)
    have hmC : 0 ≤ colorMass color (mass l) i := Finset.sum_nonneg (fun a _ => hm l a)
    exact (mul_le_mul hlam (min_le_right _ _) (le_min hmC zero_le_one) zero_le_one).trans_eq (one_mul _)
  · intro l
    have H : ∑ x, w l x = d := by
      rw [← colored_sum color (w l)]
      simp_rw [w,hWC]
      rw [← Finset.mul_sum]
      change d/cappedMass (colorMass color (mass l))*cappedMass (colorMass color (mass l)) = d
      have hC : 0 < cappedMass (colorMass color (mass l)) := hd.trans_le (hCap l)
      field_simp [hC.ne']
    exact ⟨H,by simp [g,Finset.sum_sub_distrib,hCell,H]⟩

#print axioms fractional_witness_filler
end KiwiLean.P1a
