module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def tangentAt (S : Set V) (p : V) : Set V :=
  {v | p ∈ S ∧ ∃ t : ℝ, 0 < t ∧ p+t • v ∈ S}

def atMost (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) : Set V :=
  {p ∈ S | L p ≤ c}

def atLeast (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) : Set V :=
  {p ∈ S | c ≤ L p}

def onCut (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) : Set V :=
  {p ∈ S | L p = c}

theorem tangent_atMost_boundary (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) {p : V}
    (hp : L p = c) (v : V) :
    v ∈ tangentAt (atMost L c S) p ↔ v ∈ tangentAt S p ∧ L v ≤ 0 := by
  constructor
  · rintro ⟨⟨hpS,_⟩,t,ht,htS,htE⟩
    refine ⟨⟨hpS,t,ht,htS⟩,?_⟩
    change L (p+t • v) ≤ c at htE
    rw [map_add,map_smul,smul_eq_mul,hp] at htE
    nlinarith
  · rintro ⟨⟨hpS,t,ht,htS⟩,hv⟩
    refine ⟨⟨hpS,hp.le⟩,t,ht,htS,?_⟩
    rw [map_add,map_smul,smul_eq_mul,hp]
    nlinarith

theorem tangent_atMost_strict (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) (hS : Convex ℝ S)
    {p : V} (hp : L p < c) (v : V) :
    v ∈ tangentAt (atMost L c S) p ↔ v ∈ tangentAt S p := by
  constructor
  · rintro ⟨⟨hpS,_⟩,t,ht,htS,_⟩
    exact ⟨hpS,t,ht,htS⟩
  · rintro ⟨hpS,t,ht,hvS⟩
    let r : ℝ := min t ((c-L p)/(1+|L v|))
    have hd : 0 < 1+|L v| := by positivity
    have hr : 0 < r := lt_min ht (div_pos (sub_pos.mpr hp) hd)
    have hrt : r ≤ t := min_le_left _ _
    have hrc : r*(1+|L v|) ≤ c-L p :=
      (le_div_iff₀ hd).mp (min_le_right _ _)
    have hrv : r*L v ≤ c-L p := by
      exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (L v)]) hr.le).trans hrc
    have h := hS.add_smul_sub_mem hpS hvS (t:=r/t) ⟨div_nonneg hr.le ht.le,
      (div_le_iff₀ ht).mpr (by simpa using hrt)⟩
    have h' : p+r • v ∈ S := by
      have hh : p+t • v-p = t • v := by abel
      rwa [hh,smul_smul,div_mul_cancel₀ _ ht.ne'] at h
    refine ⟨⟨hpS,hp.le⟩,r,hr,h',?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    linarith

theorem tangent_atLeast_boundary (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) {p : V}
    (hp : L p = c) (v : V) :
    v ∈ tangentAt (atLeast L c S) p ↔ v ∈ tangentAt S p ∧ 0 ≤ L v := by
  have H : atLeast L c S = atMost (-L) (-c) S := by ext x; simp [atLeast,atMost]
  rw [H,tangent_atMost_boundary _ _ _ (by simp [hp]),LinearMap.neg_apply,neg_nonpos]

theorem tangent_atLeast_strict (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) (hS : Convex ℝ S)
    {p : V} (hp : c < L p) (v : V) :
    v ∈ tangentAt (atLeast L c S) p ↔ v ∈ tangentAt S p := by
  have H : atLeast L c S = atMost (-L) (-c) S := by ext x; simp [atLeast,atMost]
  rw [H,tangent_atMost_strict _ _ _ hS (by simpa only [LinearMap.neg_apply,neg_lt_neg_iff] using hp)]

theorem tangent_onCut (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) (p v : V) :
    v ∈ tangentAt (onCut L c S) p ↔ L p = c ∧ v ∈ tangentAt S p ∧ L v = 0 := by
  constructor
  · rintro ⟨⟨hp,hpc⟩,t,ht,htS,htE⟩
    refine ⟨hpc,⟨hp,t,ht,htS⟩,?_⟩
    change L (p+t • v) = c at htE
    rw [map_add,map_smul,smul_eq_mul,hpc,add_eq_left,mul_eq_zero] at htE
    exact htE.resolve_left ht.ne'
  · rintro ⟨hpc,⟨hp,t,ht,htS⟩,hL⟩
    refine ⟨⟨hp,hpc⟩,t,ht,htS,?_⟩
    simp [hpc,hL]

noncomputable def indicator (S : Set V) (v : V) : ℚ := @ite ℚ (v ∈ S) (Classical.propDecidable _) 1 0

theorem tangent_cut_indicator (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) (hS : Convex ℝ S)
    (p v : V) :
    indicator (tangentAt S p) v =
      indicator (tangentAt (atMost L c S) p) v +
      indicator (tangentAt (atLeast L c S) p) v -
      indicator (tangentAt (onCut L c S) p) v := by
  have eqInd {A B : Set V} (h : v ∈ A ↔ v ∈ B) : indicator A v = indicator B v := by
    by_cases H : v ∈ A
    · simp [indicator,H,h.mp H]
    · have hB : v ∉ B := fun hb => H (h.mpr hb)
      simp [indicator,H,hB]
  rcases lt_trichotomy (L p) c with h | h | h
  · have no : v ∉ tangentAt (atLeast L c S) p := fun H => h.not_ge H.1.2
    have nf : v ∉ tangentAt (onCut L c S) p := fun H => h.ne H.1.2
    rw [eqInd (tangent_atMost_strict L c S hS h v)]
    simp [indicator,no,nf]
  · have hL := tangent_atMost_boundary L c S h v
    have hR := tangent_atLeast_boundary L c S h v
    have hF := tangent_onCut L c S p v
    by_cases H : v ∈ tangentAt S p
    · rcases lt_trichotomy (L v) 0 with hh | hh | hh
      · have ha := hL.mpr ⟨H,hh.le⟩
        have hb : v ∉ tangentAt (atLeast L c S) p := fun h => hh.not_ge (hR.mp h).2
        have hf : v ∉ tangentAt (onCut L c S) p := fun h => hh.ne (hF.mp h).2.2
        simp [indicator,H,ha,hb,hf]
      · have ha := hL.mpr ⟨H,hh.le⟩
        have hb := hR.mpr ⟨H,hh.ge⟩
        have hf := hF.mpr ⟨h,H,hh⟩
        norm_num [indicator,H,ha,hb,hf]
      · have ha : v ∉ tangentAt (atMost L c S) p := fun h => hh.not_ge (hL.mp h).2
        have hb := hR.mpr ⟨H,hh.le⟩
        have hf : v ∉ tangentAt (onCut L c S) p := fun h => hh.ne' (hF.mp h).2.2
        simp [indicator,H,ha,hb,hf]
    · have ha : v ∉ tangentAt (atMost L c S) p := fun h => H (hL.mp h).1
      have hb : v ∉ tangentAt (atLeast L c S) p := fun h => H (hR.mp h).1
      have hf : v ∉ tangentAt (onCut L c S) p := fun h => H (hF.mp h).2.1
      simp [indicator,H,ha,hb,hf]
  · have no : v ∉ tangentAt (atMost L c S) p := fun H => h.not_ge H.1.2
    have nf : v ∉ tangentAt (onCut L c S) p := fun H => h.ne' H.1.2
    rw [eqInd (tangent_atLeast_strict L c S hS h v)]
    simp [indicator,no,nf]

#print axioms tangent_cut_indicator
end KiwiLean.Speyer.Structure
