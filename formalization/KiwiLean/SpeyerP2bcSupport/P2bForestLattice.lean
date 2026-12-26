module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {I V : Type*} [DecidableEq I]

/-- Every nonempty edge set has a vertex coordinate supported by just one
edge, whose incidence coefficient is one or minus one. -/
def LeafPivot (a : I → V → ℤ) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∃ e ∈ S, ∃ v,
    (a e v = 1 ∨ a e v = -1) ∧ ∀ j ∈ S.erase e, a j v = 0

theorem leaf_pivot_integrality (a : I → V → ℤ) (ha : LeafPivot a)
    (S : Finset I) (c : I → ℝ) (q : V → ℤ)
    (hs : ∀ v, (∑ e ∈ S, c e * (a e v : ℝ)) = q v) :
    ∀ e ∈ S, ∃ z : ℤ, c e = z := by
  induction S using Finset.strongInduction generalizing q with
  | H S ih =>
    intro i hi
    obtain ⟨e,he,v,hev,hoff⟩ := ha S ⟨i,hi⟩
    have Hsum := hs v
    rw [← Finset.sum_erase_add _ _ he] at Hsum
    have hz : (∑ j ∈ S.erase e, c j * (a j v : ℝ)) = 0 := by
      exact Finset.sum_eq_zero (fun j hj => by simp [hoff j hj])
    rw [hz,zero_add] at Hsum
    have hex : ∃ z : ℤ, c e = z := by
      rcases hev with h|h
      · exact ⟨q v,by simpa [h] using Hsum⟩
      · refine ⟨-q v,?_⟩
        simp only [h,Int.cast_neg,Int.cast_one,mul_neg,mul_one] at Hsum
        simp only [Int.cast_neg]
        linarith
    by_cases h : i = e
    · simpa only [h] using hex
    · obtain ⟨z,hz⟩ := hex
      apply ih (S.erase e) (Finset.erase_ssubset he) (fun u => q u-z*a e u) ?_ i
        (Finset.mem_erase.mpr ⟨h,hi⟩)
      intro u
      have W := hs u
      rw [← Finset.sum_erase_add _ _ he,hz] at W
      push_cast
      linarith

theorem leaf_pivot_trivial_kernel (a : I → V → ℤ) (ha : LeafPivot a)
    (S : Finset I) (c : I → ℝ)
    (hs : ∀ v, (∑ e ∈ S, c e * (a e v : ℝ)) = 0) :
    ∀ e ∈ S, c e = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro i hi
    obtain ⟨e,he,v,hev,hoff⟩ := ha S ⟨i,hi⟩
    have Hsum := hs v
    rw [← Finset.sum_erase_add _ _ he] at Hsum
    have hz : (∑ j ∈ S.erase e, c j * (a j v : ℝ)) = 0 := by
      exact Finset.sum_eq_zero (fun j hj => by simp [hoff j hj])
    rw [hz,zero_add] at Hsum
    have he0 : c e = 0 := by rcases hev with h|h <;> simpa [h] using Hsum
    by_cases h : i = e
    · simpa only [h] using he0
    · apply ih (S.erase e) (Finset.erase_ssubset he) ?_ i (Finset.mem_erase.mpr ⟨h,hi⟩)
      intro u
      have W := hs u
      simpa only [← Finset.sum_erase_add _ _ he,he0,zero_mul,add_zero] using W

noncomputable def normalCoordinates [Fintype I] (a : I → V → ℤ) : (I → ℤ) →+ (V → ℤ) where
  toFun z v := ∑ e, z e * a e v
  map_zero' := by funext v; simp
  map_add' x y := by funext v; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem normalCoordinates_injective [Fintype I] (a : I → V → ℤ) (ha : LeafPivot a) :
    Function.Injective (normalCoordinates a) := by
  intro x y he
  funext i
  have K : ∀ v, (∑ e : I, ((x e : ℝ)-(y e : ℝ)) * (a e v : ℝ)) = 0 := by
    intro v
    simp only [sub_mul,Finset.sum_sub_distrib]
    have eq : (∑ e : I, x e*a e v) = ∑ e : I,y e*a e v := congrFun he v
    exact sub_eq_zero.mpr (by exact_mod_cast eq)
  have H := leaf_pivot_trivial_kernel a ha Finset.univ
    (fun e => (x e : ℝ)-(y e : ℝ)) K i (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp H

theorem real_normal_cone_iff_integer [Fintype I] (a : I → V → ℤ) (ha : LeafPivot a)
    (q : V → ℤ) :
    (∃ c : I → ℝ, (∀ e, 0 ≤ c e) ∧ (∀ v, (∑ e, c e * (a e v : ℝ)) = q v)) ↔
    (∃ z : I → ℤ, (∀ e, 0 ≤ z e) ∧ normalCoordinates a z = q) := by
  constructor
  · rintro ⟨c,hc,he⟩
    have K e := leaf_pivot_integrality a ha Finset.univ c q he e (Finset.mem_univ e)
    choose z hz using K
    refine ⟨z,fun e=>by exact_mod_cast (hz e ▸ hc e),?_⟩
    funext v
    have H := he v
    simp only [hz] at H
    exact_mod_cast H
  · rintro ⟨z,hz,hq⟩
    exact ⟨fun e => z e,fun e => by change 0 ≤ (z e : ℝ); exact_mod_cast hz e,fun v => by
      have H : (∑ e, z e*a e v) = q v := congrFun hq v
      change (∑ e, (z e : ℝ)*(a e v : ℝ)) = (q v : ℝ)
      exact_mod_cast H⟩

theorem leaf_pivot_surjective_eval [Fintype V] (a : I → V → ℤ) (ha : LeafPivot a)
    (S : Finset I) (y : I → ℝ) :
    ∃ p : V → ℝ, ∀ e ∈ S, (∑ v, (a e v : ℝ)*p v) = y e := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,v,hv,hoff⟩ := ha S hn
      obtain ⟨p,hp⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
      let s := (a i v : ℝ)
      have sn : s ≠ 0 := by rcases hv with h|h <;> norm_num [s,h]
      let t := (y i - ∑ u, (a i u : ℝ)*p u)/s
      refine ⟨p+t • (Pi.single v (1 : ℝ) : V → ℝ),?_⟩
      intro j hj
      have W : ∑ u : V, (a j u : ℝ)*(p+t • (Pi.single v (1 : ℝ) : V → ℝ)) u =
          (∑ u, (a j u : ℝ)*p u) + t * (a j v : ℝ) := by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single v]
        · simp; ring
        · intro u _ h; simp [Pi.single_eq_of_ne h]
        · simp
      rw [W]
      by_cases hj' : j=i
      · subst j
        change (∑ u, (a i u : ℝ)*p u) + t * s = _
        rw [show t*s = y i-∑ u, (a i u : ℝ)*p u from div_mul_cancel₀ _ sn]
        ring
      · have ho := hoff j (Finset.mem_erase.mpr ⟨hj',hj⟩)
        rw [ho,Int.cast_zero,mul_zero,add_zero]
        exact hp j (Finset.mem_erase.mpr ⟨hj',hj⟩)
    · exact ⟨0,fun j hj => (hn ⟨j,hj⟩).elim⟩

#print axioms normalCoordinates_injective
#print axioms real_normal_cone_iff_integer
#print axioms leaf_pivot_surjective_eval
end KiwiLean.Speyer.Structure.Cells
