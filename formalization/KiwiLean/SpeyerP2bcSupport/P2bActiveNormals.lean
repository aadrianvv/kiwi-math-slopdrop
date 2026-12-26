module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

def HalfspaceFeasible (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (p : V) : Prop :=
  ∀ i, a i p ≤ b i

omit [Module ℝ V] [AddCommGroup V] in
theorem finite_uniform_small {β : Type*} (S : Finset β) (g : β → ℝ)
    (hg : ∀ i ∈ S, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ g i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ε,hε,h⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε (g a),lt_min hε (hg a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h _ hs)

theorem feasible_short_step [Fintype I] (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {p : V} (hp : HalfspaceFeasible a b p) (d : V)
    (hd : ∀ i, a i p = b i → a i d ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ HalfspaceFeasible a b (p+ε • d) := by
  let g (i : I) := if a i p = b i then (1:ℝ) else (b i-a i p)/(|a i d|+1)
  have hg (i : I) : 0 < g i := by
    by_cases h : a i p = b i
    · simp [g,h]
    · have hlt : a i p < b i := lt_of_le_of_ne (hp i) h
      have hden : 0 < |a i d|+1 := by positivity
      simp only [g,ite_eq_right h]; exact div_pos (sub_pos.mpr hlt) hden
  obtain ⟨ε,hε,h⟩ := finite_uniform_small Finset.univ g (fun i _ => hg i)
  refine ⟨ε,hε,?_⟩
  intro i
  simp only [map_add,map_smul,smul_eq_mul]
  by_cases eq : a i p = b i
  · rw [eq]
    have hn := mul_nonpos_of_nonneg_of_nonpos hε.le (hd i eq)
    linarith
  · have H := h i (Finset.mem_univ _)
    change ε ≤ if a i p = b i then 1 else (b i-a i p)/(|a i d|+1) at H
    rw [ite_eq_right eq] at H
    have dpos : 0 < |a i d|+1 := by positivity
    have W₁ := (le_div_iff₀ dpos).mp H
    have W₂ := mul_le_mul_of_nonneg_left (le_abs_self (a i d)) hε.le
    linarith [mul_add ε |a i d| 1]

def activeEval (a : I → V →ₗ[ℝ] ℝ) (J : Finset I) : V →ₗ[ℝ] (J → ℝ) where
  toFun z i := a i z
  map_add' x y := by funext i; simp
  map_smul' t x := by funext i; simp

theorem active_normals_characterize_maximum [Fintype I] (a : I → V →ₗ[ℝ] ℝ)
    (b : I → ℝ) (p : V) (hp : HalfspaceFeasible a b p)
    (J : Finset I) (hJ : ∀ i, i ∈ J ↔ a i p = b i)
    (surj : Function.Surjective (activeEval a J)) (q : V →ₗ[ℝ] ℝ) :
    (∀ x, HalfspaceFeasible a b x → q x ≤ q p) ↔
      ∃ c : J → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ d, q d = ∑ i : J, c i * a i d := by
  classical
  constructor
  · intro hm
    have sign (d : V) (hd : ∀ i : J, a i d ≤ 0) : q d ≤ 0 := by
      obtain ⟨ε,he,hf⟩ := feasible_short_step a b hp d
        (fun i heq => hd ⟨i,(hJ i).mpr heq⟩)
      have H := hm _ hf
      rw [map_add,map_smul,smul_eq_mul] at H
      by_contra hn
      have Hpos : 0 < ε * q d := mul_pos he (lt_of_not_ge hn)
      linarith
    have annihilate (d : V) (hd : ∀ i : J, a i d = 0) : q d = 0 := by
      have H₁ := sign d (fun i => (hd i).le)
      have H₂ := sign (-d) (fun i => by simp [hd i])
      rw [map_neg] at H₂
      linarith
    have W (i : J) : ∃ w, activeEval a J w = Pi.single i 1 := surj _
    choose w hw using W
    have e (i j : J) : a j (w i) = if j=i then 1 else 0 := by
      have H := congrFun (hw i) j
      change a j (w i) = (Pi.single i (1 : ℝ) : J → ℝ) j at H
      by_cases h : j=i
      · subst j; simpa using H
      · simpa [h,Pi.single_eq_of_ne h] using H
    refine ⟨fun i=>q (w i),?_ ,?_⟩
    · intro i
      have H := sign (-w i) (fun j => by
        rw [map_neg,e]
        split <;> norm_num)
      rw [map_neg] at H
      linarith
    · intro d
      let S : V := ∑ i : J, (a i d) • w i
      have H (j : J) : a j S = a j d := by
        change a j (∑ i : J, (a i d) • w i) = _
        simp only [map_sum,map_smul,smul_eq_mul,e,mul_ite,mul_one,mul_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ h; simp [Ne.symm h]
        · simp
      have eq := annihilate (d-S) (fun j=>by rw [map_sub,H,sub_self])
      rw [map_sub] at eq
      rw [sub_eq_zero.mp eq]
      simp only [S,map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  · rintro ⟨c,hc,eq⟩ x hx
    rw [eq x,eq p]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      ((hx i).trans_eq ((hJ i).mp i.property).symm) (hc i))

#print axioms active_normals_characterize_maximum
end KiwiLean.Speyer.Structure.Cells
