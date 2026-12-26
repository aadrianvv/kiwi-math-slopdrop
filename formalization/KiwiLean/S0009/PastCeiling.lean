import KiwiLean.S0009.PastHeight
import KiwiLean.S0009.Witness

/-! Endpoint and running ceiling for the glued trajectory. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma pass_piece_bound {h : ℕ} {u t : Word} (e : u++t ∈ pass h) : tip u ≤ h := by
  by_contra! p
  obtain ⟨v,hv,r,rfl⟩ := crosses (w := u) (z := h) (Or.inl ⟨by omega,p.le⟩)
  have D := e.2 v (r++t) (by simp) hv.1
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp D
  simp only [List.append_nil,hv.1] at p
  omega

namespace Tilt
variable (V : Tilt)

lemma glued_ceiling {h : ℕ} {u v : Word} (e : u ∈ pass h) {r : ℕ} {x : ℝ} (p : 0 ≤ x)
    (b : v ∈ V.GoodKilled x r) {path : Path} (m : Matches (u++v) path)
    {i : ℕ} (hi : i ≤ (u++v).length) :
    position path i*V.speed ≤ h*V.speed+4*x := by
  obtain ⟨q,d,t,g⟩ := word_cut hi
  rw [←g]
  rw [←t] at m
  have P : Matches q path := m.left
  rw [P.tip_eq]
  rcases List.append_eq_append_iff.mp t with ⟨a,ha,_⟩|⟨a,ha,hv⟩
  · have H := pass_piece_bound (show q++a ∈ pass h by rwa [←ha])
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast H) V.speed_pos.le).trans
      (le_add_of_nonneg_right (by positivity))
  have D : V.dist (tip a) < 4*x := lt_of_not_ge fun f =>
    b.2.2.1 ⟨a,d,by simpa using hv.symm,f⟩
  unfold dist at D
  rw [ha,tip_append,e.1,Int.cast_add,Int.cast_natCast]
  have C : tip a ≤ ((tip a).natAbs:ℤ) := by omega
  have F : (tip a:ℝ) ≤ (tip a).natAbs := by
    rw [←Int.cast_natCast]
    exact Int.cast_le.mpr C
  linarith [mul_le_mul_of_nonneg_right F V.speed_pos.le]

lemma glued_witness {h n : ℕ} {u v : Word} (e : u ∈ pass h) {r : ℕ} {x y : ℝ}
    (xp : 128 ≤ x) (yp : 0 < y)
    (heat : V.speed*√n = y)
    (lb : y^2+3 ≤ h*V.speed) (ub : h*V.speed ≤ y^2+4)
    (small : 4*x+4 ≤ y^2)
    (a : u ∈ V.GoodPast x h) (b : v ∈ V.GoodKilled x r)
    {path : Path} (m : Matches (u++v) path) (l : (u++v).length = n) :
    path ∈ Witness n y := by
  have S := V.speed_pos
  have G : √n/y*V.speed = 1 := by rw [div_mul_eq_mul_div,mul_comm,heat,div_self yp.ne']
  have A : Ahead path n (y*√n+√n/y) ⌊√n/y⌋₊ := by
    have H := V.past_ahead xp e a b m
      (show (y*√n+√n/y)*V.speed ≤ h*V.speed-2 by linarith [congrArg (fun z => y*z) heat])
      (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ √n/y by positivity)) S.le |>.trans G.le)
    rwa [l] at H
  have K : position path n = h+tip v := by rw [←l,m.tip_eq,tip_append,e.1]
  refine ⟨A,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ S
    rw [K,Int.cast_add,Int.cast_natCast]
    linarith [congrArg (fun z => y*z) heat,b.1.2.1]
  · apply le_of_mul_le_mul_right _ S
    rw [K,Int.cast_add,Int.cast_natCast]
    linarith [congrArg (fun z => y*z) heat,b.1.2.2.1,
      show 10/y*√n*V.speed=10 by field_simp;linarith]
  intro i hi
  apply le_of_mul_le_mul_right _ S
  apply (V.glued_ceiling e (by linarith : 0 ≤ x) b m (hi.trans l.ge)).trans
  linarith [congrArg (fun z => y*z) heat]

end Tilt
end KiwiLean.S0009
