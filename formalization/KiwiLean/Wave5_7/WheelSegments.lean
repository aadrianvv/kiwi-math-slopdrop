import KiwiLean.Wave5_7.WheelDrawing

namespace KiwiLean.Wave5_7
open SimpleGraph

noncomputable def spokeRadius {d : ℕ} (q : Fin d) : ℝ := (q.val+1:ℝ)/(d:ℝ)

theorem spokeRadius_pos {d : ℕ} (hd : 0 < d) (q : Fin d) :
    0 < spokeRadius q := div_pos (by positivity) (by exact_mod_cast hd)

theorem spokeRadius_le {d : ℕ} (hd : 0 < d) (q : Fin d) :
    spokeRadius q ≤ 1 := by
  have H : (q.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast q.isLt
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  exact (div_le_one hD).mpr H

theorem spokeRadius_eq_one {d : ℕ} (hd : 0 < d) (q : Fin d) :
    spokeRadius q = 1 ↔ q.val+1 = d := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  rw [spokeRadius,div_eq_iff (ne_of_gt hD),one_mul]
  exact_mod_cast Iff.rfl (a:=q.val+1 = d)

def radialInterior {d : ℕ} (i : Fin (8*d)) (q : Fin d) (P : Plane) : Prop :=
  ∃ r : ℝ, (q.val:ℝ)/(d:ℝ) < r ∧ r < ((q.val:ℝ)+1)/(d:ℝ) ∧ dil r (rimPoint i) = P

theorem radialSegmentInterior {d : ℕ} {a b : WheelV d} {P : Plane} {i : Fin (8*d)}
    {q : Fin d} (hd : 0 < d) (hV : s(a,b) = spokeEdge i q)
    (hP : OpenSegment (wheelPoint a) (wheelPoint b) P) : radialInterior i q P := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hbounds (lo hi : ℝ) (hlt : lo < hi) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      lo < (1-t)*lo+t*hi ∧ (1-t)*lo+t*hi < hi := by
    have H := mul_pos ht (sub_pos.mpr hlt)
    have J := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hlt)
    constructor <;> linarith
  have hlt : (q.val:ℝ)/(d:ℝ) < spokeRadius q :=
    div_lt_div_of_pos_right (by linarith) hD
  have hcoord (lo hi : ℝ) (he : lo = (q.val:ℝ)/(d:ℝ))
      (he' : hi = spokeRadius q) {a b : WheelV d}
      (ha : wheelPoint a = dil lo (rimPoint i)) (hb : wheelPoint b = dil hi (rimPoint i))
      (h : OpenSegment (wheelPoint a) (wheelPoint b) P) : radialInterior i q P := by
    obtain ⟨t,ht,ht',htP⟩ := h
    rw [ha,hb,lerp_dil] at htP
    obtain ⟨H,J⟩ := hbounds lo hi (he ▸ he' ▸ hlt) t ht ht'
    exact ⟨_,he ▸ H,he' ▸ J,htP⟩
  have hqP : wheelPoint (spoke i q) = dil (spokeRadius q) (rimPoint i) := rfl
  by_cases hq : q.val = 0
  · have H : wheelPoint (hub d) = dil ((q.val:ℝ)/(d:ℝ)) (rimPoint i) := by
      simp [hub,wheelPoint,dil,hq]
    simp only [spokeEdge,hq,ite_true,Sym2.eq_iff] at hV
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hV
    · exact hcoord _ _ rfl rfl H hqP (openSegment_swap.mp hP)
    · exact hcoord _ _ rfl rfl H hqP hP
  · let r : Fin d := finPred q
    have hrq : r.val+1 = q.val := by change q.val-1+1 = q.val; omega
    have H : wheelPoint (spoke i r) = dil ((q.val:ℝ)/(d:ℝ)) (rimPoint i) := by
      have hR : (r.val : ℝ)+1 = q.val := by exact_mod_cast hrq
      change dil (((r.val : ℝ)+1)/(d:ℝ)) (rimPoint i) = _
      rw [hR]
    simp only [spokeEdge,hq,ite_false] at hV
    change s(a,b) = s(spoke i q,spoke i r) at hV
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := Sym2.eq_iff.mp hV
    · exact hcoord _ _ rfl rfl H hqP (openSegment_swap.mp hP)
    · exact hcoord _ _ rfl rfl H hqP hP

theorem radialInterior_interior {d : ℕ} (hd : 0 < d) {i : Fin (8*d)} {q : Fin d}
    {P : Plane} (h : radialInterior i q P) : triangleOpen (wheelSpan d) P := by
  obtain ⟨r,hr,hr',rfl⟩ := h
  exact triangle_dil_interior (wheelSpan_pos hd) (rimPoint_border i).1
    (lt_of_le_of_lt (by positivity) hr).le (hr'.trans_le (spokeRadius_le hd q))

theorem radialInterior_disjoint {d : ℕ} (hd : 0 < d) {i j : Fin (8*d)} {q r : Fin d}
    {P : Plane} (h : radialInterior i q P) (h' : radialInterior j r P) :
    i = j ∧ q = r := by
  obtain ⟨x,hx,hx',he⟩ := h
  obtain ⟨y,hy,hy',he'⟩ := h'
  obtain ⟨H,rfl⟩ := wheelRadius_injective (lt_of_le_of_lt (by positivity) hx)
    (lt_of_le_of_lt (by positivity) hy) (he.trans he'.symm)
  refine ⟨H,Fin.ext ?_⟩
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ := (lt_div_iff₀ hD).mp hx'
  have h₂ := (div_lt_iff₀ hD).mp hy
  have h₃ := (lt_div_iff₀ hD).mp hy'
  have h₄ := (div_lt_iff₀ hD).mp hx
  have ha : (r.val : ℝ) < (q.val : ℝ)+1 := by linarith
  have hb : (q.val : ℝ) < (r.val : ℝ)+1 := by linarith
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast hb)) (Nat.le_of_lt_succ (by exact_mod_cast ha))

theorem radialInterior_no_vertex {d : ℕ} (hd : 0 < d) {i : Fin (8*d)} {q : Fin d}
    {v : WheelV d} (h : radialInterior i q (wheelPoint v)) : False := by
  obtain ⟨r,hr,hr',he⟩ := h
  have hp : 0 < r := lt_of_le_of_lt (by positivity) hr
  rcases v with u | ⟨j,p⟩
  · have hx := congrArg Prod.fst he
    by_cases hi : i.val+1 = 8*d
    all_goals simp only [rimPoint,hi,ite_true,ite_false,wheelPoint,dil,mul_one,mul_neg] at hx
    all_goals linarith
  · obtain ⟨_,hR⟩ := wheelRadius_injective hp (spokeRadius_pos hd p) he
    rw [hR,spokeRadius] at hr hr'
    have hD : (0 : ℝ) < d := by exact_mod_cast hd
    have h₁ := (div_lt_div_iff_of_pos_right hD).mp hr
    have h₂ := (div_lt_div_iff_of_pos_right hD).mp hr'
    have H : q.val < p.val+1 := by exact_mod_cast h₁
    have J : p.val+1 < q.val+1 := by exact_mod_cast h₂
    omega

end KiwiLean.Wave5_7
