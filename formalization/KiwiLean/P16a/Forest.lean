module

public import KiwiLean.P16a.ForestStart
public import KiwiLean.P16a.ForestGrowth

/-! A short subfamily with prescribed excess. Growing several trees
at once reduces the depth to a logarithm of the excess ratio. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle Real

private lemma forest_radius {v u s : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : 1 ≤ s) :
    ∃ k : ℕ, v < (1+u/(2*v)/2)^k * (4*s*v/u) ∧
      (⌈4*s*v/u⌉₊:ℝ) + 2*s + (4*(k:ℝ)+2)*s ≤ 1000*s*(1+v/u)*log (2+u/s) := by
  let W := 1+v/u
  let Q := 1+4*v/u
  let Y := 2+u/s
  let ρ := 1+u/(2*v)/2
  have hs₀ : 0 < s := by linarith
  have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hw' : 0 < W := by linarith
  have hq : 0 < Q := by unfold Q; positivity
  have hq' : Q ≤ 4*W := by unfold Q W; rw [mul_div_assoc]; linarith
  have hy : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hy' : 0 < Y := by linarith
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hl : 1/2 ≤ log Y := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [this,log_le_log (by norm_num) hy]
  have hl' : 0 < log Y := by linarith
  have hg : 1 ≤ Q * log ρ := by
    calc
      1 = Q * (1-ρ⁻¹) := by unfold Q ρ; field_simp; ring
      _ ≤ Q * log ρ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hρ) hq.le
  let k := ⌈10*W*log Y⌉₊
  have hk : 10*W*log Y ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < 10*W*log Y+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : Y < ρ^k := by
    rw [← log_lt_log_iff hy' (pow_pos hρ k),log_pow]
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [mul_le_mul_of_nonneg_right hq' hl'.le,hk,
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k),
      mul_pos hw' hl']
  refine ⟨k,?_,?_⟩
  · have hm : u/s < ρ^k := (by unfold Y; linarith : u/s < Y).trans hpow
    have hv' : (u/s)*(4*s*v/u) = 4*v := by field_simp
    exact (by linarith : v < (u/s)*(4*s*v/u)).trans
      (mul_lt_mul_of_pos_right hm (by positivity))
  · have hp := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*s*v/u)
    have hq₁ : s ≤ s*W := le_mul_of_one_le_right hs₀.le hw
    have hq₂ : s*W*(1/2) ≤ s*W*log Y := mul_le_mul_of_nonneg_left hl (by positivity)
    have he : 4*s*v/u = 4*s*(W-1) := by unfold W; ring
    change _ ≤ 1000*s*W*log Y
    linarith only [hp,hs,hq₁,hq₂,he,mul_lt_mul_of_pos_right hk' hs₀]

variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- A graph with excess u contains a witness to any excess s up to
u/4 at a cost logarithmic in u/s per unit of excess, after accounting
for the average path length. Loops and repeated edges are allowed. -/
theorem forest_excess (a b : E → V) (A : Finset E) {v u s : ℕ}
    (hs : 0 < s) (hu : 4*s ≤ u) (hv : (vertices a b A).card ≤ v)
    (he : v+u ≤ A.card) :
    ∃ T ⊆ A, (vertices a b T).card + s ≤ T.card ∧
      (T.card:ℝ) ≤ 1000*s*(1+(v:ℝ)/u)*log (2+(u:ℝ)/s) := by
  have hv₀ : 0 < v := by
    obtain ⟨e,he'⟩ := card_pos.mp (by omega : 0 < A.card)
    exact lt_of_lt_of_le (card_pos.mpr ⟨a e,(mem_vertices a b).mpr ⟨e,he',Or.inl rfl⟩⟩) hv
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv₀
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  obtain ⟨k,hk,hcost⟩ := forest_radius hv' hu' hs'
  obtain ⟨H,hHA,hd,B,hB,hc,hvB,hstart⟩ := forest_start a b hv he hs hu
  have hbound : ((B.card+(4*k+2)*s:ℕ):ℝ) ≤ 1000*s*(1+(v:ℝ)/u)*log (2+(u:ℝ)/s) := by
    refine le_trans ?_ hcost
    exact_mod_cast Nat.add_le_add_right hc ((4*k+2)*s)
  rcases hstart with hgain | hsize
  · exact ⟨B,hB.trans hHA,hgain,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hbound⟩
  let ρ := (u:ℝ)/(2*v)
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hinit : 2*(s:ℝ) ≤ ρ*(vertices a b B).card := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsize hρ)
    unfold ρ
    field_simp
    norm_num
  have hpow : ((vertices a b H).card:ℝ) < (1+ρ/2)^k*(vertices a b B).card := by
    have hh := (card_le_card (vertices_mono a b hHA)).trans hv
    exact (Nat.cast_le.mpr hh).trans_lt (hk.trans_le (mul_le_mul_of_nonneg_left hsize
      (by change 0 ≤ (1+ρ/2)^k; positivity)))
  have hH : H.Nonempty := by
    have hh : 0 < ((vertices a b B).card:ℝ) := lt_of_lt_of_le (by positivity) hsize
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    obtain ⟨e,he',_⟩ := (mem_vertices a b).mp hx
    exact ⟨e,hB he'⟩
  obtain ⟨T,hT,hgain,ht⟩ := forest_excess_of_pow hH hρ hd hB Subset.rfl (vertices_mono a b hB)
    (by omega) hinit hpow
  exact ⟨T,hT.trans hHA,hgain,(Nat.cast_le.mpr ht).trans hbound⟩

end KiwiLean.P16a
