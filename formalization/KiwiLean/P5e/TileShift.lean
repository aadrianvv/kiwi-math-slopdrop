import KiwiLean.P5e.DyadicTile

/-! Adjacent dyadic grids. The one-third shift reverses sign upon
taking children, even when the addresses are chosen independently. -/
namespace KiwiLean.P5e.Spatial.Tile
noncomputable section

def offset (I J : Tile) : Prop := I.len = J.len ∧
  ∃ k : ℤ, 3*(I.lo-J.lo) = (3*(k:ℝ)+1)*I.len

def margin (I : Tile) (x : ℝ) : Prop :=
  I.lo ≤ x-I.len/6 ∧ x+I.len/6 ≤ I.hi

def bit (b : Bool) : ℤ := if b then 1 else 0
def edge (I : Tile) (b : Bool) : ℝ := I.lo + (bit b:ℝ)*I.len

theorem child_lo (I : Tile) (b : Bool) :
    (I.child b).lo = I.lo + (bit b:ℝ)*(I.len/2) := by
  cases b <;> simp [bit,mid]

variable {I J : Tile} {x : ℝ}

theorem offset.children (h : I.offset J) (b c : Bool) :
    (J.child c).offset (I.child b) := by
  obtain ⟨hl,k,hk⟩ := h
  refine ⟨by rw [child_len,child_len,hl],bit c - bit b - 2*k - 1,?_⟩
  rw [child_lo,child_lo,child_len,← hl]
  push_cast
  linarith only [hk]

theorem offset.edges (h : I.offset J) (b c : Bool) :
    I.len/3 ≤ |I.edge b-J.edge c| := by
  obtain ⟨hl,k,hk⟩ := h
  let j := k + bit b - bit c
  have he : 3*(I.edge b-J.edge c) = (3*(j:ℝ)+1)*I.len := by
    unfold edge j
    rw [← hl]
    push_cast
    linarith only [hk]
  by_cases hj : 0 ≤ j
  · have hh : (0:ℝ) ≤ j := by exact_mod_cast hj
    exact le_trans (by linarith only [he,mul_nonneg hh I.pos.le]) (le_abs_self (I.edge b-J.edge c))
  · have hh : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact le_trans (by linarith only [he,mul_le_mul_of_nonneg_right hh I.pos.le,I.pos])
      (neg_le_abs (I.edge b-J.edge c))

theorem close_edge (hx : I.covers x) (hm : ¬ I.margin x) :
    ∃ b, |I.edge b - x| < I.len/6 := by
  by_cases h : I.lo ≤ x-I.len/6
  · have hh : I.hi < x+I.len/6 := lt_of_not_ge (fun he ↦ hm ⟨h,he⟩)
    refine ⟨true,?_⟩
    rw [show I.edge true = I.hi by simp [edge,bit,hi],abs_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith only [hh]
  · refine ⟨false,?_⟩
    rw [show I.edge false = I.lo by simp [edge,bit],abs_of_nonpos (sub_nonpos.mpr hx.1)]
    linarith only [lt_of_not_ge h]

theorem offset.one_margin (h : I.offset J) (hi : I.covers x) (hj : J.covers x) :
    I.margin x ∨ J.margin x := by
  by_cases hm : I.margin x
  · exact .inl hm
  refine .inr ?_
  by_contra hn
  obtain ⟨b,hb⟩ := close_edge hi hm
  obtain ⟨c,hc⟩ := close_edge hj hn
  rw [abs_sub_comm,← h.1] at hc
  linarith only [h.edges b c,abs_sub_le (I.edge b) x (J.edge c),hb,hc]

#print axioms offset.one_margin
end
end KiwiLean.P5e.Spatial.Tile