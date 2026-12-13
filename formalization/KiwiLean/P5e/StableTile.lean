import KiwiLean.P5e.DyadicTile

/-! A stable tile is occupied, both children are stable one level
less, and neither child slope changes by more than δ/2. Uniform
control of the open-gap and bend tests follows geometrically. -/
namespace KiwiLean.P5e.Spatial.Tile
noncomputable section

def stable (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℕ → Tile → Prop
  | 0, I => I.active S
  | h+1, I => I.active S ∧ ∀ b : Bool, stable S f δ h (I.child b) ∧
      |(I.child b).slope f - I.slope f| ≤ δ/2

def Gap (I : Tile) (S : Set ℝ) (δ : ℝ) : Prop :=
  ∃ x : ℝ, I.lo ≤ x ∧ x+δ*I.len ≤ I.hi ∧ ∀ t ∈ S, t ∉ Set.Ioo x (x+δ*I.len)

def Bend (I : Tile) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ t, I.covers t ∧ δ*I.len < |f t - I.line f t|

def Bad (I : Tile) (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  I.Gap S δ ∨ I.Bend f δ

variable {S : Set ℝ} {f : ℝ → ℝ} {δ : ℝ} {h : ℕ} {I : Tile} {t : ℝ}

theorem stable.net (hh : stable S f δ h I) (ht : I.covers t) :
    ∃ x ∈ S, I.covers x ∧ |x-t| ≤ I.len/(2:ℝ)^h := by
  induction h generalizing I with
  | zero =>
    obtain ⟨x,hx,hc⟩ := (show I.active S from hh)
    exact ⟨x,hx,hc,by simpa using width hc ht⟩
  | succ h ih =>
    rw [stable] at hh
    obtain ⟨b,hb⟩ := choose_child ht
    obtain ⟨x,hx,hc,hd⟩ := ih (hh.2 b).1 hb
    refine ⟨x,hx,I.child_covers b hc,hd.trans_eq ?_⟩
    rw [child_len,pow_succ]
    ring

theorem stable.affine (hh : stable S f δ h I) (hf : Short f) (hd : 0 ≤ δ)
    (ht : I.covers t) :
    |f t-I.line f t| ≤ (δ/2 + 2/(2:ℝ)^h)*I.len := by
  induction h generalizing I with
  | zero =>
    rw [pow_zero,div_one]
    exact (line_inside hf ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (div_nonneg hd (by norm_num))) I.pos.le)
  | succ h ih =>
    rw [stable] at hh
    obtain ⟨b,hb⟩ := choose_child ht
    have hu := ih (hh.2 b).1 hb
    have hv := child_error b hb (hh.2 b).2
    rw [show f t-I.line f t =
      (f t-(I.child b).line f t) + ((I.child b).line f t-I.line f t) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq ?_)
    rw [child_len,pow_succ]
    ring

theorem stable.no_gap (hh : stable S f δ h I) (hd : 0 < δ)
    (hs : 1/(2:ℝ)^h ≤ δ/4) : ¬ I.Gap S δ := by
  rintro ⟨x,hl,hu,hx⟩
  have hp := mul_pos hd I.pos
  have hm : I.covers (x+δ*I.len/2) := ⟨by linarith,by linarith⟩
  obtain ⟨y,hy,_,he⟩ := hh.net hm
  have hb : I.len/(2:ℝ)^h ≤ δ*I.len/4 := by
    rw [show I.len/(2:ℝ)^h = (1/(2:ℝ)^h)*I.len by ring]
    exact (mul_le_mul_of_nonneg_right hs I.pos.le).trans_eq (by ring)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans hb)
  exact hx y hy ⟨by linarith,by linarith⟩

theorem stable.good (hh : stable S f δ h I) (hf : Short f) (hd : 0 < δ)
    (hs : 1/(2:ℝ)^h ≤ δ/4) : ¬ I.Bad S f δ := by
  rintro (hg | ⟨t,ht,he⟩)
  · exact hh.no_gap hd hs hg
  have hu : δ/2 + 2/(2:ℝ)^h ≤ δ := by
    rw [show 2/(2:ℝ)^h = 2*(1/(2:ℝ)^h) by ring]
    linarith
  exact he.not_ge ((hh.affine hf hd.le ht).trans (mul_le_mul_of_nonneg_right hu I.pos.le))

#print axioms stable.good
end
end KiwiLean.P5e.Spatial.Tile