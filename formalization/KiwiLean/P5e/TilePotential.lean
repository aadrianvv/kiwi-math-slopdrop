import KiwiLean.P5e.TileWeight

/-! Accumulate the first h unweighted averages into a potential.
The telescoping identity converts an h-level loss to an immediate
one-step loss, so no partition by depth residues is necessary. -/
namespace KiwiLean.P5e.Spatial.Tile
open scoped Classical
noncomputable section

def potential (S : Set ℝ) (f : ℝ → ℝ) : ℕ → Tile → ℝ
  | 0,_ => 0
  | n+1,I => potential S f n I + mass S f n I

def factor (δ : ℝ) (h : ℕ) := 1 + loss δ h / (2*(h:ℝ))
def mark (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (I : Tile) : ℕ :=
  if I.Bad S f δ then 1 else 0

variable {S : Set ℝ} {f : ℝ → ℝ} {δ : ℝ} {h : ℕ} {I : Tile}

theorem potential_nonneg (S : Set ℝ) (hf : Short f) (n : ℕ) (I : Tile) :
    0 ≤ potential S f n I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (mass_nonneg S hf n I)

theorem potential_max (S : Set ℝ) (hf : Short f) (n : ℕ) (I : Tile) :
    potential S f n I ≤ 2*(n:ℝ) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [potential,Nat.cast_succ]
    linarith only [ih,mass_le S hf n I,I.weight_max f]

theorem potential_min (hf : Short f) (hh : 0 < h) (ha : I.active S) :
    1 ≤ potential S f h I := by
  induction h with
  | zero => exact False.elim (Nat.lt_irrefl _ hh)
  | succ n ih =>
    rw [potential]
    cases n with
    | zero =>
      simp only [potential,mass,ha,↓reduceIte,zero_add]
      exact I.weight_min hf
    | succ n =>
      exact (ih (Nat.succ_pos n)).trans (le_add_of_nonneg_right (mass_nonneg S hf _ I))

theorem telescope (S : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (I : Tile) :
    potential S f n (I.child false) + potential S f n (I.child true) =
      2 * (potential S f n I + mass S f n I - mass S f 0 I) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [potential,potential,potential,show mass S f (n+1) I =
      (mass S f n (I.child false) + mass S f n (I.child true))/2 from rfl]
    linarith only [ih]

theorem factor_gt (hd : 0 < δ) (hh : 0 < h) : 1 < factor δ h :=
  lt_add_of_pos_right _ (div_pos (loss_pos hd h) (by positivity))

theorem strengthen (hd : 0 < δ) (hh : 0 < h) {p : ℝ} (hp : p ≤ 2*h) :
    factor δ h * (p - loss δ h) ≤ p := by
  have hn : (0:ℝ) < 2*h := by positivity
  have hl := loss_pos hd h
  have hw : (loss δ h / (2*h)) * (p - loss δ h) ≤ loss δ h := by
    refine (mul_le_mul_of_nonneg_left (le_trans (sub_le_self p hl.le) hp)
      (div_pos hl hn).le).trans_eq (div_mul_cancel₀ _ hn.ne')
  rw [factor,add_mul,one_mul]
  linarith only [hw]

theorem weighted_split (S : Set ℝ) (hf : Short f) (hd : 0 < δ) (hu : δ ≤ 1)
    (hh : 0 < h) (hs : 1/(2:ℝ)^h ≤ δ/4) (I : Tile) :
    factor δ h ^ mark S f δ I *
      (potential S f h (I.child false) + potential S f h (I.child true)) ≤
        2*potential S f h I := by
  rw [telescope]
  by_cases ha : I.active S
  · rw [show mass S f 0 I = I.weight f from ite_eq_left ha,mark]
    split
    next hb =>
      rw [pow_one,mul_left_comm]
      have he : mass S f h I + loss δ h ≤ I.weight f := by
        exact le_of_not_gt fun H ↦ (near_stable hf hd hu H).good hf hd hs hb
      refine mul_le_mul_of_nonneg_left (le_trans ?_
        (strengthen hd hh (potential_max S hf h I))) (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith only [he])
        (zero_le_one.trans (factor_gt hd hh).le)
    next =>
      rw [pow_zero,one_mul]
      linarith only [mass_le S hf h I]
  · have hz (n : ℕ) : potential S f n I = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [potential,ih,mass_zero ha,add_zero]
    rw [hz,mass_zero ha,mass_zero ha]
    simp

#print axioms weighted_split
end
end KiwiLean.P5e.Spatial.Tile