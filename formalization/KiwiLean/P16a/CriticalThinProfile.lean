module

public import KiwiLean.P16a.CriticalThinMargin
public import KiwiLean.P16a.CriticalPrimes

/-! The two leading primes and the reservoir cost of the remainder. -/

@[expose] public section
namespace KiwiLean.P16a.CriticalThin
open Finset Real
noncomputable section

def bin (z : ℕ) := ⌈log z⌉₊
def cost (b : ℝ) (z : ℕ) := max (log z-b) 0
def budget (L J U b ℓ X Y : ℝ) := L - (X+Y)/2 - U - Y/ℓ - b - 80*J

variable {n : ℕ} {L J U b ℓ X Y : ℝ} {P T : Finset ℕ} {x y : ℕ}

private lemma peel (P : Finset ℕ) :
    ∃ x : ℕ, (x = 1 ∨ x ∈ P) ∧ (∀ z ∈ P, z ≤ x) ∧
      log x + ∑ z ∈ P.erase x, log z = ∑ z ∈ P, log z := by
  rcases P.eq_empty_or_nonempty with h | h
  · exact ⟨1, Or.inl rfl, by simp [h], by simp [h]⟩
  exact ⟨P.max' h, Or.inr (P.max'_mem h), fun z hz => P.le_max' z hz,
    add_sum_erase _ (fun z : ℕ => log z) (P.max'_mem h)⟩

structure Pieces (L : ℝ) (P : Finset ℕ) (x y : ℕ) (T : Finset ℕ) : Prop where
  xpos : 1 ≤ x
  ypos : 1 ≤ y
  yx : y ≤ x
  xl : log x ≤ L/2
  total : log x + log y + ∑ z ∈ T, log z ≤ L
  sub : T ⊆ P
  cover : P ⊆ {x,y} ∪ T
  later : ∀ z ∈ T, 1 ≤ z ∧ z ≤ y

lemma pieces (hn : 1 ≤ n) (hp : P ⊆ Nat.primesLE n.sqrt) (hu : ∏ z ∈ P, z ≤ n) :
    ∃ x y T, Pieces (log n) P x y T := by
  have hz (z) (h : z ∈ P) : 1 ≤ z := (Nat.mem_primesLE.mp (hp h)).2.pos
  obtain ⟨x,hx,hxm,hxs⟩ := peel P
  obtain ⟨y,hy,hym,hys⟩ := peel (P.erase x)
  have hx₀ : 1 ≤ x := hx.elim (fun h => h.ge) (fun h => hz x h)
  have hy₀ : 1 ≤ y := hy.elim (fun h => h.ge) (fun h => hz y (mem_erase.mp h).2)
  have hxy : y ≤ x := hy.elim (fun h => h.le.trans hx₀) (fun h => hxm y (mem_erase.mp h).2)
  have hx' : x*x ≤ n := hx.elim (fun h => by simpa [h] using hn)
    (fun h => Nat.le_sqrt.mp (Nat.mem_primesLE.mp (hp h)).1)
  have hxr := Nat.cast_pos (α := ℝ) |>.mpr hx₀
  have hs : (P.erase x).erase y ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨x,y,(P.erase x).erase y,hx₀,hy₀,hxy,?_,?_,hs,?_,fun z h =>
    ⟨hz z (hs h),hym z (mem_erase.mp h).2⟩⟩
  · have h := log_le_log (mul_pos hxr hxr) (by exact_mod_cast hx' : (x:ℝ)*x ≤ n)
    rw [log_mul hxr.ne' hxr.ne'] at h
    linarith
  · have h := (Nat.cast_le (α := ℝ)).mpr hu
    rw [Nat.cast_prod] at h
    have hz' (z) (h : z ∈ P) : 0 < (z:ℝ) := Nat.cast_pos.mpr (hz z h)
    have hv := log_le_log (prod_pos hz') h
    rw [Real.log_prod (fun z hz => (hz' z hz).ne')] at hv
    linarith only [hv,hxs,hys]
  · intro z hz
    by_cases h : z = x ∨ z = y
    · exact mem_union_left _ (by simpa using h)
    exact mem_union_right _ (mem_erase.mpr ⟨fun he => h (.inr he),mem_erase.mpr
      ⟨fun he => h (.inl he),hz⟩⟩)

lemma bin_upper (hx : 1 ≤ x) : (bin x:ℝ) ≤ log x + 1 :=
  (Nat.ceil_lt_add_one (log_nonneg (Nat.one_le_cast.mpr hx))).le

lemma bin_value (hx : 1 ≤ x) : (x:ℝ) ≤ exp (bin x) :=
  (log_le_iff_le_exp (Nat.cast_pos.mpr hx)).mp (Nat.le_ceil _)

lemma Pieces.bin_le (h : Pieces L P x y T) : bin y ≤ bin x :=
  Nat.ceil_mono (log_le_log (Nat.cast_pos.mpr h.ypos) (Nat.cast_le.mpr h.yx))

lemma Pieces.allowance (h : Pieces L P x y T) (s : Scale L J U b ℓ) :
    ∑ z ∈ T, cost b z ≤ budget L J U b ℓ (bin x) (bin y) := by
  let A := T.filter fun z : ℕ => b < log z
  let u := (log x + log y)/2
  have hs : A ⊆ T := filter_subset _ _
  have hx := bin_upper h.xpos
  have hy := bin_upper h.ypos
  have hyx := log_le_log (Nat.cast_pos.mpr h.ypos) (Nat.cast_le.mpr h.yx)
  have ht : 2*u + ∑ z ∈ A, log z ≤ L := by
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => log z) hs
      (fun z hz _ => log_nonneg (Nat.one_le_cast.mpr (h.later z hz).1))
    unfold u
    linarith only [hu,h.total]
  have hm : ∑ z ∈ A, log z ≤ ((A.card:ℝ)+2-2)*u := by
    rw [add_sub_cancel_right,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    have he := h.later z (hs hz)
    exact (log_le_log (Nat.cast_pos.mpr he.1) (Nat.cast_le.mpr he.2)).trans
      (by unfold u; linarith only [hyx])
  have he : ∑ z ∈ T, cost b z = ∑ z ∈ A, log z - (A.card:ℝ)*b := by
    rw [← sum_subset hs (f := cost b) (by
      intro z hz hA
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h => hA (mem_filter.mpr ⟨hz,h⟩))))]
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_congr rfl fun z hz => max_eq_left (sub_nonneg.mpr (mem_filter.mp hz).2.le)
  rw [he]
  apply s.cost
  · have hv := arithmetic_bound s.pos s.bl (by simp : (2:ℝ) ≤ A.card+2) hm ht
    unfold u at hv
    linarith only [hx,hy,hv]
  · unfold u at ht
    linarith only [hx,hy,hyx,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) s.bl.le]

end
end KiwiLean.P16a.CriticalThin
