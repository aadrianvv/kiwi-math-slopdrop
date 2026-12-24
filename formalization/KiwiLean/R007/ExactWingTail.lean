import KiwiLean.R007.PartitionPrice
import KiwiLean.R007.MarkedSwitch

/-! # Exponential tails for actual coordinates under exact area

Deleting a fixed number of columns is injective on the configurations
where this deletion is possible, regardless of the Durfee side.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory Filter Real Finset SideCLT

noncomputable instance areaFintype (n : ℕ) : Fintype (atArea n) :=
  (finite_atArea n).fintype

theorem area_count_eq (n : ℕ) : (Fintype.card (atArea n):ℝ) = partCount n := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (codesAtSize n)]
  rfl

def countX (i : ℕ) (u : DurfeeCode) :=
  if hi : i < u.d then u.counts.1 ⟨i,hi⟩ else 0

def weightX (i : ℕ) (u : DurfeeCode) : ℝ := ((i:ℝ)+1) * countX i u

private def chop (i t : ℕ) (u : DurfeeCode) : DurfeeCode :=
  if hi : i < u.d then ⟨u.d,dec ⟨i,hi⟩ t u.counts.1,u.counts.2⟩ else u

private def restore (i t : ℕ) (u : DurfeeCode) : DurfeeCode :=
  if hi : i < u.d then ⟨u.d,inc ⟨i,hi⟩ t u.counts.1,u.counts.2⟩ else u

private theorem chop_eq {i t : ℕ} (u : DurfeeCode) (h : t ≤ countX i u) :
    (chop i t u).area + (i+1)*t = u.area ∧ restore i t (chop i t u) = u := by
  by_cases hi : i < u.d
  · simp only [countX,dite_eq_left hi] at h
    have e := weighted_dec (d:=u.d) ⟨i,hi⟩ t u.counts.1 (fun j => j.val+1) h
    rw [chop,dite_eq_left hi]
    simp only [restore,dite_eq_left hi,inc_dec _ _ _ h,DurfeeCode.area,sizeOfArrays,
      arrayMass]
    change arrayMass (dec ⟨i,hi⟩ t u.counts.1) + (i+1)*t = arrayMass u.counts.1 at e
    unfold arrayMass at e
    exact ⟨by omega, trivial⟩
  · simp [countX,hi] at h
    simp [chop,restore,hi,h]

def PriceAt (n : ℕ) (C : ℝ) :=
  ∀ k : ℕ, partCount k ≤ C * partCount n * exp (((k:ℝ)-n) / temperature n)

theorem weightX_tail {C : ℝ} (hc : 0 < C) {n : ℕ} (h : PriceAt n C) (i j : ℕ) :
    (Nat.card {u : atArea n // (j:ℝ)*temperature n ≤ weightX i u.val}:ℝ) ≤
      C * partCount n * exp (-(j:ℝ)) := by
  let A := {u : atArea n // (j:ℝ)*temperature n ≤ weightX i u.val}
  let t := ⌈(j:ℝ)*temperature n / ((i:ℝ)+1)⌉₊
  let k := (i+1)*t
  have hp : 0 < (i:ℝ)+1 := by positivity
  have ht (u : A) : t ≤ countX i u.val.val := Nat.ceil_le.mpr
    ((div_le_iff₀ hp).mpr (by rw [mul_comm _ ((i:ℝ)+1)]; exact u.property))
  have he (u : A) : (chop i t u.val.val).area + k = n :=
    (chop_eq _ (ht u)).1.trans u.val.property
  have hm := temperature_pos n
  have hn := partCount_pos n
  by_cases ha : Nonempty A
  · let f : A → atArea (n-k) := fun u => ⟨chop i t u.val.val, show (chop i t u.val.val).area = n-k by
      have := he u
      omega⟩
    have inj : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      rw [← (chop_eq _ (ht u)).2,← (chop_eq _ (ht v)).2]
      exact congrArg (restore i t) (congrArg Subtype.val huv)
    have hcard := Nat.card_le_card_of_injective f inj
    rw [← Nat.card_congr (codesAtSize _)] at hcard
    have hk : k ≤ n := by have := he ha.some; omega
    refine le_trans (b := partCount (n-k)) ?_ ((h (n-k)).trans ?_)
    · exact (Nat.cast_le (α:=ℝ)).mpr hcard
    apply mul_le_mul_of_nonneg_left _ (mul_pos hc hn).le
    apply exp_le_exp.mpr
    rw [Nat.cast_sub hk]
    apply (div_le_iff₀ hm).mpr
    have hl : (j:ℝ)*temperature n ≤ (k:ℝ) := by
      unfold k
      push_cast
      rw [mul_comm ((i:ℝ)+1)]
      exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
    linarith
  · have : IsEmpty A := not_nonempty_iff.mp ha
    change (Nat.card A:ℝ) ≤ _
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    positivity

#print axioms weightX_tail
end KiwiLean.R007.Switch
