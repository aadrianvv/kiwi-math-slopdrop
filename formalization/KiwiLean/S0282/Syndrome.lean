module

public import KiwiLean.S0282.Geometry
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators
open WithLp

noncomputable section

variable {d : ℕ}

def coordWeight {α : Type*} [Zero α] (x : Fin d → α) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ x j ≠ 0).card

def syndrome {q ℓ : ℕ} (H : Fin ℓ → Fin d → ZMod q) (x : Fin d → ZMod q) :
    Fin ℓ → ZMod q :=
  fun r ↦ ∑ j, H r j * x j

def syndromeInt {q ℓ : ℕ} (H : Fin ℓ → Fin d → ZMod q) (x : Fin d → ℤ) :
    Fin ℓ → ZMod q :=
  syndrome H (fun j ↦ (x j : ZMod q))

def NoShortKernel {q ℓ : ℕ} (H : Fin ℓ → Fin d → ZMod q) (t : ℕ) : Prop :=
  ∀ x : Fin d → ZMod q, syndrome H x = 0 → x ≠ 0 → t < coordWeight x

def vec (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ (x j : ℝ)

def Shell (C w : ℝ) (x : Fin d → ℤ) : Prop :=
  |‖vec x‖ ^ 2 - C| ≤ w

lemma intCast_ne_zero_of_abs_lt {q : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hlt : |z| < (q : ℤ)) : (z : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  apply hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  rw [Int.natAbs_natCast, ← Int.natAbs_abs z]
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg z) hlt

lemma syndromeInt_add {q ℓ : ℕ} (H : Fin ℓ → Fin d → ZMod q) (x y : Fin d → ℤ) :
    syndromeInt H (x + y) = syndromeInt H x + syndromeInt H y := by
  funext r
  simp [syndromeInt, syndrome, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma syndromeInt_sub {q ℓ : ℕ} (H : Fin ℓ → Fin d → ZMod q) (x y : Fin d → ℤ) :
    syndromeInt H (x - y) = syndromeInt H x - syndromeInt H y := by
  funext r
  simp [syndromeInt, syndrome, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

lemma vec_apply (x : Fin d → ℤ) (j : Fin d) : vec x j = (x j : ℝ) := by
  exact congrFun (WithLp.ofLp_toLp 2 (fun j : Fin d ↦ (x j : ℝ))) j

lemma vec_add (x y : Fin d → ℤ) : vec (x + y) = vec x + vec y := by
  ext j
  simp [vec_apply]

lemma vec_sub (x y : Fin d → ℤ) : vec (x - y) = vec x - vec y := by
  ext j
  simp [vec_apply]

lemma norm_sq_vec (x : Fin d → ℤ) : ‖vec x‖ ^ 2 = ∑ j, (x j : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [vec_apply]

lemma coordWeight_intCast_le {q : ℕ} (x : Fin d → ℤ) :
    coordWeight (fun j ↦ (x j : ZMod q)) ≤ coordWeight x := by
  classical
  unfold coordWeight
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hzero
  apply hj.2
  simp [hzero]

lemma coordWeight_le_sum_sq (x : Fin d → ℤ) :
    (coordWeight x : ℝ) ≤ ∑ j, (x j : ℝ) ^ 2 := by
  classical
  calc
    (coordWeight x : ℝ) = ∑ j, if x j ≠ 0 then (1 : ℝ) else 0 := by
      simp [coordWeight, Finset.card_filter]
    _ ≤ ∑ j, (x j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : x j = 0
      · simp [h]
      · simp [h]
        have habsZ : 1 ≤ |x j| := Int.one_le_abs h
        have habs : (1 : ℝ) ≤ |(x j : ℝ)| := by exact_mod_cast habsZ
        have hprod := mul_nonneg (sub_nonneg.mpr habs)
          (show 0 ≤ |(x j : ℝ)| + 1 by positivity)
        nlinarith [sq_abs (x j : ℝ)]

lemma coordWeight_le_norm_sq (x : Fin d → ℤ) :
    (coordWeight x : ℝ) ≤ ‖vec x‖ ^ 2 := by
  rw [norm_sq_vec]
  exact coordWeight_le_sum_sq x

theorem eq_zero_of_shell_threeAP_of_noShortKernel {q ℓ t : ℕ} {C w : ℝ}
    (H : Fin ℓ → Fin d → ZMod q) (hker : NoShortKernel H t) (ht : t = 2 * w)
    {u h : Fin d → ℤ} (hbox : ∀ j, |h j| < (q : ℤ))
    (hsyn : syndromeInt H u = syndromeInt H (u + h))
    (hm : Shell C w (u - h)) (h0 : Shell C w u) (hp : Shell C w (u + h)) :
    h = 0 := by
  classical
  by_contra hne
  have hmod : (fun j ↦ (h j : ZMod q)) ≠ 0 := by
    intro hzero
    apply hne
    funext j
    by_contra hj
    exact (intCast_ne_zero_of_abs_lt hj (hbox j)) (congrFun hzero j)
  have hs : syndromeInt H h = 0 := by
    have hcongr := congrArg (fun s ↦ s - syndromeInt H u) hsyn
    simpa [syndromeInt_add] using hcongr.symm
  have hweightNat : t < coordWeight (fun j ↦ (h j : ZMod q)) :=
    hker _ hs hmod
  have hweight : (t : ℝ) < ‖vec h‖ ^ 2 := by
    calc
      (t : ℝ) < (coordWeight (fun j ↦ (h j : ZMod q)) : ℝ) := by exact_mod_cast hweightNat
      _ ≤ (coordWeight h : ℝ) := by exact_mod_cast coordWeight_intCast_le (q := q) h
      _ ≤ ‖vec h‖ ^ 2 := coordWeight_le_norm_sq h
  have hstep : 2 * ‖vec h‖ ^ 2 ≤ 4 * w := by
    apply two_norm_step_sq_le_four_width (C := C) (w := w) (u := vec u) (h := vec h)
    · simpa only [Shell, vec_sub] using hm
    · exact h0
    · simpa only [Shell, vec_add] using hp
  rw [ht] at hweight
  linarith

end

end KiwiLean.S0282
