import KiwiLean.R007.ExactWingEnergy
import KiwiLean.R007.BallotOrbit

/-! # Forward charge paths suffice for all the Durfee cuts

The weights min(1,k/i) are decreasing in i. A forward ballot path with
the area-weighted increments therefore controls every cut, with the
same allowance for an initial height. Swaps act on the entire size
fiber using a common padding to the maximal possible Durfee side.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

theorem side_le_root {n : ℕ} (u : atArea n) : u.val.d ≤ n.sqrt := by
  apply Nat.le_sqrt'.mpr
  have e : u.val.d^2 + arrayMass u.val.counts.1 + arrayMass u.val.counts.2 = n := u.property
  omega

private theorem safe_real {d : ℕ} (a : Fin d → ℤ) (x : ℤ) (b : Fin d → Bool)
    (H : safe a x b) (w : Fin d → ℝ) (u : ℝ) (U : 0 ≤ u) (W : ∀ i, 0 ≤ w i)
    (M : Antitone w) (C : ∀ i, w i ≤ u) :
    0 ≤ x*u + ∑ i : Fin d, w i * (signStep (a i) (b i):ℝ) := by
  induction d generalizing x u with
  | zero =>
    simpa using mul_nonneg (show (0:ℝ) ≤ x by exact_mod_cast safe_start a x b H) U
  | succ d ih =>
    have E := ih (fun i => a i.succ) (x+signStep (a 0) (b 0)) (fun i => b i.succ) H.2
      (fun i => w i.succ) (w 0) (W 0) (fun i => W i.succ)
      (fun _ _ h => M (Fin.succ_le_succ_iff.mpr h)) (fun i => M (Fin.zero_le i.succ))
    rw [Fin.sum_univ_succ]
    have R := mul_nonneg (show (0:ℝ) ≤ x by exact_mod_cast H.1) (sub_nonneg.mpr (C 0))
    push_cast at E
    nlinarith only [E,R]

private def bits {D d : ℕ} (b : Fin D → Bool) (i : Fin d) : Bool :=
  if h : i.rev.val < D then b ⟨i.rev.val,h⟩ else false

def scramble {n : ℕ} (b : Fin n.sqrt → Bool) (u : atArea n) : atArea n :=
  ⟨⟨u.val.d, spins u.val.counts (bits b)⟩,(spins_area _ _).trans u.property⟩

def shuffle {n : ℕ} (b : Fin n.sqrt → Bool) : atArea n ≃ atArea n where
  toFun := scramble b
  invFun := scramble b
  left_inv u := Subtype.ext (congrArg (DurfeeCode.mk _) (spins_involution u.val.counts (bits b)))
  right_inv u := Subtype.ext (congrArg (DurfeeCode.mk _) (spins_involution u.val.counts (bits b)))

private theorem w_step (k i : ℕ) :
    min 1 ((k:ℝ)/(i+1)) * (i+1:ℝ) = (min k (i+1):ℕ) := by
  rw [min_mul_of_nonneg _ _ (by positivity),one_mul,div_mul_cancel₀ _ (by positivity)]
  simp [min_comm]

private theorem weighted_cuts {n : ℕ} (u : atArea n) (b : Fin n.sqrt → Bool) (k : ℕ) :
    let v := (scramble b u).val.counts
    (cappedMass k v.2:ℝ) - cappedMass k v.1 =
      ∑ i : Fin n.sqrt, min 1 ((k:ℝ)/(i.val+1)) * (signStep (weightedStep u i) (b i):ℝ) := by
  let d := u.val.d
  let v := spins u.val.counts (bits b)
  change (cappedMass k v.2:ℝ) - cappedMass k v.1 = _
  unfold cappedMass
  push_cast
  rw [← sum_sub_distrib]
  let e (i : Fin d) := i.castLE (side_le_root u)
  have he : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val n.sqrt) h)
  refine sum_of_injOn e he.injOn (fun i _ => mem_univ _) ?_ ?_
  · intro j _ hj
    have hg : ¬ j.val < u.val.d := fun h =>
      hj ⟨⟨j.val,h⟩,mem_univ _,rfl⟩
    simp [weightedStep,signStep,countX,flip,hg]
  · intro i _
    have hi : i.val < n.sqrt := i.isLt.trans_le (side_le_root u)
    have hw : signStep (weightedStep u (e i)) (b (e i)) =
        ((i.val:ℤ)+1)*((v.2 i:ℤ) - v.1 i) := by
      have hh := spins_signed u.val.counts (bits b) i
      simp only [bits,Fin.rev_rev,dite_eq_left hi,revDiff] at hh
      change _ = _*((spins u.val.counts (bits b)).2 i - ((spins u.val.counts (bits b)).1 i:ℤ))
      rw [← hh]
      have he1 : countX i.val (flip u.val) = u.val.counts.2 i := by
        unfold countX
        rw [dite_eq_left (show i.val < (flip u.val).d from i.isLt)]
        rfl
      simp only [weightedStep,e,Fin.val_castLE,he1]
      simp only [countX,dite_eq_left i.isLt,signStep,mul_ite,mul_neg]
      rfl
    rw [hw]
    simp only [e,Fin.val_castLE,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_sub,← mul_assoc,w_step]
    push_cast
    ring

def allowance (L : ℕ) (u : DurfeeCode) :=
  ∀ k ≤ u.d, cappedMass k u.counts.1 ≤ cappedMass k u.counts.2 + L

theorem safe_allowance {n : ℕ} (u : atArea n) (b : Fin n.sqrt → Bool) {L : ℕ}
    (h : safe (weightedStep u) L b) : allowance L (scramble b u).val := by
  intro k _
  let w (i : Fin n.sqrt) := min 1 ((k:ℝ)/(i.val+1))
  have hm : Antitone w := by
    intro i j hij
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) _))
  have he := safe_real _ _ _ h w 1 zero_le_one (fun _ => by unfold w; positivity) hm
    (fun _ => min_le_left ..)
  unfold w at he
  rw [← weighted_cuts u b k,mul_one,Int.cast_natCast] at he
  exact_mod_cast (show (cappedMass k (scramble b u).val.counts.1:ℝ) ≤
    cappedMass k (scramble b u).val.counts.2 + (L:ℝ) by linarith)

#print axioms safe_allowance
end KiwiLean.R007.Switch
