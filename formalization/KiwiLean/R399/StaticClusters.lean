import KiwiLean.R399.TrimErrors
import KiwiLean.R399.Saturation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# R399 §3: static clusters on arbitrary final columns

A linear trace bound gives the explicit VC budget d = 4a. Choose a sample
of N/(4q) columns and predict each unsampled bit by majority in its group.
The projection estimate controls the total prediction error on the
distinct traces on X. After trimming the high errors, at most N/q columns
suffice for small diameter. Saturation then supplies the crossing bound.
-/

set_option autoImplicit false
open Finset
open scoped Classical

namespace KiwiLean.R399

open Projection

variable {C R : Type*}

private theorem sq_le_pow_two {n : ℕ} (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- A linear trace bound forces VC dimension at most 4a. -/
theorem shattered_le_four_mul [Fintype R] {a : ℕ} (ha : 1 ≤ a)
    {row : R → C → Prop} (ht : TraceBound row a)
    (F : Finset R) (T : Finset C)
    (hs : 2^T.card ≤ (F.image (trace row T)).card) : T.card ≤ 4*a := by
  by_cases hn : 4 ≤ T.card
  · have hh := ht T (card_pos.mp (by omega))
    have hcard := card_le_card (image_mono (trace row T) (subset_univ F))
    have h := (sq_le_pow_two hn).trans (hs.trans (hcard.trans hh))
    rw [sq] at h
    have := Nat.le_of_mul_le_mul_right h (by omega)
    omega
  · omega

private theorem error_budget {a d q N m n E : ℕ}
    (hn : n ≤ a*N) (hm : N ≤ 4*q*(m+1))
    (he : (m+1)*E ≤ (N-m)*(d*n)) : E ≤ 4*d*a*q*N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
  calc
    _ ≤ _ := he
    _ ≤ (4*q*(m+1))*(d*(a*N)) :=
      Nat.mul_le_mul ((Nat.sub_le _ _).trans hm) (Nat.mul_le_mul_left _ hn)
    _ = _ := by ac_rfl

private theorem sample_budget {a d q N m E L : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hq : 0 < q)
    (hm : 4*q*m ≤ N) (he : E ≤ 4*d*a*q*N)
    (hl : (128*d*a*q^2)*L ≤ (128*d*a*q^2)*m + 3*E) : L*q ≤ N := by
  let k := 128*d*a*q^2
  have hk : 0 < k := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) ha) (Nat.pow_pos hq)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hk)
  calc
    4*k*(L*q) = 4*q*(k*L) := by ac_rfl
    _ ≤ 4*q*(k*m + 3*E) := Nat.mul_le_mul_left _ hl
    _ = k*(4*q*m) + 12*q*E := by ring
    _ ≤ k*N + 12*q*(4*d*a*q*N) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ he)
    _ = 176*(d*a*q^2*N) := by unfold k; ring
    _ ≤ 512*(d*a*q^2*N) := Nat.mul_le_mul_right _ (by decide)
    _ = 4*k*N := by unfold k; ring

/-- The static-cluster lemma used for all online arguments. No hypothesis
on the order in which the columns were revealed is needed. -/
theorem exists_static_clusters (row : R → C → Prop) [Fintype R]
    {a q : ℕ} (ha : 1 ≤ a) (ht : TraceBound row a) (hq : 2 ≤ q)
    {X : Finset C} (hX : 4*q ≤ X.card) :
    ∃ B : Finset C, B ⊆ X ∧
      StaticClusters row X (trace row B) (univ.image (trace row B)) a (128*(4*a)*a*q^2) q := by
  let n := X.card
  let m := n / (4*q)
  let d := 4*a
  let k := 128*d*a*q^2
  have hq' : 0 < 4*q := by omega
  have hm : 4*q*m ≤ X.card := Nat.mul_div_le _ _
  have hm' : X.card ≤ 4*q*(m+1) := (Nat.lt_mul_div_succ _ hq').le
  have hmn : m ≤ X.card := (Nat.le_mul_of_pos_left _ hq').trans hm
  obtain ⟨F,_,hinj,hcov⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := trace row X) (↑(univ : Finset R)) (univ.image (trace row X))
    (by rw [coe_image]; exact Set.surjOn_image _ _)
  have hc : F.card ≤ a*X.card := by
    rw [← card_image_iff.mpr hinj,hcov]
    exact ht X (card_pos.mp (by omega))
  obtain ⟨S,hS,hs,he⟩ := exists_projection row F X (d := d)
    (fun T _ => shattered_le_four_mul ha ht F T) hmn
  obtain ⟨B,hB,hSB,hl,hdiam⟩ := trim row F X hS hinj k
  rw [hs] at hl
  have hsize := sample_budget ha (show 0 < d by unfold d; omega) (by omega : 0 < q)
    hm (error_budget hc hm' he) hl
  have hpos : B.Nonempty := (card_pos.mp (show 0 < S.card by
    rw [hs]; exact Nat.div_pos hX hq')).mono hSB
  refine exists_saturated row ha ht hB hsize hpos ?_
  have cover (u : R) : ∃ v ∈ F, Agree row X u v := by
    have hu : trace row X u ∈ F.image (trace row X) := by
      rw [hcov]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨v,hv,heq⟩ := mem_image.mp hu
    exact ⟨v,hv,(agree_iff_trace row).mpr heq.symm⟩
  intro u v huv
  obtain ⟨u',hu',hu⟩ := cover u
  obtain ⟨v',hv',hv⟩ := cover v
  have hEq : disagree row X u v = disagree row X u' v' :=
    filter_congr fun x hx => by rw [hu x hx,hv x hx]
  rw [hEq]
  exact hdiam u' hu' v' hv' fun x hx =>
    (hu x (hB hx)).symm.trans ((huv x hx).trans (hv x (hB hx)))

end KiwiLean.R399
