import KiwiLean.S0047.PermutationTwistNorm
import KiwiLean.S0047.SpechtCertificate

/-! A compressed upper bound for the uninspected source classes. Beyond a short class prefix,
only a lower bound for the class sizes is needed; neither signed character need be evaluated
there. The untwisted source uses its Parseval energy; the twist uses its square-fibre norm. -/
namespace KiwiLean.S0047
open Finset OAI.Saxl
noncomputable section

private theorem energy_sdiff {ι : Type*} [DecidableEq ι] {s cut : Finset ι}
    (hc : cut ⊆ s) (w : ι → ℕ) (x : ι → ℤ) :
    energy (s\cut) w x = energy s w x-energy cut w x := eq_sub_of_add_eq (sum_sdiff hc)

private theorem energy_mono {ι : Type*} {s t : Finset ι} (h : s ⊆ t) (w : ι → ℕ) (x : ι → ℤ) :
    energy s w x ≤ energy t w x :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => by positivity)

theorem signed_energy_on_cut_compl {ι : Type*} (T : Finset ι) (w : ι → ℕ) (x t : ι → ℤ)
    (positive : Bool) (Z : ℤ) (hz : ∀ i ∈ T, (x i)^2 ≤ Z) :
    energy T w (fun i => (x i)^2 + (if positive then 1 else -1) * t i) ≤
      2 * (Z * energy T w x + energy T w t) := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ha : ((x i)^2 + (if positive then (1:ℤ) else -1) * t i)^2 ≤
      2 * (((x i)^2)^2 + (t i)^2) := by
    cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;>
      nlinarith [sq_nonneg ((x i)^2 - t i), sq_nonneg ((x i)^2 + t i)]
  have hb := mul_le_mul_of_nonneg_left (hz i hi) (sq_nonneg (x i))
  have hc : 2 * (((x i)^2)^2 + (t i)^2) ≤ 2*(Z * (x i)^2 + (t i)^2) := by nlinarith
  exact (mul_le_mul_of_nonneg_left (ha.trans hc) (Nat.cast_nonneg (w i))).trans_eq (by ring)

private theorem squareWeight_energy {n : ℕ} (x : Multiset ℕ → ℤ) :
    energy (reducedCycleTypes n) (classSize n) (fun u => x (u.bind (reducedPowerPiece 2))) ≤
      (twistCap n : ℤ) * energy (reducedCycleTypes n) (classSize n) x := by
  have eqE (y : Multiset ℕ → ℤ) :
      ∑ g : Equiv.Perm (Fin n), (y g.cycleType)^2 = energy (reducedCycleTypes n) (classSize n) y := by
    rw [sum_by_cycleType _ (fun g h hg => by rw [Equiv.Perm.isConj_iff_cycleType_eq.mp hg])]
    exact Finset.sum_congr rfl fun u hu => by rw [cycleRep_realizes hu,nsmul_eq_mul]
  have h := twisted_sum_sq_le (fun g : Equiv.Perm (Fin n) => x g.cycleType)
  rw [eqE] at h
  simp_rw [reducedCycleType_sq] at h
  exact (eqE (fun u => x (u.bind (reducedPowerPiece 2)))) ▸ h

/-- If all unread classes have weight at least n!/Z, their total signed-source squared norm is
controlled by two integers and the inspected ordinary source entries. No full-source table. -/
theorem signed_source_tail_upper {n : ℕ} (x : Multiset ℕ → ℤ)
    (hx : energy (reducedCycleTypes n) (classSize n) x = n.factorial)
    (positive : Bool) (cut : Finset (Multiset ℕ)) (hc : cut ⊆ reducedCycleTypes n)
    (Z : ℤ) (hZ : ∀ u ∈ reducedCycleTypes n \ cut, (n.factorial:ℤ) ≤ classSize n u * Z) :
    energy (reducedCycleTypes n) (classSize n) (twiceSignedRow positive x) -
      energy cut (classSize n) (twiceSignedRow positive x) ≤
    2 * (Z * (n.factorial - energy cut (classSize n) x) + (twistCap n:ℤ)*n.factorial) := by
  let s := reducedCycleTypes n
  let w := classSize n
  let t := fun u : Multiset ℕ => x (u.bind (reducedPowerPiece 2))
  have hc' : cut ⊆ s := hc
  have hpos : (0:ℤ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hz (u : Multiset ℕ) (hu : u ∈ s\cut) : (x u)^2 ≤ Z := by
    have hu' := (mem_sdiff.mp hu).1
    have hx' : (w u : ℤ)*(x u)^2 ≤ n.factorial := by
      rw [←hx]
      exact single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (x i))) hu'
    have hcut : (n.factorial:ℤ) ≤ w u * Z := hZ u hu
    have hw : w u ≠ 0 := by intro hw; simp [hw] at hcut; omega
    exact le_of_mul_le_mul_left (hx'.trans hcut) (by exact_mod_cast Nat.pos_of_ne_zero hw)
  have he := signed_energy_on_cut_compl (s\cut) w x t positive Z hz
  have ht := (energy_mono (s := s\cut) (t := s) sdiff_subset w t).trans (squareWeight_energy x)
  rw [energy_sdiff hc'] at he
  rw [energy_sdiff hc' w x] at he
  rw [show energy s w x = n.factorial from hx] at he ht
  exact he.trans (by gcongr)
#print axioms signed_source_tail_upper
end
end KiwiLean.S0047
