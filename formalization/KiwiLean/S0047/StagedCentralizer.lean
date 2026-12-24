import KiwiLean.S0047.IdentityCut

/-! Read no further character values: exact centralizer denominators on a second small shell
improve the weight bound on the uninspected source. -/
namespace KiwiLean.S0047
open Finset OAI.Saxl
noncomputable section

def stagedCap (n K L : ℕ) : ℕ := max (centralizerAfter n L)
  ((movedCut n L \ movedCut n K).sup (centralizerDen n))

theorem weight_staged {n K L : ℕ} {u : Multiset ℕ} (h : u ∈ reducedCycleTypes n \ movedCut n K) :
    n.factorial ≤ classSize n u * stagedCap n K L := by
  obtain ⟨hs,hk⟩ := mem_sdiff.mp h
  by_cases hl : u ∈ movedCut n L
  · rw [←weight_mul_centralizerDen hs]
    exact Nat.mul_le_mul_left _ ((le_sup (s:=movedCut n L \ movedCut n K)
      (f:=centralizerDen n) (mem_sdiff.mpr ⟨hl,hk⟩)).trans (le_max_right _ _))
  · exact (weight_lower_after (mem_sdiff.mpr ⟨hs,hl⟩)).trans (Nat.mul_le_mul_left _ (le_max_left _ _))

def stagedEnergy (n K L : ℕ) (p : Bool) (x : Multiset ℕ → ℤ) : ℤ :=
  energy (movedCut n K) (classSize n) (twiceSignedRow p x) +
  2 * ((stagedCap n K L : ℤ) * (n.factorial-energy (movedCut n K) (classSize n) x) + (twistCap n:ℤ)*n.factorial)

private theorem stagedEnergy_congr {n K L : ℕ} (p : Bool) {x z : Multiset ℕ → ℤ}
    (h : ∀ u ∈ movedCut n K, x u=z u) : stagedEnergy n K L p x=stagedEnergy n K L p z := by
  have he : energy (movedCut n K) (classSize n) x = energy (movedCut n K) (classSize n) z :=
    sum_congr rfl fun u hu => by rw [h u hu]
  have hs : energy (movedCut n K) (classSize n) (twiceSignedRow p x) =
      energy (movedCut n K) (classSize n) (twiceSignedRow p z) :=
    sum_congr rfl fun u hu => by simp only [twiceSignedRow,h _ hu,h _ (square_mem_movedCut hu)]
  simp only [stagedEnergy,he,hs]

theorem signedMultiplicity_of_staged_floor {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (p : Bool) (K L : ℕ) (x y z : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType:ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType:ℂ) = (spechtRep t).character g)
    (hz : ∀ u ∈ movedCut n K, x u=z u) (U d : ℤ)
    (hU : stagedEnergy n K L p z=U) (hu : 0 ≤ U) (hp : 0 < twiceSignedRow p z 0)
    (hd : 0 < d) (hdim : d ≤ y 0)
    (hg : (U-(twiceSignedRow p z 0)^2)*n.factorial < U*d^2) : 0 < signedMultiplicity a t p := by
  let _ := specht_irreducible a
  let _ := specht_irreducible t
  have em : movedCut n K ⊆ reducedCycleTypes n := fun u hw => ((mem_movedCut _).mp hw).1
  have ex := irreducible_integer_energy (spechtRep a) x (fun u c => by
    simpa only [cycleRep_realizes c] using hx (cycleRep n u))
  have ey := irreducible_integer_energy (spechtRep t) y (fun u c => by
    simpa only [cycleRep_realizes c] using hy (cycleRep n u))
  have b := signed_source_tail_upper x ex p (movedCut n K) em (stagedCap n K L) (by
    intro u c;exact_mod_cast weight_staged c)
  have bc : energy (reducedCycleTypes n) (classSize n) (twiceSignedRow p x) ≤ U := by
    rw [←hU,←stagedEnergy_congr p hz];unfold stagedEnergy;omega
  have he : (0 : Multiset ℕ) ∈ movedCut n K := by simp [mem_movedCut,mem_reducedCycleTypes_iff]
  have hz0 : twiceSignedRow p x 0 = twiceSignedRow p z 0 := by simp [twiceSignedRow,hz 0 he]
  have yb : (y 0)^2 ≤ (n.factorial:ℤ) := by
    rw [←ey];simpa only [energy,classSize_empty,Nat.cast_one,one_mul] using
      (single_le_sum (s:=reducedCycleTypes n) (f:=fun i => (classSize n i:ℤ)*(y i)^2)
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (em he))
  apply signedMultiplicity_pos_of_class_certificate a t p x y hx hy {0} (singleton_subset_iff.mpr (em he))
  · simpa only [correlation,sum_singleton,classSize_empty,Nat.cast_one,one_mul,hz0] using mul_pos hp (hd.trans_le hdim)
  · simp only [energy,correlation,sum_singleton,classSize_empty,Nat.cast_one,one_mul,hz0]
    have hb := mul_le_mul_of_nonneg_right (sub_le_sub_right bc ((twiceSignedRow p z 0)^2)) (sub_nonneg.mpr yb)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdim 2) hu
    exact hb.trans_lt (by nlinarith only [hg,hh])
#print axioms signedMultiplicity_of_staged_floor
end
end KiwiLean.S0047
