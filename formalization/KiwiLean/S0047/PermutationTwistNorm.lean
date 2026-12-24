import KiwiLean.S0047.PartitionSums
import TauCeti.RepresentationTheory.Symmetric.Partitions
import Mathlib.GroupTheory.GroupAction.CardCommute

/-! A source-independent upper bound for the signed twist in a symmetric-group character sum.
A pair of equal squares gives an inverting conjugation; composing with a fixed inverting
conjugation gives a commuting pair. Thus the bound uses only n! and the partition count. -/
namespace KiwiLean.S0047
open Finset
noncomputable section

private abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

private theorem revExists {n : ℕ} (a : Sn n) : ∃ r : Sn n, r * a * r⁻¹ = a⁻¹ := by
  apply isConj_iff.mp
  apply Equiv.Perm.isConj_iff_cycleType_eq.mpr
  rw [Equiv.Perm.cycleType_inv]

private def rev {n : ℕ} (a : Sn n) : Sn n := (revExists a).choose

private abbrev fibre {n : ℕ} (h : Sn n) := {x : Sn n // x^2 = h}

private def pairsToComm {n : ℕ} (h : Sn n) (xy : fibre h × fibre h) :
    {p : Sn n × Sn n // Commute p.1 p.2} := by
  let x := xy.1.val
  let y := xy.2.val
  let a := x⁻¹*y
  let r := rev a
  refine ⟨(a,r⁻¹*x),?_⟩
  have hxy : y*y=x*x := by simpa [y,x,pow_two] using xy.2.property.trans xy.1.property.symm
  have hrev : r*a*r⁻¹=a⁻¹ := (revExists a).choose_spec
  have hx : x*a*x⁻¹=a⁻¹ := by
    change x*(x⁻¹*y)*x⁻¹=(x⁻¹*y)⁻¹
    calc
      _ = y⁻¹*(y*y)*x⁻¹ := by group
      _ = _ := by rw [hxy]; group
  change a*(r⁻¹*x)=(r⁻¹*x)*a
  calc
    _ = r⁻¹*(r*a*r⁻¹)*x := by group
    _ = r⁻¹*(x*a*x⁻¹)*x := by rw [hrev,hx]
    _ = _ := by group

private theorem pairsToComm_injective {n : ℕ} (h : Sn n) : Function.Injective (pairsToComm h) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  have ha := congrArg (fun w => (w : Sn n × Sn n).1) (congrArg Subtype.val he)
  have hc := congrArg (fun w => (w : Sn n × Sn n).2) (congrArg Subtype.val he)
  change x.val⁻¹*y.val=x'.val⁻¹*y'.val at ha
  change (rev (x.val⁻¹*y.val))⁻¹*x.val=(rev (x'.val⁻¹*y'.val))⁻¹*x'.val at hc
  rw [ha] at hc
  have hxx : x.val=x'.val := mul_left_cancel hc
  have hyy : y.val=y'.val := mul_left_cancel (hxx ▸ ha)
  exact Prod.ext (Subtype.ext hxx) (Subtype.ext hyy)

/-- Uniform number of occurrences of any one squared permutation in the twisted character sum. -/
def twistCap (n : ℕ) : ℕ := Nat.sqrt (n.factorial * (partitionRows n n).length)

theorem square_fibre_le_twistCap {n : ℕ} (h : Equiv.Perm (Fin n)) :
    Nat.card {x : Equiv.Perm (Fin n) // x^2 = h} ≤ twistCap n := by
  classical
  have hp : (partitionRows n n).length = Fintype.card (Nat.Partition n) := by
    simpa using (sum_partition_rows n (fun _ => (1:ℕ)))
  have he := Nat.card_le_card_of_injective (pairsToComm h) (pairsToComm_injective h)
  rw [Nat.card_prod,card_comm_eq_card_conjClasses_mul_card] at he
  have hc := Nat.card_congr (TauCeti.partitionEquivConjClasses n).symm
  change Nat.card (ConjClasses (Sn n)) = Nat.card (Nat.Partition n) at hc
  rw [hc,Nat.card_eq_fintype_card (α := Nat.Partition n),←hp] at he
  have hsn : Nat.card (Sn n) = n.factorial := by simp [Sn,Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [hsn,mul_comm (partitionRows n n).length] at he
  exact Nat.le_sqrt.mpr (by simpa only [fibre,sq] using he)

theorem twisted_sum_sq_le {n : ℕ} (f : Equiv.Perm (Fin n) → ℤ) :
    (∑ g, f (g^2)^2) ≤ (twistCap n : ℤ) * ∑ h, f h^2 := by
  classical
  let G := Equiv.Perm (Fin n)
  rw [Finset.mul_sum]
  calc
    _ = ∑ h : G, ∑ g ∈ univ.filter (fun g : G => g^2=h), f (g^2)^2 :=
      (Finset.sum_fiberwise_of_maps_to (fun g _ => mem_univ (g^2)) _).symm
    _ ≤ _ := by
      refine sum_le_sum fun h _ => ?_
      let s := univ.filter (fun g : G => g^2=h)
      have hd : s.card = Nat.card {g : G // g^2=h} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      calc
        _ = ∑ _g ∈ s, f h^2 := sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2]
        _ = (s.card:ℤ) * f h^2 := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast hd.trans_le (square_fibre_le_twistCap h)

#print axioms square_fibre_le_twistCap
#print axioms twisted_sum_sq_le
end
end KiwiLean.S0047
