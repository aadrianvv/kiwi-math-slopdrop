import KiwiLean.R418.LabelledPartitionCount
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin

/-! Weighted enumeration for the labelled EGF. We sum over actual maps
from a set of n original positions to k slots. Their fibre factorials
cancel against the total n!, uniformly in unequal sizes and including
zero-sized slots. All rearrangements are Tonelli on nonnegative terms. -/
namespace KiwiLean.R418
open Finset
open scoped NNReal ENNReal

lemma occupancy_sizes_sum {n k : ℕ} (f : Fin n→Fin k) : ∑ i,occupancyFiberSize f i=n := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,occupancyFiberSize] using (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

abbrev PackedAssignments (k : ℕ) := (n : ℕ) × (Fin n → Fin k)
abbrev WeightedShapes (k : ℕ) := (L : Fin k→ℕ) × OccupancyShapes (∑ i,L i) L

def unpack {k : ℕ} (w : WeightedShapes k) : PackedAssignments k := ⟨∑ i,w.1 i,w.2.val⟩

noncomputable def unpackEquiv (k : ℕ) : WeightedShapes k ≃ PackedAssignments k := by
  apply Equiv.ofBijective unpack
  constructor
  · rintro ⟨L,p⟩ ⟨M,q⟩ h
    have deg (L : Fin k→ℕ) (p : OccupancyShapes (∑ i,L i) L) : occupancyFiberSize (unpack (k:=k) ⟨L,p⟩).2=L := funext p.property
    obtain rfl : L=M := (deg L p).symm.trans ((congrArg (fun w : PackedAssignments k=>occupancyFiberSize w.2) h).trans (deg M q))
    exact congrArg (Sigma.mk L) (Subtype.ext (sigma_mk_injective h))
  · rintro ⟨n,f⟩
    obtain ⟨L,hL⟩ : ∃ L : Fin k→ℕ, occupancyFiberSize f=L := ⟨_,rfl⟩
    have len : (∑ i,L i)=n := hL ▸ occupancy_sizes_sum f
    subst n
    exact ⟨⟨L,⟨f,congrFun hL⟩⟩,rfl⟩

/-- The nonnegative product formula on all finite labelled size lists. -/
lemma tsum_fin_words (b : ℕ→ℝ≥0∞) (k : ℕ) : (∑' t : Fin k→ℕ, ∏ i,b (t i))=(∑'j,b j)^k := by
  induction k with
  | zero => simp [tsum_fintype]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1)=>ℕ)
    rw [←e.tsum_eq (fun t => ∏ i,b (t i)),ENNReal.tsum_prod']
    simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

noncomputable def packedMass (b : ℕ→ℝ≥0) {k : ℕ} (w : PackedAssignments k) : ℝ≥0 :=
  (∏ i,((occupancyFiberSize w.2 i).factorial : ℝ≥0)*b (occupancyFiberSize w.2 i))/(w.1.factorial:ℝ≥0)

/-- This is the only combinatorial estimate needed when summing the
normalized labelled coefficient bounds over n. No extra k! is lost. -/
theorem packed_mass_upper (b : ℕ→ℝ≥0) (k : ℕ) :
    (∑' w : PackedAssignments k,(packedMass b w:ℝ≥0∞)) ≤ (∑' j,(b j:ℝ≥0∞))^k := by
  classical
  rw [← (unpackEquiv k).tsum_eq (fun w=>(packedMass b w:ℝ≥0∞)),ENNReal.tsum_sigma',←tsum_fin_words]
  apply ENNReal.tsum_le_tsum
  intro L
  let N := ∑ i,L i
  let S := OccupancyShapes N L
  let : Finite S := by dsimp only [S,OccupancyShapes]; infer_instance
  let : Fintype S := Fintype.ofFinite _
  let W : ℝ≥0 := (∏ i,(Nat.factorial (L i):ℝ≥0)*b (L i))/(N.factorial:ℝ≥0)
  have eval (p : S) : packedMass b (unpackEquiv k ⟨L,p⟩)=W := by
    change (∏ i,((occupancyFiberSize p.val i).factorial:ℝ≥0)*b (occupancyFiberSize p.val i))/(N.factorial:ℝ≥0)=W
    have sz : occupancyFiberSize p.val=L := funext p.property
    rw [sz]
  have aux : (Nat.card S:ℝ≥0)*W ≤ ∏ i,b (L i) := by
    have hpos : (0:ℝ≥0)<N.factorial := by exact_mod_cast N.factorial_pos
    have fac : (Nat.card S : ℝ≥0)*(∏i,(L i).factorial : ℕ)≤N.factorial := by exact_mod_cast OccupancyShapes.card_mul_fiber_factorials_le N L rfl
    dsimp only [W]; rw [←mul_div_assoc,Finset.prod_mul_distrib]
    apply (div_le_iff₀ hpos).mpr
    rw [←mul_assoc,mul_comm (∏i,b (L i))]
    exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_prod] using fac) (by positivity)
  simp_rw [eval]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.card_eq_fintype_card,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.ofNNReal_finsetProd] using (ENNReal.coe_le_coe.mpr aux)

#print axioms packed_mass_upper
end KiwiLean.R418
