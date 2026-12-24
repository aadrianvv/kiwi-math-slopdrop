import KiwiLean.R418.OccupancySeries
import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! Final labelled amplification in §7: an actual component projection,
local finite-exterior palettes, and an entire quotient orbit EGF give
convergence for the original tuple orbit EGF at every common local
radius. This is not a hypothesis on growth or a presumed coefficient
inequality for the original group. -/
namespace KiwiLean.R418
open Filter Finset
open scoped NNReal ENNReal Topology
variable {α β : Type*}

theorem assembled_labelled_series (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G →* Equiv.Perm β)
    (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (quotFin : ∀ k : ℕ, Finite (TupleOrbits ρ.range β k))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    (entire : ∀ r : ℝ≥0, Summable (fun k : ℕ => tupleOrbitSeq ρ.range β k*r^k))
    (z : ℝ≥0) (localSum : Summable (fun j : ℕ => (u j:ℝ≥0)*z^j/(j.factorial:ℝ≥0))) :
    Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n) := by
  classical
  let : ∀n,Finite (TupleOrbits G α n) := oligo
  let : ∀k,Finite (TupleOrbits ρ.range β k) := quotFin
  let b (j : ℕ) : ℝ≥0 := (u j:ℝ≥0)*z^j/j.factorial
  let E (n k : ℕ) : ℝ≥0 := (Nat.card (OccupancyStratum G π n k):ℝ≥0)*z^n/n.factorial
  let Q := tupleOrbitSeq ρ.range β
  have pf (n : ℕ) : (0:ℝ≥0)<n.factorial := by exact_mod_cast n.factorial_pos
  have localTerm (j : ℕ) : (j.factorial:ℝ≥0)*b j=(u j:ℝ≥0)*z^j := by
    dsimp only [b]; field_simp [(pf j).ne']
  have mass {n k : ℕ} (f : Fin n→Fin k) : packedMass b ⟨n,f⟩=(∏i,(u (occupancyFiberSize f i):ℝ≥0))*z^n/n.factorial := by
    dsimp only [packedMass]
    simp_rw [localTerm]
    rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,occupancy_sizes_sum]
  have coarse (n k : ℕ) : E n k ≤ Q k * ∑ f : Fin n→Fin k,packedMass b ⟨n,f⟩ := by
    have natB := labelled_partition_count G π ρ commute u palette n k
    let a : ℝ≥0 := Nat.card (OccupancyStratum G π n k)
    let q : ℝ≥0 := Nat.card (TupleOrbits ρ.range β k)
    let w : ℝ≥0 := ∑ f : Fin n→Fin k, ∏ i,(u (occupancyFiberSize f i):ℝ≥0)
    have bound : a*(k.factorial:ℝ≥0)≤q*w := by dsimp only [a,q,w]; exact_mod_cast natB
    simp_rw [mass]
    rw [←sum_div,←sum_mul]
    change a*z^n/n.factorial≤(q/k.factorial)*(w*z^n/n.factorial)
    have rw' : (q/k.factorial)*(w*z^n/n.factorial) = (q*w/k.factorial)*z^n/n.factorial := by ring
    rw [rw']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_div_iff₀ (pf k)).mpr bound) (by positivity)) (by positivity)
  have total (n : ℕ) : tupleOrbitSeq G α n*z^n=∑j : Fin (n+1),E n j.val := by
    dsimp only [E,tupleOrbitSeq]
    rw [←sum_div,←sum_mul,←Nat.cast_sum,←tuple_orbits_sum_strata G π n]
    ring
  have outer (n : ℕ) : ((tupleOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞) ≤ ∑' k : ℕ, (Q k:ℝ≥0∞) * ∑' f : Fin n→Fin k,(packedMass b ⟨n,f⟩:ℝ≥0∞) := by
    rw [total,ENNReal.ofNNReal_finsetSum]
    calc (∑j : Fin (n+1),(E n j.val:ℝ≥0∞)) ≤ ∑' k : ℕ,(E n k:ℝ≥0∞) := by
           simpa only [tsum_fintype] using (ENNReal.tsum_comp_le_tsum_of_injective (Fin.val_injective (n:=n+1)) (fun k=>(E n k : ℝ≥0∞)))
         _ ≤ _ := ENNReal.tsum_le_tsum (fun k=>by
             simpa only [tsum_fintype,ENNReal.coe_mul,ENNReal.ofNNReal_finsetSum] using ENNReal.coe_le_coe.mpr (coarse n k))
  have bound : (∑' n : ℕ,((tupleOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞)) ≤ ∑' k : ℕ,(Q k:ℝ≥0∞)*(∑'j,(b j:ℝ≥0∞))^k := by
    refine (ENNReal.tsum_le_tsum outer).trans ?_
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (by rw [←ENNReal.tsum_sigma]; exact packed_mass_upper b k) _
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  apply ne_top_of_le_ne_top _ bound
  rw [←ENNReal.coe_tsum localSum]
  simpa only [ENNReal.coe_pow,ENNReal.coe_mul] using ENNReal.tsum_coe_ne_top_iff_summable.mpr (entire (∑'j,b j))

#print axioms assembled_labelled_series
end KiwiLean.R418
