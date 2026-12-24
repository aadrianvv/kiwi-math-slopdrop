import KiwiLean.R404.CutoffCoarseApprox

/-! # A frame of whole cells with mesh-independent labels -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def labels (M : ℕ) := (finite_boxAround 0 M).toFinset

def corner (r : ℕ) (j : Site) : Site := (j.1*(↑r+1),j.2*(↑r+1))

def sites (r : ℕ) (j : Site) :=
  (finite_boxAround (corner r j) r).toFinset.filter fun z => cell r z = j

def whole (M r : ℕ) := (labels M).biUnion (sites r)

theorem mem_sites (r : ℕ) (j z : Site) : z ∈ sites r j ↔ cell r z = j := by
  have eq : cell r (corner r j) = j := by
    have ne : (r:ℤ)+1 ≠ 0 := by omega
    simp [corner,cell,Int.mul_ediv_cancel _ ne]
  rw [sites,Finset.mem_filter,Set.Finite.mem_toFinset]
  exact and_iff_right_of_imp fun h => same_cell (h.trans eq.symm)

theorem mem_whole (M r : ℕ) (z : Site) : z ∈ whole M r ↔ cell r z ∈ labels M := by
  simp [whole,Finset.mem_biUnion,mem_sites]

theorem whole_count (M r : ℕ) : (whole M r).card ≤ (2*M+1)^2 * (2*r+1)^2 := by
  have card (j : Site) : (sites r j).card ≤ (2*r+1)^2 := by
    apply (Finset.card_filter_le _ _).trans
    rw [←Set.ncard_eq_toFinset_card _ (finite_boxAround (corner r j) r),ncard_boxAround]
  have count : (labels M).card = (2*M+1)^2 := by
    rw [labels,←Set.ncard_eq_toFinset_card _ (finite_boxAround 0 M),ncard_boxAround]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (s:=labels M) (fun j _ => card j)).trans_eq
    (by rw [Finset.sum_const,count,smul_eq_mul]))

theorem whole_covers (M r : ℕ) {z : Site} (bound : siteRadius z ≤ M*(r+1)) :
    z ∈ whole M r := by
  have part (x : ℤ) (h : x.natAbs ≤ M*(r+1)) : (x/((r:ℤ)+1)).natAbs ≤ M := by
    have pos : 0 < (r:ℤ)+1 := by omega
    have le : (x.natAbs:ℤ) ≤ (M:ℤ)*(↑r+1) := by exact_mod_cast h
    have up := Int.ediv_le_of_le_mul pos (Int.le_natAbs.trans le)
    have down : -(M:ℤ) ≤ x/((r:ℤ)+1) := (Int.le_ediv_iff_mul_le pos).mpr
      (by rw [neg_mul];omega)
    omega
  rw [mem_whole,labels,Set.Finite.mem_toFinset]
  simp only [boxAround,latticeDist,sub_zero,mem_ofPred]
  exact max_le (part _ ((le_max_left ..).trans bound)) (part _ ((le_max_right ..).trans bound))

def cover (L γ : ℝ) (i : ℕ) := whole ⌈L/γ⌉₊ ⌊γ*meshRadius i⌋₊

theorem cover_size {L γ : ℝ} (lp : 0 < L) (gp : 0 < γ) (g1 : γ ≤ 1) :
    ∀ᶠ i : ℕ in atTop, ((cover L γ i).card:ℝ) ≤
      ((2*L+3)*3)^2 * (meshRadius i)^2 := by
  filter_upwards [mesh_big.eventually (eventually_ge_atTop (1/γ))] with i big
  let R := meshRadius i
  have rp : 0 < R := mesh_pos i
  let M := ⌈L/γ⌉₊
  let r := ⌊γ*R⌋₊
  have high : (M:ℝ) ≤ L/γ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have low : 1 ≤ γ*R := by rw [mul_comm];exact (div_le_iff₀ gp).mp big
  have large : (2*(M:ℝ)+1)*γ ≤ 2*L+3 := by
    have h := mul_le_mul_of_nonneg_right high gp.le
    rw [add_mul,div_mul_cancel₀ _ gp.ne'] at h
    linarith
  have small : 2*(r:ℝ)+1 ≤ 3*(γ*R) := by
    have sr : (r:ℝ) ≤ γ*R := Nat.floor_le (by positivity)
    linarith only [low,sr]
  calc
    _ ≤ (2*(M:ℝ)+1)^2*(2*(r:ℝ)+1)^2 := by exact_mod_cast whole_count M r
    _ = ((2*(M:ℝ)+1)*(2*(r:ℝ)+1))^2 := (mul_pow ..).symm
    _ ≤ ((2*(M:ℝ)+1)*(3*(γ*R)))^2 := by gcongr
    _ = ((2*(M:ℝ)+1)*γ*(3*R))^2 := by ring
    _ ≤ ((2*L+3)*(3*R))^2 := by gcongr
    _ = ((2*L+3)*3)^2 * R^2 := by ring

#print axioms cover_size
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
