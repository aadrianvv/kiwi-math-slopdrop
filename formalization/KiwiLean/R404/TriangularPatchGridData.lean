import KiwiLean.R404.TriangularVolumeKernel
import Mathlib.Data.Int.Interval

/-! R404 §8, (17): a literal lattice cover by one anchored box and
O(k) remote patches, with a k-independent number of patches per
reservoir box. All roundings are integer Euclidean division. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

def reservoirPatchStep (l : ℕ) : ℕ := l/100

theorem reservoirPatchStep_pos {l : ℕ} (hl : 100 ≤ l) : 0 < reservoirPatchStep l := by
  unfold reservoirPatchStep
  omega

theorem reservoirPatchStep_comparison {l : ℕ} (hl : 100 ≤ l) :
    100 * reservoirPatchStep l ≤ l ∧ l ≤ 200 * reservoirPatchStep l := by
  unfold reservoirPatchStep
  omega

def patchIndex (t : ℕ) (x : Site) : Site := (x.1/(t:ℤ),x.2/(t:ℤ))
def patchCenter (t : ℕ) (j : Site) : Site := ((t:ℤ)*j.1,(t:ℤ)*j.2)

private theorem div_tile_error (a : ℤ) {t : ℕ} (ht : 0 < t) :
    (a-(t:ℤ)*(a/(t:ℤ))).natAbs ≤ t := by
  have ht' : 0 < (t:ℤ) := by exact_mod_cast ht
  have he : a-(t:ℤ)*(a/(t:ℤ)) = a%(t:ℤ) := by
    linarith only [Int.mul_ediv_add_emod a (t:ℤ)]
  rw [he]
  have h₀ := Int.emod_nonneg a ht'.ne'
  have hu := Int.emod_lt_of_pos a ht'
  omega

theorem mem_box_patchCenter {t : ℕ} (ht : 0 < t) (x : Site) :
    x ∈ boxAround (patchCenter t (patchIndex t x)) t := by
  change max (x.1-(t:ℤ)*(x.1/(t:ℤ))).natAbs (x.2-(t:ℤ)*(x.2/(t:ℤ))).natAbs ≤ t
  exact max_le (div_tile_error x.1 ht) (div_tile_error x.2 ht)

theorem latticeDist_patchCenter (t : ℕ) (i j : Site) :
    latticeDist (patchCenter t i) (patchCenter t j) = t*latticeDist i j := by
  change max ((t:ℤ)*j.1-(t:ℤ)*i.1).natAbs ((t:ℤ)*j.2-(t:ℤ)*i.2).natAbs =
    t * max (j.1-i.1).natAbs (j.2-i.2).natAbs
  rw [← Int.mul_sub,← Int.mul_sub,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,mul_max]

def reservoirShieldRectangle (k l : ℕ) : Set Site :=
  {z | -(6*(l:ℤ)) ≤ z.1 ∧ z.1 ≤ (8*(k:ℤ)+6)*(l:ℤ) ∧
    -(6*(l:ℤ)) ≤ z.2 ∧ z.2 ≤ 6*(l:ℤ)}

def allReservoirPatchIndices (k : ℕ) : Finset Site :=
  (Finset.Icc (-1200:ℤ) (1600*(k:ℤ)+1200)).product (Finset.Icc (-1200:ℤ) 1200)

def remoteReservoirPatchIndices (k l : ℕ) : Finset Site :=
  (allReservoirPatchIndices k).filter fun j =>
    3*reservoirPatchStep l < latticeDist 0 (patchCenter (reservoirPatchStep l) j)

theorem allReservoirPatchIndices_card (k : ℕ) :
    (allReservoirPatchIndices k).card ≤ 10000000*(k+1) := by
  have h1 : (-1200:ℤ) ≤ 1600*(k:ℤ)+1200+1 := by linarith [Int.natCast_nonneg k]
  have h2 : (-1200:ℤ) ≤ 1200+1 := by norm_num
  have H : ((allReservoirPatchIndices k).card:ℤ) =
      (1600*(k:ℤ)+2401)*2401 := by
    change ((Finset.Icc (-1200:ℤ) (1600*(k:ℤ)+1200) ×ˢ Finset.Icc (-1200:ℤ) 1200).card:ℤ) = _
    rw [Finset.card_product,Nat.cast_mul,
      Int.card_Icc_of_le _ _ h1,Int.card_Icc_of_le _ _ h2]
    ring
  exact_mod_cast (show ((allReservoirPatchIndices k).card:ℤ) ≤ 10000000*((k:ℤ)+1) by
    rw [H]
    linarith [Int.natCast_nonneg k])

theorem remoteReservoirPatchIndices_card (k l : ℕ) :
    (remoteReservoirPatchIndices k l).card ≤ 10000000*(k+1) :=
  (Finset.card_filter_le _ _).trans (allReservoirPatchIndices_card k)

theorem mem_all_reservoir_indices_iff (k : ℕ) (j : Site) :
    j∈allReservoirPatchIndices k ↔ (-1200≤j.1 ∧ j.1≤1600*(k:ℤ)+1200) ∧
      (-1200≤j.2 ∧ j.2≤1200) := by
  change j∈(Finset.Icc (-1200:ℤ) (1600*(k:ℤ)+1200) ×ˢ Finset.Icc (-1200:ℤ) 1200 : Finset Site) ↔ _
  simp only [Finset.mem_product,Finset.mem_Icc]

theorem mem_remote_reservoir_indices_iff (k l : ℕ) (j : Site) :
    j∈remoteReservoirPatchIndices k l ↔ j∈allReservoirPatchIndices k ∧
      3*reservoirPatchStep l < latticeDist 0 (patchCenter (reservoirPatchStep l) j) := by
  simp only [remoteReservoirPatchIndices,Finset.mem_filter]

end KiwiLean.R404.Triangular
