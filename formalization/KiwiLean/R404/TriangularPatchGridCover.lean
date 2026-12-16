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

private theorem patchIndex_mem_all {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) :
    patchIndex (reservoirPatchStep l) x ∈ allReservoirPatchIndices k := by
  let t := reservoirPatchStep l
  have ht : 0 < (t:ℤ) := by exact_mod_cast reservoirPatchStep_pos hl
  have H : (l:ℤ) ≤ 200*(t:ℤ) := by exact_mod_cast (reservoirPatchStep_comparison hl).2
  obtain ⟨hlx,hux,hly,huy⟩ := hx
  have h8 : 0 ≤ 8*(k:ℤ)+6 := by positivity
  have X : x.1 ≤ (1600*(k:ℤ)+1200)*(t:ℤ) :=
    hux.trans ((mul_le_mul_of_nonneg_left H h8).trans_eq (by ring))
  have Y : x.2 ≤ 1200*(t:ℤ) := by linarith only [huy,H]
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_Icc.mpr
    change (-1200:ℤ) ≤ x.1/(t:ℤ) ∧ x.1/(t:ℤ) ≤ 1600*(k:ℤ)+1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hlx,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [X,ht])⟩
  · apply Finset.mem_Icc.mpr
    change (-1200:ℤ) ≤ x.2/(t:ℤ) ∧ x.2/(t:ℤ) ≤ 1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hly,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [Y,ht])⟩

theorem remoteReservoirPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10)) :
    ∃ j ∈ remoteReservoirPatchIndices k l,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  let t := reservoirPatchStep l
  let j := patchIndex t x
  have hu : x ∈ boxAround (patchCenter t j) t := mem_box_patchCenter (reservoirPatchStep_pos hl) x
  refine ⟨j,Finset.mem_filter.mpr ⟨patchIndex_mem_all hl hx,?_⟩,hu⟩
  change 3*t < latticeDist 0 (patchCenter t j)
  by_contra! h
  have H := (latticeDist_triangle 0 (patchCenter t j) x).trans
    (Nat.add_le_add h (show latticeDist (patchCenter t j) x ≤ t from hu))
  have ht : 100*t ≤ l := (reservoirPatchStep_comparison hl).1
  apply hFar
  change latticeDist 0 x ≤ l/10
  omega

def reservoirBoxPatchIndices (k l : ℕ) (w : Site) : Finset Site :=
  (remoteReservoirPatchIndices k l).filter fun j =>
    latticeDist w (patchCenter (reservoirPatchStep l) j) ≤ l+reservoirPatchStep l

theorem reservoirBoxPatchIndices_card {k l : ℕ} (hl : 100 ≤ l) (w : Site) :
    (reservoirBoxPatchIndices k l w).card ≤ 405^2 := by
  let t := reservoirPatchStep l
  let j₀ := patchIndex t w
  have ht : 0 < t := reservoirPatchStep_pos hl
  have ht' : l ≤ 200*t := (reservoirPatchStep_comparison hl).2
  have h0 : latticeDist (patchCenter t j₀) w ≤ t := mem_box_patchCenter ht w
  have hsub : reservoirBoxPatchIndices k l w ⊆ (finite_boxAround j₀ 202).toFinset := by
    intro j hj
    have hj' : latticeDist w (patchCenter t j) ≤ l+t := (Finset.mem_filter.mp hj).2
    have H := (latticeDist_triangle (patchCenter t j₀) w (patchCenter t j)).trans
      (Nat.add_le_add h0 hj')
    rw [latticeDist_patchCenter] at H
    have H' : t*latticeDist j₀ j ≤ t*202 := by omega
    exact (finite_boxAround j₀ 202).mem_toFinset.mpr (Nat.le_of_mul_le_mul_left H' ht)
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [← Set.ncard_eq_toFinset_card _ (finite_boxAround j₀ 202),ncard_boxAround]

theorem reservoirBoxPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x w : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10))
    (hw : x ∈ boxAround w l) :
    ∃ j ∈ reservoirBoxPatchIndices k l w,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  obtain ⟨j,hj,hCover⟩ := remoteReservoirPatch_cover hl hx hFar
  refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hCover⟩
  exact (latticeDist_triangle w x (patchCenter (reservoirPatchStep l) j)).trans
    (Nat.add_le_add hw (by rw [latticeDist_comm]; exact hCover))

theorem remotePatch_separated_zeroArm {k l L : ℕ} {j : Site}
    (hL : L ≤ reservoirPatchStep l) (hj : j ∈ remoteReservoirPatchIndices k l) :
    L+2*reservoirPatchStep l < latticeDist 0 (patchCenter (reservoirPatchStep l) j) :=
  (Nat.add_le_add_right hL _).trans_lt (by
    have H := (Finset.mem_filter.mp hj).2
    omega)

#print axioms remoteReservoirPatch_cover
#print axioms reservoirBoxPatchIndices_card
#print axioms reservoirBoxPatch_cover

end KiwiLean.R404.Triangular

