module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerChartLattice
public import KiwiLean.SpeyerP2aFullSupport.SpeyerGreedyExchange

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def bitVec {E : Type*} (B : Set E) (i : E) : ℤ := if i ∈ B then 1 else 0

theorem cutSum_bitVec (s : FinOrder (n+1)) (B : Set (Fin (n+1))) (k : ℕ) :
    cutSum s (bitVec B) k = zCard (B ∩ orderPrefixSet s k) := by
  let A := (cutIndices n k).filter (fun i => s i ∈ B)
  have he : (A.map s.toEmbedding : Set (Fin (n+1))) = B ∩ orderPrefixSet s k := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (show x ∈ A.map s.toEmbedding from hx)
      have hh := Finset.mem_filter.mp hi
      refine ⟨hh.2,?_⟩
      change atPos s (s i) < k
      simpa only [atPos,Equiv.symm_apply_apply] using (Finset.mem_filter.mp hh.1).2
    · rintro ⟨hx,hp⟩
      refine Finset.mem_map.mpr ⟨s.symm x,?_ ,s.apply_symm_apply x⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
        by simpa only [Equiv.apply_symm_apply] using hx⟩
  rw [← he]
  unfold cutSum bitVec zCard
  rw [← Finset.sum_filter]
  change ∑ _ ∈ A, (1 : ℤ) = ((((A.map s.toEmbedding : Set (Fin (n+1))).encard).toNat : ℕ) : ℤ)
  rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_map]
  simp

theorem sum_bitVec (B : Set (Fin (n+1))) : ∑ i, bitVec B i = zCard B := by
  rw [← cutSum_full (Equiv.refl _),cutSum_bitVec]
  have h : orderPrefixSet (Equiv.refl (Fin (n+1))) (n+1) = univ := by
    ext i
    exact ⟨fun _ => trivial,fun _ => i.isLt⟩
  rw [h,inter_univ]

noncomputable def basisDiff (M : Matroid (Fin (n+1))) {B B' : Set (Fin (n+1))}
    (hB : M.IsBase B) (hB' : M.IsBase B') : ZeroSumVec n ℤ :=
  ⟨bitVec B' - bitVec B, by
    change ∑ i, (bitVec B' i-bitVec B i) = 0
    rw [Finset.sum_sub_distrib,sum_bitVec,sum_bitVec,
      (zRank_special_base_iff.mp hB).2.2,(zRank_special_base_iff.mp hB').2.2,sub_self]⟩

noncomputable def basisRays (M : Matroid (Fin (n+1))) {B : Set (Fin (n+1))}
    (hB : M.IsBase B) : Set (RealZeroSum n) :=
  {v | ∃ (B' : Set (Fin (n+1))) (hB' : M.IsBase B'), v = intRealEmbed n (basisDiff M hB hB')}

theorem basisDiff_swap (M : Matroid (Fin (n+1))) {B : Set (Fin (n+1))} (hB : M.IsBase B)
    {i j : Fin (n+1)} (hi : i ∈ B) (hj : j ∉ B)
    (hB' : M.IsBase (insert j (B \ {i}))) :
    basisDiff M hB hB' = rootVector i j := by
  apply Subtype.ext
  funext k
  change bitVec (insert j (B \ {i})) k - bitVec B k = Pi.single (M:=fun _ : Fin (n+1) => ℤ) j 1 k -
    Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k
  have hn : i≠j := fun h => hj (h ▸ hi)
  by_cases hk : k=i
  · subst k
    simp [bitVec,hi,hn]
  by_cases hk' : k=j
  · subst k
    simp [bitVec,hj,hn,eq_comm]
  · simp [bitVec,hk,hk']

theorem root_mem_basisRays_of_exchange (M : Matroid (Fin (n+1))) {B : Set (Fin (n+1))}
    (hB : M.IsBase B) {i j : Fin (n+1)} (hi : i∈B) (hj : j∉B)
    (h : M.IsBase (insert j (B \ {i}))) :
    (rootVector i j : RealZeroSum n) ∈ basisRays M hB := by
  exact ⟨_,h,by rw [basisDiff_swap M hB hi hj h,intRealEmbed_root]⟩

theorem prefixCoord_basisDiff (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    {B B' : Set (Fin (n+1))} (hB : M.IsBase B) (hB' : M.IsBase B') (i : Fin n) :
    prefixCoord s (basisDiff M hB hB') i =
      zCard (B ∩ orderPrefixSet s (i.val+1)) - zCard (B' ∩ orderPrefixSet s (i.val+1)) := by
  change -(∑ j ∈ cutIndices n (i.val+1), (bitVec B' (s j) - bitVec B (s j))) = _
  rw [Finset.sum_sub_distrib,neg_sub]
  exact congrArg₂ (· - ·) (cutSum_bitVec s B _) (cutSum_bitVec s B' _)

theorem greedy_basisRays_nonnegative (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (hG : M.E = univ) (v) (hv : v ∈ basisRays M (greedyFullBase M s hG)) :
    v ∈ nonnegativeChart (realPrefixChart s) := by
  obtain ⟨B',hb,rfl⟩ := hv
  intro i
  rw [prefixChart_agree]
  change 0 ≤ ((prefixCoord (K:=ℤ) s (basisDiff M (greedyFullBase M s hG) hb) i : ℤ) : ℝ)
  rw [prefixCoord_basisDiff]
  have h₁ := (zRank_eq_zCard_of_basis (greedyFullBase_inter_prefix M s hG (i.val+1)
    (by have := i.isLt; omega))).symm
  have h₂ := basis_prefix_card_le M s hb (i.val+1)
  exact_mod_cast (show 0 ≤ zCard (greedyPrefixSet M s (n+1) ∩ orderPrefixSet s (i.val+1)) -
    zCard (B' ∩ orderPrefixSet s (i.val+1)) from by omega)

#print axioms greedy_basisRays_nonnegative
#print axioms root_mem_basisRays_of_exchange
end KiwiLean.Speyer.Structure
