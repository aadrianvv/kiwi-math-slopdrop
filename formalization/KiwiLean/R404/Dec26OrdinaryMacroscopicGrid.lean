import KiwiLean.R404.Dec26OrdinaryMacroscopicFootprints
import KiwiLean.R404.Dec26OrdinaryMacroscopicBK
import KiwiLean.R404.TriangularShortcutGrid

/-! Uniform exponential tail for the literal full-hex cluster list in
ANY bounded finite room, with no regularity of its walls. The constants
do not grow with the number of hexagons in the room. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Metric MeasureTheory TopologicalSpace RimRead.CCKRoom
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped ENNReal Classical

private theorem scale_numbers (L K M n:ℕ) (d:ℝ) (positive:0<d) (mp:0<M)
    (strong:8*((K:ℝ)+1)<d*M) (later:20*M≤n) :
    20≤n/M ∧ L*n/(n/M) ≤ 2*L*M ∧
    2*((2*((K*(n/M):ℕ):ℝ)+1)/(n:ℝ)) < d := by
  let s := n/M
  have lower : 20 ≤ s := (Nat.le_div_iff_mul_le mp).2 later
  have sp : 0<s := by omega
  have nb : M*s ≤ n := by simpa only [s,Nat.mul_comm] using Nat.div_mul_le_self n M
  have nb' : n < M*(s+1) := by
    calc n = n%M+(n/M)*M := (Nat.mod_add_div' n M).symm
         _ < M+(n/M)*M := Nat.add_lt_add_right (Nat.mod_lt n mp) _
         _ = _ := by dsimp [s];ring
  have major : n ≤ 2*M*s := by
    have hh := Nat.mul_le_mul_left M (show s+1≤2*s by omega)
    exact nb'.le.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh)
  have gr : L*n/s ≤ 2*L*M := by
    have mul := Nat.mul_le_mul_left L major
    have est : L*n ≤ (2*L*M)*s := by convert mul using 1; ring
    have h : L*n/s < (2*L*M)+1 := (Nat.div_lt_iff_lt_mul sp).2 (lt_of_le_of_lt est (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) sp))
    omega
  have np : 0<n := by nlinarith only [later,mp]
  have sp' : 0<(s:ℝ) := by exact_mod_cast sp
  have one : (1:ℝ)≤s := by exact_mod_cast sp
  refine ⟨lower,gr,?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast np : 0<(n:ℝ))]
  push_cast
  change 2*(2*((K:ℝ)*s)+1)<d*n
  calc 2*(2*((K:ℝ)*s)+1) ≤ (4*K+2:ℝ)*s := by nlinarith only [one]
       _ < (d*M)*s := mul_lt_mul_of_pos_right (by linarith only [strong, Nat.cast_nonneg (α:=ℝ) K]) sp'
       _ ≤ d*n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast nb) positive.le

theorem uniform_literal_list_count (L:ℕ) (d:ℝ) (positive:0<d) :
    ∃ H N:ℕ, 0<H ∧ ∀ n≥N, ∀ (np:0<(n:ℝ)) (V:Set Site) (fin:V.Finite),
      V⊆boxAround 0 (L*n) → ∀ k:ℕ,
      (siteLaw critical).real
        {ω | H*k < (realTileBag np (openSites ω∩V) (fin.subset inter_subset_right) d).carrier.ncard}
        ≤ (H:ℝ)*(1/2:ℝ)^k := by
  obtain ⟨K,hK,price⟩ := uniform_spanning_multiplicity
  obtain ⟨M,mh⟩ := exists_nat_gt (8*((K:ℝ)+1)/d)
  have strong : 8*((K:ℝ)+1)<d*M := by
    rw [mul_comm d (M:ℝ)]; exact (div_lt_iff₀ positive).mp mh
  have mp : 0<M := by
    have np : (0:ℝ)<M := lt_trans (by positivity) mh
    exact_mod_cast np
  let H := (2*(2*L*M+1)+1)^2
  refine ⟨H,20*M,by dsimp [H];positivity,?_⟩
  intro n later np V fin board k
  let s := n/M
  obtain ⟨enough,gr,small⟩:=scale_numbers L K M n d positive mp strong later
  have sp : 0<s := by dsimp [s];omega
  let A := (finite_boxAround 0 ((L*n)/s+1)).toFinset
  let C := A.image (shortcutGridCenter s)
  have cov (i) (hi:i∈V) : ∃c∈C,i∈boxAround c s := by
    refine ⟨_,Finset.mem_image.mpr ⟨shortcutGridIndex s i,?_,rfl⟩,shortcutGridCenter_close sp i⟩
    exact (finite_boxAround 0 _).mem_toFinset.mpr (shortcutGridIndex_mem_box sp (board hi))
  have card : C.card ≤ H := by
    apply Finset.card_image_le.trans
    change (finite_boxAround 0 _).toFinset.card ≤ _
    rw [←Set.ncard_eq_toFinset_card _ (finite_boxAround 0 _),ncard_boxAround]
    dsimp [H]
    gcongr
  have p := uniform_grid_multiplicity K price V fin C s (K*s) k enough le_rfl
  have sub : {ω | H*k < (realTileBag np (openSites ω∩V) (fin.subset inter_subset_right) d).carrier.ncard}
      ⊆ {ω | C.card*k < (C.biUnion fun c=>spanningPieces V (boxAround c s) (boxAround c (K*s))ᶜ (openSites ω) fin).card} := by
    intro ω hit
    exact (Nat.mul_le_mul_right k card).trans_lt (hit.trans_le
      (grid_counts_literal_footprints np V fin ω d C s (K*s) cov small))
  exact ((measureReal_mono sub (measure_ne_top _ _)).trans p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity))

#print axioms uniform_literal_list_count
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end



