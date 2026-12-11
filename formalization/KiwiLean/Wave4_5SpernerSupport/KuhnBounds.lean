import KiwiLean.Wave4_5SpernerSupport.KuhnGrid
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.SetTheory.Cardinal.Order

namespace KiwiLean.Wave4_5
open Matrix InnerProductSpace
open scoped RealInnerProductSpace

theorem gridBasis_val_apply {d : ℕ} (i : Fin d) (j : Fin (d+1)) :
    (gridEdgeBasis d i).val j = unitLabel i.succ j - unitLabel 0 j := by
  have h := grid_baryPoint_sub (d := d) _ _ (unitLabel_sum i.succ) (unitLabel_sum 0)
  rw [show baryPoint (gridEdgeBasis d) (unitLabel i.succ) = gridEdgeBasis d i by
    apply (gridEdgeBasis d).equivFun.injective
    simp [baryPoint,unitLabel,eq_comm],
    show baryPoint (gridEdgeBasis d) (unitLabel 0) = 0 by
      simp [baryPoint,unitLabel,Fin.succ_ne_zero]] at h
  exact congrArg (fun x : EuclideanSpace ℝ (Fin (d+1)) => x j) (by simpa using h)

theorem gridGram {d : ℕ} :
    Matrix.gram ℝ (gridEdgeBasis d) = 1 + Matrix.of (fun _ _ => (1:ℝ)) := by
  classical
  ext i j
  change ⟪(gridEdgeBasis d i).val, (gridEdgeBasis d j).val⟫_ℝ = _
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [gridBasis_val_apply,unitLabel,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
    Fin.succ_inj,ite_false,ite_true,sub_zero,zero_sub]
  by_cases h : i = j
  · subst j
    simp [Matrix.add_apply]
  · have hh (k : Fin d) : (if k = j then (1:ℝ) else 0) * (if k=i then 1 else 0) = 0 := by
      by_cases hk : k=j
      · subst k
        simp [Ne.symm h]
      · simp [hk]
    simp [Matrix.add_apply,h,hh]

theorem gridGram_det {d : ℕ} :
    (Matrix.gram ℝ (gridEdgeBasis d)).det = (d:ℝ)+1 := by
  rw [gridGram]
  have he : Matrix.of (fun (_ _ : Fin d) => (1:ℝ)) =
      Matrix.replicateCol (PUnit : Type) (fun (_ : Fin d) => (1:ℝ)) *
      Matrix.replicateRow (PUnit : Type) (fun (_ : Fin d) => (1:ℝ)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,add_comm]

theorem grid_volume_exact {d : ℕ} (hd : 0 < d) :
    let b := gridEdgeBasis d
    letI : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
    b.orientation.volumeForm b = Real.sqrt (d+1:ℝ) := by
  dsimp only
  let : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
  let b := gridEdgeBasis d
  let o := b.orientation
  let B := o.finOrthonormalBasis hd (grid_finrank d)
  have he : B.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  have hh : (o.volumeForm b)^2 = (d:ℝ)+1 := by
    rw [o.volumeForm_robust B he,Module.Basis.det_apply,← gridGram_det,Matrix.gram_eq_conjTranspose_mul B,
      Matrix.det_mul,Matrix.det_conjTranspose,star_trivial,pow_two]
    rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ d+1 by positivity)
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hh.trans hs.symm) with h | h
  · exact h
  · linarith [grid_volume_positive hd,Real.sqrt_nonneg (d+1:ℝ)]

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset InnerProductSpace

@[instance_reducible] noncomputable def gridOrdering (d : ℕ) : LinearOrder (Fin d → ℝ) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

/-- A fixed order is used only to list simplex vertices. The choice of
order does not place an extra hypothesis on the grid or labeling. -/
noncomputable def sourceGridTop (d : ℕ) {q : ℕ} (hq : 0 < q) :
    Finset (Fin (d+1) → (Fin d → ℝ)) := by
  let : LinearOrder (Fin d → ℝ) := gridOrdering d
  exact regionOrderedCells (sourceGridComplex d hq) (sourceGridComplex_finite d hq)
    (d+1) (Function.Embedding.refl _)

set_option maxHeartbeats 1000000 in
/-- Sharp order lower half of multicolored Sperner for the explicit
normalized geometric lattice triangulation, with the exact analytic
coefficient from the weighted diameter argument and no mesh premise. -/
theorem sourceGrid_multicolor_lower_bound {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (l : (Fin d → ℝ) → Fin (d+1))
    (hl : ∀ x ∈ (sourceGridComplex d hq).vertices, 0 < homBary d x (l x))
    (r : ℕ) (hr : r ≤ d) :
    (Real.sqrt (d+1:ℝ) / ((Real.sqrt 2)^r * (2 * Real.sqrt (d+1:ℝ))^(d-r))) *
      (q:ℝ)^(d-r) ≤
      ((sourceGridTop d hq).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card := by
  classical
  let : LinearOrder (Fin d → ℝ) := gridOrdering d
  let e : (Fin d → ℝ) ↪ (Fin d → ℝ) := Function.Embedding.refl _
  let K := sourceGridComplex d hq
  let hf := sourceGridComplex_finite d hq
  have hnz (x : Fin d → ℝ) : ∃ i : Fin (d+1), homBary d x i ≠ 0 := by
    by_contra! h
    have hh := homBary_sum x
    simp [h] at hh
  let m (x : Fin d → ℝ) :=
    if homBary d x (l x) ≠ 0 then l x else Classical.choose (hnz x)
  have hm (x : Fin d → ℝ) : homBary d x (m x) ≠ 0 := by
    dsimp only [m]
    split_ifs with h
    · exact h
    · exact Classical.choose_spec (hnz x)
  have hh (w : Fin (d+1) → (Fin d → ℝ)) (hw : w ∈ sourceGridTop d hq) (i : Fin (d+1)) :
      m (w i) = l (w i) := by
    change w ∈ regionOrderedCells K hf (d+1) e at hw
    obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells K hf _ e _).mp hw
    have H := range_labeledFace e s hc ▸ (mem_range_self i : labeledFace e s hc i ∈ range (labeledFace e s hc))
    obtain ⟨v,hv,he⟩ := H
    have hvK : v ∈ K.vertices := by
      change {v} ∈ K.faces
      exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
    have hml : m v = l v := by
      dsimp only [m]
      rw [ite_eq_left (hl v hvK).ne']
    exact he ▸ hml
  obtain H := geometric_sperner_source_box_lower_bound K hf (sourceGridComplex_space d hq) e
    (homBary d) (fun _ => rfl) m hm (q:ℝ) (by positivity)
    (fun w hw => sourceGrid_top_boxes hq e (homBary d) (fun _ => rfl) w hw) r hr
  dsimp only at H
  rw [grid_volume_exact hd] at H
  have he : (sourceGridTop d hq).filter
      (fun w => r < (colorSet (m (w 0)) (fun i : Fin d => m (w i.succ))).card) =
      (sourceGridTop d hq).filter
      (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card) := by
    apply Finset.filter_congr
    intro w hw
    rw [hh w hw,show (fun i : Fin d => m (w i.succ)) = _ from funext (fun i => hh w hw i.succ)]
  change _ ≤ (((sourceGridTop d hq).filter
    (fun w => r < (colorSet (m (w 0)) (fun i : Fin d => m (w i.succ))).card)).card : ℝ) at H
  rwa [he] at H

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

/-- Least color having positive weight in the original simplex. -/
noncomputable def firstPositiveColor {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) := by
  classical
  let c := Finset.univ.filter (fun i => 0 < homBary d x i)
  have hc : c.Nonempty := by
    by_contra! h
    have hh := homBary_sum x
    have hz (i : Fin (d+1)) : homBary d x i ≤ 0 := by
      by_contra! hp
      exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    have hs : (∑ i, homBary d x i) ≤ 0 := Finset.sum_nonpos (fun i _ => hz i)
    linarith
  exact c.min' hc

theorem firstPositiveColor_pos {d : ℕ} (x : Fin d → ℝ) :
    0 < homBary d x (firstPositiveColor x) := by
  have hh : firstPositiveColor x ∈ Finset.univ.filter (fun i : Fin (d+1) => 0 < homBary d x i) := by
    unfold firstPositiveColor
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hh).2

theorem firstPositiveColor_zero_of_lt {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ homRegion d) (i : Fin (d+1)) (hi : i < firstPositiveColor x) :
    homBary d x i = 0 := by
  apply le_antisymm _ (hx i)
  by_contra! h
  have hh : firstPositiveColor x ≤ i := by
    unfold firstPositiveColor
    exact Finset.min'_le (Finset.univ.filter (fun k : Fin (d+1) => 0 < homBary d x k)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (not_lt_of_ge hh) hi

theorem colorSet_eq_image {d : ℕ} (l : Fin (d+1) → Fin (d+1)) :
    colorSet (l 0) (fun i : Fin d => l i.succ) = Finset.univ.image l := by
  classical
  unfold colorSet
  ext i
  constructor
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl | hh
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem exists_color_ge_of_card {d r : ℕ} (hr : r ≤ d) (l : Fin (d+1) → Fin (d+1))
    (h : r < (colorSet (l 0) (fun i : Fin d => l i.succ)).card) :
    ∃ j, r ≤ (l j).val := by
  classical
  by_contra! hn
  let T := Finset.univ.image (fun i : Fin r => Fin.castLE (by omega : r ≤ d+1) i)
  have hh : (colorSet (l 0) (fun i : Fin d => l i.succ)) ⊆ T := by
    rw [colorSet_eq_image]
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨⟨(l j).val,hn j⟩,Finset.mem_univ _,rfl⟩
  have ht : T.card ≤ r := Finset.card_image_le.trans (by simp)
  have he := (Finset.card_le_card hh).trans ht
  omega

/-- Top cells are whole Kuhn simplices in the unnormalized cumulative chart. -/
theorem sourceGridTop_exists_data {d q : ℕ} (hq : 0 < q)
    (w : Fin (d+1) → (Fin d → ℝ)) (hw : w ∈ sourceGridTop d hq) :
    ∃ a : KuhnData d q, range (fun j => sourceInvChart d hq (w j)) =
      (kuhnPoints a : Set (Fin d → ℝ)) := by
  classical
  let : LinearOrder (Fin d → ℝ) := gridOrdering d
  let e : (Fin d → ℝ) ↪ (Fin d → ℝ) := Function.Embedding.refl _
  change w ∈ regionOrderedCells (sourceGridComplex d hq) (sourceGridComplex_finite d hq) (d+1) e at hw
  obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells _ _ _ _ _).mp hw
  let g := sourceInvChart d hq
  let : DecidableEq (Fin d → ℝ) := Classical.decEq _
  have hs' : s.image g ∈ (sortedKuhnComplex d q).faces := hs
  obtain ⟨_,_,⟨a,ha⟩⟩ := hs'
  have he : s.image g = kuhnPoints a := by
    apply Finset.eq_of_subset_of_card_le ha
    rw [kuhnPoints_card,Finset.card_image_of_injective _ g.injective,hc]
  refine ⟨a,?_⟩
  change range (g ∘ labeledFace e s hc) = _
  rw [range_comp,range_labeledFace]
  change g '' (id '' (s : Set _)) = _
  rw [Set.image_id,← Finset.coe_image,he]

/-- If a late color occurs, then the initial cumulative coordinates of
that vertex vanish. -/
theorem late_color_cumulative_zero {d q : ℕ} (hq : 0 < q) {x : Fin d → ℝ}
    (hx : x ∈ homRegion d) {r : ℕ} (hl : r ≤ (firstPositiveColor x).val)
    (i : Fin d) (hi : i.val < r) : sourceInvChart d hq x i = 0 := by
  have H := sourceChart_prefix (q:ℝ) (sourceInvChart d hq x) i.succ
  rw [sourceChart_sourceInvChart] at H
  have hz : prefixSum x i.succ.val = 0 := by
    unfold prefixSum
    apply Finset.sum_eq_zero
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    have hjc : j.castSucc < firstPositiveColor x := by
      change j.val < (firstPositiveColor x).val
      change j.val < i.val+1 at hh
      omega
    simpa only [homBary_castSucc] using firstPositiveColor_zero_of_lt hx j.castSucc hjc
  rw [hz,extendZero_succ] at H
  exact (mul_eq_zero.mp H.symm).resolve_left (inv_ne_zero (by positivity))

set_option maxHeartbeats 1500000 in
/-- The matching upper half of the conjectured order. A cell with a
late label must come from a cube whose first r base coordinates are
zero; there are at most d! chains for each of the q^(d-r) boxes. -/
theorem sourceGrid_firstColor_upper_bound {d q : ℕ} (hq : 0 < q)
    (r : ℕ) (hr : r ≤ d) :
    ((sourceGridTop d hq).filter (fun w => r <
      (colorSet (firstPositiveColor (w 0)) (fun i : Fin d => firstPositiveColor (w i.succ))).card)).card
      ≤ d.factorial * q^(d-r) := by
  classical
  let : LinearOrder (Fin d → ℝ) := gridOrdering d
  let e : (Fin d → ℝ) ↪ (Fin d → ℝ) := Function.Embedding.refl _
  let F := (sourceGridTop d hq).filter (fun w => r <
      (colorSet (firstPositiveColor (w 0)) (fun i : Fin d => firstPositiveColor (w i.succ))).card)
  have hdata (w : F) : ∃ a : KuhnData d q,
      range (fun j => sourceInvChart d hq (w.val j)) = (kuhnPoints a : Set (Fin d → ℝ)) ∧
        ∀ i : Fin d, i.val < r → (a.1 i).val = 0 := by
    obtain ⟨hw,hc⟩ := Finset.mem_filter.mp w.property
    obtain ⟨a,ha⟩ := sourceGridTop_exists_data hq w.val hw
    obtain ⟨j,hj⟩ := exists_color_ge_of_card hr (fun j => firstPositiveColor (w.val j)) hc
    let x := w.val j
    have hx : x ∈ homRegion d := by
      change w.val ∈ regionOrderedCells (sourceGridComplex d hq) (sourceGridComplex_finite d hq) (d+1) e at hw
      obtain ⟨s,hs,hsc,hsw⟩ := (mem_regionOrderedCells _ _ _ _ _).mp hw
      have hh : x ∈ s := by
        have hx' : x ∈ range (labeledFace e s hsc) := by rw [hsw]; exact mem_range_self j
        rw [range_labeledFace] at hx'
        simpa [e] using hx'
      rw [← sourceGridComplex_space d hq]
      exact (sourceGridComplex d hq).subset_space hs hh
    refine ⟨a,ha,?_⟩
    intro i hi
    have hzero := late_color_cumulative_zero hq hx hj i hi
    have hmem : sourceInvChart d hq x ∈ (kuhnPoints a : Set _) := ha ▸ mem_range_self j
    rw [coe_kuhnPoints] at hmem
    obtain ⟨j',hj'⟩ := hmem
    have hbox := (kuhnVertex_in_box (fun z => (a.1 z).val) a.2 j' i).1
    rw [congrFun hj' i,hzero] at hbox
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hbox)
  let A (w : F) := Classical.choose (hdata w)
  let tailIndex (i : Fin (d-r)) : Fin d := ⟨r+i.val,by have := i.isLt; omega⟩
  let code (w : F) : (Fin (d-r) → Fin q) × Equiv.Perm (Fin d) :=
    (fun i => (A w).1 (tailIndex i),(A w).2)
  have hinj : Function.Injective code := by
    intro w v hwv
    have hA : A w = A v := by
      apply Prod.ext
      · funext i
        by_cases hi : i.val < r
        · exact Fin.ext (((Classical.choose_spec (hdata w)).2 i hi).trans
            ((Classical.choose_spec (hdata v)).2 i hi).symm)
        · let j : Fin (d-r) := ⟨i.val-r,by have := i.isLt; omega⟩
          have hj : tailIndex j=i := Fin.ext (by dsimp [tailIndex,j]; omega)
          have hh := congrFun (congrArg Prod.fst hwv) j
          change (A w).1 (tailIndex j) = (A v).1 (tailIndex j) at hh
          rwa [hj] at hh
      · exact congrArg (fun c : (Fin (d-r) → Fin q) × Equiv.Perm (Fin d) => c.2) hwv
    have hR : range w.val = range v.val := by
      have h : range (fun j => sourceInvChart d hq (w.val j)) =
          range (fun j => sourceInvChart d hq (v.val j)) := by
        calc
          _ = (kuhnPoints (A w) : Set _) := (Classical.choose_spec (hdata w)).1
          _ = (kuhnPoints (A v) : Set _) := by rw [hA]
          _ = _ := (Classical.choose_spec (hdata v)).1.symm
      change range (sourceInvChart d hq ∘ w.val) = range (sourceInvChart d hq ∘ v.val) at h
      rw [range_comp,range_comp] at h
      exact Set.image_injective.mpr (sourceInvChart d hq).injective h
    have hc (z : F) : ∃ s ∈ (sourceGridComplex d hq).faces,
        ∃ hc : s.card = d+1, labeledFace e s hc = z.val := by
      have ht := (Finset.mem_filter.mp z.property).1
      change z.val ∈ regionOrderedCells (sourceGridComplex d hq) (sourceGridComplex_finite d hq) (d+1) e at ht
      exact (mem_regionOrderedCells _ _ _ _ _).mp ht
    obtain ⟨s,_,hs,hsw⟩ := hc w
    obtain ⟨t,_,ht,htv⟩ := hc v
    rw [← hsw,← htv,range_labeledFace,range_labeledFace] at hR
    have he : s=t := Finset.coe_injective (Set.image_injective.mpr e.injective hR)
    apply Subtype.ext
    rw [← hsw,← htv]
    cases he
    rfl
  have H := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,mul_comm,F] using H

end KiwiLean.Wave4_5

#print axioms KiwiLean.Wave4_5.sourceGrid_multicolor_lower_bound
#print axioms KiwiLean.Wave4_5.sourceGrid_firstColor_upper_bound
