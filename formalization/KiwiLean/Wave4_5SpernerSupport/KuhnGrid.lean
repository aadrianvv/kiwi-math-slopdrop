import KiwiLean.Wave4_5SpernerSupport.GeometricBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort

namespace KiwiLean.Wave4_5
open Set Finset InnerProductSpace

/-- The source's cumulative-coordinate map has an initial zero, a final
fixed endpoint q, and takes adjacent differences. -/
noncomputable def cumulativeExtend {d : ℕ} (q : ℝ) (x : Fin d → ℝ) :
    Fin (d+2) → ℝ := Fin.snoc (Fin.cons 0 x) q

noncomputable def sourceDifferences {d : ℕ} (q : ℝ) (x : Fin d → ℝ) :
    Fin (d+1) → ℝ := fun i =>
  cumulativeExtend q x i.succ - cumulativeExtend q x i.castSucc

theorem cumulative_box_spread {d : ℕ} {u v w : Fin d → ℝ}
    (hu : ∀ i, w i ≤ u i ∧ u i ≤ w i + 1)
    (hv : ∀ i, w i ≤ v i ∧ v i ≤ w i + 1) (q : ℝ) (i : Fin (d+2)) :
    |cumulativeExtend q u i - cumulativeExtend q v i| ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cumulativeExtend]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [cumulativeExtend]
    · simp only [cumulativeExtend,Fin.snoc_castSucc,Fin.cons_succ]
      exact abs_le.mpr ⟨by linarith [(hu k).1,(hv k).2],by linarith [(hu k).2,(hv k).1]⟩

/-- Section 6's coordinate-spread lemma for all pairs in the same unit
box, hence in particular for all pairs in a Kuhn simplex in that box. -/
theorem source_coordinate_spread {d : ℕ} {u v w : Fin d → ℝ}
    (hu : ∀ i, w i ≤ u i ∧ u i ≤ w i + 1)
    (hv : ∀ i, w i ≤ v i ∧ v i ≤ w i + 1) (q : ℝ) (i : Fin (d+1)) :
    |sourceDifferences q u i - sourceDifferences q v i| ≤ 2 := by
  unfold sourceDifferences
  rw [show (cumulativeExtend q u i.succ - cumulativeExtend q u i.castSucc) -
      (cumulativeExtend q v i.succ - cumulativeExtend q v i.castSucc) =
      (cumulativeExtend q u i.succ - cumulativeExtend q v i.succ) -
      (cumulativeExtend q u i.castSucc - cumulativeExtend q v i.castSucc) by ring]
  have h₁ := cumulative_box_spread hu hv q i.succ
  have h₂ := cumulative_box_spread hu hv q i.castSucc
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

theorem source_coordinate_spread_normalized {d : ℕ} {u v w : Fin d → ℝ}
    (hu : ∀ i, w i ≤ u i ∧ u i ≤ w i + 1)
    (hv : ∀ i, w i ≤ v i ∧ v i ≤ w i + 1) {q : ℝ} (hq : 0 < q) (i : Fin (d+1)) :
    |sourceDifferences q u i / q - sourceDifferences q v i / q| ≤ 2/q := by
  rw [← sub_div,abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_right (source_coordinate_spread hu hv q i) hq.le

theorem fin_sum_adjacent_sub (n : ℕ) (u : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (u i.succ - u i.castSucc)) = u (Fin.last n) - u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h : (∑ i : Fin n, (u i.succ.succ - u i.succ.castSucc)) =
        u (Fin.last (n+1)) - u (Fin.succ 0) := by
      simpa only [Fin.succ_last,Fin.castSucc_succ] using ih (fun i => u i.succ)
    rw [h]
    change u (Fin.succ 0) - u 0 + (u (Fin.last (n+1)) - u (Fin.succ 0)) = _
    ring

theorem sourceDifferences_sum {d : ℕ} (q : ℝ) (x : Fin d → ℝ) :
    ∑ i, sourceDifferences q x i = q := by
  unfold sourceDifferences
  rw [fin_sum_adjacent_sub]
  have h0 : cumulativeExtend q x 0 = 0 := by
    change cumulativeExtend q x (Fin.castSucc 0) = 0
    simp [cumulativeExtend]
  rw [h0]
  simp [cumulativeExtend]

/-- The arithmetic mesh witness can be supplied as containment of the
cumulative preimages in one translated unit box per top cell. -/
theorem geometric_sperner_source_box_lower_bound {V : Type*} [LinearOrder V]
    {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (l : V → Fin (d+1)) (hS : ∀ v, p v (l v) ≠ 0)
    (q : ℝ) (hq : 0 < q)
    (hboxes : ∀ w ∈ regionOrderedCells K hfin (d+1) e,
      ∃ (base : Fin d → ℝ) (lift : Fin (d+1) → Fin d → ℝ),
        (∀ i j, base j ≤ lift i j ∧ lift i j ≤ base j + 1) ∧
        ∀ i j, p (w i) j = sourceDifferences q (lift i) j / q)
    (r : ℕ) (hr : r ≤ d) :
    let b := gridEdgeBasis d
    letI : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
    (b.orientation.volumeForm b / ((Real.sqrt 2)^r * (2 * Real.sqrt (d+1:ℝ))^(d-r))) *
      q^(d-r) ≤
      ((regionOrderedCells K hfin (d+1) e).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card := by
  apply geometric_sperner_grid_lower_bound K hfin hK e p hp l hS q hq _ r hr
  intro w hw i j
  obtain ⟨base,lift,hB,hp'⟩ := hboxes w hw
  rw [hp',hp']
  exact source_coordinate_spread_normalized (hB i.succ) (hB 0) hq j

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

/-- Prefix sums of a vector indexed by a finite ordinal. -/
noncomputable def prefixSum {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i

theorem prefixSum_zero {n : ℕ} (a : Fin n → ℝ) : prefixSum a 0 = 0 := by simp [prefixSum]

theorem prefixSum_succ {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    prefixSum a (k+1) = prefixSum a k + a ⟨k,hk⟩ := by
  classical
  unfold prefixSum
  have he : Finset.univ.filter (fun i : Fin n => i.val < k+1) =
      insert ⟨k,hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [he,Finset.sum_insert (by simp)]
  ring

theorem prefixSum_full {n : ℕ} (a : Fin n → ℝ) : prefixSum a n = ∑ i, a i := by
  simp [prefixSum]

theorem prefixSum_adjacent {n : ℕ} (cut : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    prefixSum (fun i : Fin n => cut i.succ - cut i.castSucc) k.val = cut k - cut 0 := by
  induction k using Fin.induction with
  | zero => simp [prefixSum_zero]
  | succ k ih =>
    rw [Fin.val_succ,prefixSum_succ _ _ k.isLt]
    have he : prefixSum (fun i : Fin n => cut i.succ - cut i.castSucc) k.val = _ := ih
    rw [he]
    simp only [Fin.eta]
    ring

/-- Vertices of a standard cube simplex. A permutation assigns each
coordinate its fractional rank, and the vertex index selects a suffix. -/
noncomputable def kuhnVertex {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d))
    (j : Fin (d+1)) (i : Fin d) : ℝ :=
  w i + if j.val ≤ (π i).val then 1 else 0

theorem kuhnVertex_in_box {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d))
    (j : Fin (d+1)) (i : Fin d) :
    w i ≤ kuhnVertex w π j i ∧ kuhnVertex w π j i ≤ w i + 1 := by
  unfold kuhnVertex
  split_ifs <;> constructor <;> linarith

theorem kuhn_linear_combination {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d))
    (a : Fin (d+1) → ℝ) (i : Fin d) :
    (∑ j, a j • kuhnVertex w π j) i =
      (∑ j, a j)*w i + prefixSum a ((π i).val+1) := by
  classical
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,kuhnVertex,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,prefixSum,Finset.sum_filter,mul_ite,mul_one,mul_zero,Nat.lt_succ_iff]

/-- Every weakly ordered list of fractional coordinates has the explicit
convex combination with consecutive-gap weights. -/
theorem mem_kuhn_hull_of_sorted {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (cut : Fin (d+2) → ℝ)
    (hcut : Monotone cut) (h0 : cut 0 = 0) (h1 : cut (Fin.last (d+1)) = 1)
    (hx : ∀ i, x i = w i + cut (π i).succ.castSucc) :
    x ∈ convexHull ℝ (range (kuhnVertex w π)) := by
  let a (j : Fin (d+1)) := cut j.succ - cut j.castSucc
  have ha (j) : 0 ≤ a j := sub_nonneg.mpr (hcut (by change j.val ≤ j.val+1; omega))
  have hs : ∑ j, a j = 1 := by
    change (∑ j : Fin (d+1), (cut j.succ - cut j.castSucc)) = 1
    rw [fin_sum_adjacent_sub,h0,h1,sub_zero]
  have hsum : ∑ j, a j • kuhnVertex w π j = x := by
    funext i
    rw [kuhn_linear_combination,hs,one_mul,hx i]
    have he := prefixSum_adjacent cut (π i).succ.castSucc
    change prefixSum a ((π i).val+1) = _ at he
    rw [h0,sub_zero] at he
    rw [he]
  have H := affineCombination_mem_convexHull (s := Finset.univ) (v := kuhnVertex w π)
    (fun j _ => ha j) hs
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,hsum] at H
  exact H

theorem kuhnVertex_affineIndependent {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    AffineIndependent ℝ (kuhnVertex w π) := by
  rw [affineIndependent_iff_of_fintype]
  intro a hs hwa
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hwa
  have hp (k : Fin d) : prefixSum a (k.val+1) = 0 := by
    have hh := congrFun hwa (π.symm k)
    rw [kuhn_linear_combination,hs,zero_mul,zero_add,Equiv.apply_symm_apply] at hh
    exact hh
  have hz (k : ℕ) (hk : k ≤ d+1) : prefixSum a k = 0 := by
    rcases k with _ | k
    · exact prefixSum_zero _
    · by_cases h : k < d
      · exact hp ⟨k,h⟩
      · have he : k+1=d+1 := by omega
        rw [he,prefixSum_full,hs]
  intro j
  have hh := prefixSum_succ a j.val j.isLt
  rw [hz _ (by have := j.isLt; omega),hz _ j.isLt.le,zero_add] at hh
  exact hh.symm

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

noncomputable def kuhnBasis {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    AffineBasis (Fin (d+1)) ℝ (Fin d → ℝ) :=
  ⟨kuhnVertex w π, kuhnVertex_affineIndependent w π,
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
      (kuhnVertex_affineIndependent w π)).mpr (by simp)⟩

noncomputable def integerRound {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  (⌈x i - t⌉ : ℤ)

theorem ceil_after_threshold (w : ℤ) {r t : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (ht : 0 < t ∧ t < 1) :
    ⌈(w : ℝ)+r-t⌉ = w + if t < r then 1 else 0 := by
  by_cases h : t < r
  · rw [ite_eq_left h,Int.ceil_eq_iff,Int.cast_add,Int.cast_one]
    constructor <;> linarith [hr.1,hr.2,ht.1,ht.2]
  · rw [ite_eq_right h,add_zero,Int.ceil_eq_iff]
    constructor
    · linarith [hr.1,ht.2]
    · linarith [le_of_not_gt h]

theorem prefixSum_mono {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Monotone (prefixSum a) := by
  intro i j hij
  unfold prefixSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans_le hij⟩
  · intro k _ _
    exact ha k

theorem kuhn_barycoords {d : ℕ} (w : Fin d → ℝ) (π : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (i : Fin d) :
    x i = w i + prefixSum (fun j => (kuhnBasis w π).coord j x) ((π i).val+1) := by
  let b := kuhnBasis w π
  let a := fun j => b.coord j x
  have hh := congrFun (b.linear_combination_coord_eq_self x) i
  change (∑ j, a j • kuhnVertex w π j) i = x i at hh
  rw [kuhn_linear_combination,show ∑ j, a j = 1 from b.sum_coord_apply_eq_one x,one_mul] at hh
  exact hh.symm

/-- A positive gap between adjacent cuts produces the corresponding cube
vertex by threshold rounding, independent of the chosen cube. -/
theorem positive_kuhn_vertex_is_rounded {d : ℕ} (w : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (hx : x ∈ convexHull ℝ (range (kuhnVertex (fun i => (w i : ℝ)) π)))
    (j : Fin (d+1)) (hj : 0 < (kuhnBasis (fun i => (w i : ℝ)) π).coord j x) :
    ∃ t, (0 < t ∧ t < 1) ∧ integerRound x t = kuhnVertex (fun i => (w i : ℝ)) π j := by
  let b := kuhnBasis (fun i => (w i : ℝ)) π
  let a := fun j => b.coord j x
  have hs : ∑ j, a j = 1 := b.sum_coord_apply_eq_one x
  have ha (j) : 0 ≤ a j := by
    change x ∈ convexHull ℝ (range b) at hx
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx j
  have hm := prefixSum_mono a ha
  have h0 : prefixSum a 0 = 0 := prefixSum_zero _
  have h1 : prefixSum a (d+1) = 1 := (prefixSum_full _).trans hs
  have hh := prefixSum_succ a j.val j.isLt
  have hj' : 0 < a j := hj
  let t := (prefixSum a j.val + prefixSum a (j.val+1))/2
  have hlow : prefixSum a j.val < t := by dsimp [t]; linarith
  have hhigh : t < prefixSum a (j.val+1) := by dsimp [t]; linarith
  have ht : 0 < t ∧ t < 1 :=
    ⟨h0 ▸ lt_of_le_of_lt (hm (Nat.zero_le _)) hlow,
      h1 ▸ lt_of_lt_of_le hhigh (hm j.isLt)⟩
  refine ⟨t,ht,?_⟩
  funext i
  let k := (π i).val+1
  have hr : 0 ≤ prefixSum a k ∧ prefixSum a k ≤ 1 :=
    ⟨h0 ▸ hm (Nat.zero_le _),h1 ▸ hm (by have := (π i).isLt; omega)⟩
  have hiff : t < prefixSum a k ↔ j.val ≤ (π i).val := by
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge ((hm (show k ≤ j.val by dsimp [k]; omega)).trans hlow.le)) h
    · intro h
      exact hhigh.trans_le (hm (by dsimp [k]; omega))
  unfold integerRound kuhnVertex
  have H := kuhn_barycoords (fun i => (w i : ℝ)) π x i
  change x i = (w i : ℝ) + prefixSum a k at H
  rw [H,ceil_after_threshold _ hr ht]
  simp only [hiff,Int.cast_add]
  split_ifs <;> norm_num

/-- Every threshold-rounding vertex of a point in a Kuhn simplex is one
of that simplex's original vertices, even at shared box boundaries. -/
theorem rounded_is_kuhn_vertex {d : ℕ} (w : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (hx : x ∈ convexHull ℝ (range (kuhnVertex (fun i => (w i : ℝ)) π)))
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    ∃ j, (0 < (kuhnBasis (fun i => (w i : ℝ)) π).coord j x) ∧
      kuhnVertex (fun i => (w i : ℝ)) π j = integerRound x t := by
  let b := kuhnBasis (fun i => (w i : ℝ)) π
  let a := fun j => b.coord j x
  have hs : ∑ j, a j = 1 := b.sum_coord_apply_eq_one x
  have ha (j) : 0 ≤ a j := by
    change x ∈ convexHull ℝ (range b) at hx
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx j
  have hm := prefixSum_mono a ha
  have h0 : prefixSum a 0 = 0 := prefixSum_zero _
  have h1 : prefixSum a (d+1) = 1 := (prefixSum_full _).trans hs
  have hex : ∃ k : ℕ, t < prefixSum a (k+1) := ⟨d,h1.symm ▸ ht.2⟩
  have hj : Nat.find hex ≤ d := Nat.find_min' hex (h1.symm ▸ ht.2)
  let j : Fin (d+1) := ⟨Nat.find hex,by omega⟩
  have hhigh : t < prefixSum a (j.val+1) := Nat.find_spec hex
  have hlow : prefixSum a j.val ≤ t := by
    rcases hjv : j.val with _ | k
    · rw [h0]; exact ht.1.le
    · apply le_of_not_gt
      intro h
      have hh := Nat.find_min' hex h
      have he : Nat.find hex = k+1 := hjv
      omega
  have hjp : 0 < a j := by
    have he := prefixSum_succ a j.val j.isLt
    linarith
  refine ⟨j,hjp,?_⟩
  funext i
  let k := (π i).val+1
  have hr : 0 ≤ prefixSum a k ∧ prefixSum a k ≤ 1 :=
    ⟨h0 ▸ hm (Nat.zero_le _),h1 ▸ hm (by have := (π i).isLt; omega)⟩
  have hiff : t < prefixSum a k ↔ j.val ≤ (π i).val := by
    constructor
    · exact fun h => Nat.find_min' hex h
    · intro h
      exact hhigh.trans_le (hm (by dsimp [k]; omega))
  have H := kuhn_barycoords (fun i => (w i : ℝ)) π x i
  change x i = (w i : ℝ) + prefixSum a k at H
  unfold integerRound kuhnVertex
  rw [H,ceil_after_threshold _ hr ht]
  simp only [hiff,Int.cast_add]
  split_ifs <;> norm_num

/-- Even across different integer boxes, intersections are precisely
common faces: positive barycentric vertices are intrinsic to the point. -/
theorem kuhn_subfaces_inter {d : ℕ} (u v : Fin d → ℤ)
    (π σ : Equiv.Perm (Fin d)) {S T : Set (Fin d → ℝ)}
    (hS : S ⊆ range (kuhnVertex (fun i => (u i : ℝ)) π))
    (hT : T ⊆ range (kuhnVertex (fun i => (v i : ℝ)) σ)) :
    convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ (S ∩ T) := by
  classical
  intro x hx
  let b := kuhnBasis (fun i => (u i : ℝ)) π
  let c := kuhnBasis (fun i => (v i : ℝ)) σ
  have hb : x ∈ convexHull ℝ (range b) := convexHull_mono hS hx.1
  have hc : x ∈ convexHull ℝ (range c) := convexHull_mono hT hx.2
  let a := fun j => b.coord j x
  have ha (j) : 0 ≤ a j := by rw [b.convexHull_eq_nonneg_coord] at hb; exact hb j
  have hpos (j) (hj : 0 < a j) : b j ∈ S ∩ T := by
    refine ⟨coord_ne_zero_imp_mem_face b hS hx.1 hj.ne',?_⟩
    obtain ⟨t,ht,he⟩ := positive_kuhn_vertex_is_rounded u π x hb j hj
    obtain ⟨k,hk,hk'⟩ := rounded_is_kuhn_vertex v σ x hc t ht
    have hh := coord_ne_zero_imp_mem_face c hT hx.2 hk.ne'
    change c k = integerRound x t at hk'
    change integerRound x t = b j at he
    exact (hk'.trans he) ▸ hh
  let J := Finset.univ.filter (fun j => 0 < a j)
  have he (j) (hj : j ∉ J) : a j = 0 := le_antisymm (by simpa [J] using hj) (ha j)
  have hs : ∑ j ∈ J, a j = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _),b.sum_coord_apply_eq_one]
    exact fun j _ hj => he j hj
  have hsum : ∑ j ∈ J, a j • b j = x := by
    rw [Finset.sum_subset (Finset.filter_subset _ _),b.linear_combination_coord_eq_self]
    intro j _ hj
    rw [he j hj,zero_smul]
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => ha j) hs
    (fun j hj => subset_convexHull ℝ _ (hpos j (Finset.mem_filter.mp hj).2))

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

/-- Sorted cumulative points in the box [0,q]^d. -/
def sortedBox (d : ℕ) (q : ℝ) : Set (Fin d → ℝ) :=
  {x | Monotone x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ q}

theorem convex_sortedBox (d : ℕ) (q : ℝ) : Convex ℝ (sortedBox d q) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_,?_⟩
  · intro i j hij
    change a*u i + b*v i ≤ a*u j + b*v j
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.1 hij) ha) (mul_le_mul_of_nonneg_left (hv.1 hij) hb)
  · intro i
    change 0 ≤ a*u i+b*v i ∧ a*u i+b*v i ≤ q
    refine ⟨add_nonneg (mul_nonneg ha (hu.2 i).1) (mul_nonneg hb (hv.2 i).1),?_⟩
    calc
      _ ≤ a*q+b*q := add_le_add (mul_le_mul_of_nonneg_left (hu.2 i).2 ha)
          (mul_le_mul_of_nonneg_left (hv.2 i).2 hb)
      _ = q := by rw [← add_mul,hab,one_mul]

theorem cumulativeExtend_mono_unit {d : ℕ} (u : Fin d → ℝ)
    (hu : Monotone u) (hh : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    Monotone (cumulativeExtend 1 u) := by
  have hmid (i : Fin (d+1)) : 0 ≤ Fin.cons (α := fun _ => ℝ) 0 u i ∧ Fin.cons (α := fun _ => ℝ) 0 u i ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact hh j
  have hm : Monotone (Fin.cons (α := fun _ => ℝ) 0 u) := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i
    · intro _
      exact (hmid j).1
    · refine Fin.cases ?_ (fun l => ?_) j
      · intro hh
        have he : ¬ k.succ ≤ 0 := not_le.mpr (Fin.succ_pos k)
        exact (he hh).elim
      · intro hk
        exact hu (Fin.succ_le_succ_iff.mp hk)
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun k => ?_) i
  · intro hi
    have hej := le_antisymm (Fin.le_last j) hi
    rw [hej]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · intro _
      simpa only [cumulativeExtend,Fin.snoc_last,Fin.snoc_castSucc] using (hmid k).2
    · intro hl
      simpa only [cumulativeExtend,Fin.snoc_castSucc] using hm (Fin.castSucc_le_castSucc_iff.mp hl)

theorem normalized_box_coordinates {d : ℕ} (q : ℕ) (hq : 0 < q)
    (x : Fin d → ℝ) (hx : x ∈ sortedBox d q) :
    ∃ (w : Fin d → Fin q) (π : Equiv.Perm (Fin d)),
      x ∈ convexHull ℝ (range (kuhnVertex (fun i => (w i).val) π)) := by
  let w (i : Fin d) : Fin q := ⟨min ⌊x i⌋₊ (q-1), (min_le_right _ _).trans_lt (by omega)⟩
  let r (i : Fin d) : ℝ := x i - (w i).val
  have hr (i : Fin d) : 0 ≤ r i ∧ r i ≤ 1 := by
    have hl := Nat.floor_le (hx.2 i).1
    have hu := Nat.lt_floor_add_one (x i)
    have hQ := hx.2 i |>.2
    change 0 ≤ x i - ((min ⌊x i⌋₊ (q-1) : ℕ) : ℝ) ∧ x i - ((min ⌊x i⌋₊ (q-1) : ℕ) : ℝ) ≤ 1
    by_cases hc : ⌊x i⌋₊ ≤ q-1
    · simp only [min_eq_left hc]
      constructor <;> linarith
    · simp only [min_eq_right (by omega : q-1 ≤ ⌊x i⌋₊)]
      have hh : ((q-1 : ℕ) : ℝ) + 1 = q := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ q)
      have hle : ((q-1 : ℕ) : ℝ) ≤ (⌊x i⌋₊ : ℕ) := by exact_mod_cast (show q-1 ≤ ⌊x i⌋₊ by omega)
      constructor <;> linarith
  let perm := Tuple.sort r
  let π := perm.symm
  let cut := cumulativeExtend 1 (r ∘ perm)
  have hc : Monotone cut := cumulativeExtend_mono_unit _ (Tuple.monotone_sort r) (fun i => hr (perm i))
  refine ⟨w,π,mem_kuhn_hull_of_sorted _ _ x cut hc ?_ ?_ ?_⟩
  · change cut (Fin.castSucc 0) = 0
    simp [cut,cumulativeExtend]
  · simp [cut,cumulativeExtend]
  · intro i
    change x i = (w i).val + cut (Fin.castSucc (π i).succ)
    simp only [cut,cumulativeExtend,Fin.snoc_castSucc,Fin.cons_succ,Function.comp_apply]
    rw [show perm (π i) = i from perm.apply_symm_apply i]
    dsimp [r]
    ring

theorem integerRound_in_sortedBox {d : ℕ} (q : ℕ) {x : Fin d → ℝ} (hx : x ∈ sortedBox d q)
    {t : ℝ} (ht : 0 < t ∧ t < 1) :
    integerRound x t ∈ sortedBox d q := by
  refine ⟨?_,?_⟩
  · intro i j hij
    change ((⌈x i-t⌉ : ℤ) : ℝ) ≤ ((⌈x j-t⌉ : ℤ) : ℝ)
    exact_mod_cast Int.ceil_mono (sub_le_sub_right (hx.1 hij) t)
  · intro i
    change 0 ≤ ((⌈x i-t⌉ : ℤ) : ℝ) ∧ ((⌈x i-t⌉ : ℤ) : ℝ) ≤ (q : ℝ)
    constructor
    · have h : (0 : ℤ) ≤ ⌈x i-t⌉ := by
        rw [Int.le_ceil_iff]
        norm_num
        linarith [(hx.2 i).1,ht.2]
      exact_mod_cast h
    · have h : ⌈x i-t⌉ ≤ (q : ℤ) := by
        rw [Int.ceil_le]
        push_cast
        linarith [(hx.2 i).2,ht.1]
      exact_mod_cast h

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

abbrev KuhnData (d q : ℕ) := (Fin d → Fin q) × Equiv.Perm (Fin d)

noncomputable def kuhnPoints {d q : ℕ} (a : KuhnData d q) : Finset (Fin d → ℝ) :=
  Finset.univ.image (kuhnVertex (fun i => (a.1 i).val) a.2)

@[simp] theorem coe_kuhnPoints {d q : ℕ} (a : KuhnData d q) :
    (kuhnPoints a : Set (Fin d → ℝ)) = range (kuhnVertex (fun i => (a.1 i).val) a.2) := by
  classical
  simp [kuhnPoints]

theorem kuhnPoints_card {d q : ℕ} (a : KuhnData d q) : (kuhnPoints a).card=d+1 := by
  classical
  rw [kuhnPoints,Finset.card_image_of_injective]
  · simp
  · exact (kuhnVertex_affineIndependent _ _).injective

/-- All faces of Kuhn cells whose vertices lie in the sorted region.
Cells across a cube boundary meet in common faces, not just pointwise. -/
noncomputable def sortedKuhnComplex (d q : ℕ) : Geometry.SimplicialComplex ℝ (Fin d → ℝ) := by
  classical
  refine {
    faces := {s | s.Nonempty ∧ (s : Set (Fin d → ℝ)) ⊆ sortedBox d q ∧
      ∃ a : KuhnData d q, s ⊆ kuhnPoints a}
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro s ⟨hne,hs,⟨a,ha⟩⟩
    exact ⟨hne,fun t hts ht => ⟨ht,fun _ hv => hs (hts hv),a,hts.trans ha⟩⟩
  · rintro s ⟨_,_,⟨a,ha⟩⟩
    have hh : (s : Set (Fin d → ℝ)) ⊆ range (kuhnVertex (fun i => (a.1 i).val) a.2) := by
      rw [← coe_kuhnPoints]
      exact ha
    have hi := kuhnVertex_affineIndependent (fun i => (a.1 i).val) a.2
    exact (hi.range).mono hh
  · rintro s t ⟨_,_,⟨a,ha⟩⟩ ⟨_,_,⟨b,hb⟩⟩
    have he (z : KuhnData d q) :
        (kuhnPoints z : Set (Fin d → ℝ)) =
          range (kuhnVertex (fun i => (((z.1 i).val : ℕ) : ℤ)) z.2) := by
      rw [coe_kuhnPoints]
      simp only [Int.cast_natCast]
    have hsa : (s : Set (Fin d → ℝ)) ⊆
        range (kuhnVertex (fun i => (((a.1 i).val : ℕ) : ℤ)) a.2) := he a ▸ ha
    have htb : (t : Set (Fin d → ℝ)) ⊆
        range (kuhnVertex (fun i => (((b.1 i).val : ℕ) : ℤ)) b.2) := he b ▸ hb
    exact kuhn_subfaces_inter (fun i => (a.1 i).val) (fun i => (b.1 i).val) a.2 b.2 hsa htb

theorem finite_sortedKuhnComplex (d q : ℕ) : (sortedKuhnComplex d q).faces.Finite := by
  classical
  let U := (Finset.univ : Finset (KuhnData d q)).biUnion fun a => (kuhnPoints a).powerset
  apply U.finite_toSet.subset
  rintro s ⟨_,_,⟨a,ha⟩⟩
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_powerset.mpr ha⟩

theorem sortedKuhnComplex_space {d q : ℕ} (hq : 0 < q) :
    (sortedKuhnComplex d q).space = sortedBox d q := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s,⟨_,hs,_⟩,hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_min hs (convex_sortedBox d q) hx
  · intro hx
    obtain ⟨w,π,hxcell⟩ := normalized_box_coordinates q hq x hx
    let a : KuhnData d q := (w,π)
    let w' (i : Fin d) : ℤ := (w i).val
    let B := kuhnBasis (fun i => (w i).val) π
    let weight := fun j => B.coord j x
    have hnon (j) : 0 ≤ weight j := by
      change x ∈ convexHull ℝ (range B) at hxcell
      rw [B.convexHull_eq_nonneg_coord] at hxcell
      exact hxcell j
    let J := Finset.univ.filter (fun j => 0 < weight j)
    let S := J.image B
    have hzero (j) (hj : j ∉ J) : weight j = 0 := le_antisymm (by simpa [J] using hj) (hnon j)
    have hsum : ∑ j ∈ J, weight j = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _),B.sum_coord_apply_eq_one]
      exact fun j _ hj => hzero j hj
    have hJ : J.Nonempty := by
      by_contra! h
      rw [h,Finset.sum_empty] at hsum
      norm_num at hsum
    refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨S,?_,?_⟩
    · change S.Nonempty ∧ (S : Set _) ⊆ sortedBox d q ∧ ∃ a : KuhnData d q, S ⊆ kuhnPoints a
      refine ⟨hJ.image _,?_,a,?_⟩
      · intro v hv
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
        have hcell' : x ∈ convexHull ℝ (range (kuhnVertex (fun i => (w' i : ℝ)) π)) := by
          simpa [w'] using hxcell
        have hj' : 0 < (kuhnBasis (fun i => (w' i : ℝ)) π).coord j x := by
          simpa [w',B,weight] using (Finset.mem_filter.mp hj).2
        obtain ⟨t,ht,he⟩ := positive_kuhn_vertex_is_rounded w' π x hcell' j hj'
        have hv : kuhnVertex (fun i => (w' i : ℝ)) π j ∈ sortedBox d q := he ▸ integerRound_in_sortedBox q hx ht
        change kuhnVertex (fun i => (w i).val) π j ∈ sortedBox d q
        simpa [w'] using hv
      · change J.image B ⊆ Finset.univ.image B
        exact Finset.image_subset_image (Finset.subset_univ _)
    · have hcomb : ∑ j ∈ J, weight j • B j = x := by
        rw [Finset.sum_subset (Finset.filter_subset _ _),B.linear_combination_coord_eq_self]
        intro j _ hj
        rw [hzero j hj,zero_smul]
      rw [← hcomb]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hnon j) hsum
        (fun j hj => subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩))

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

noncomputable def extendZero (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun x := Fin.cons 0 x
  map_add' u v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem extendZero_zero {d : ℕ} (x : Fin d → ℝ) : extendZero d x 0 = 0 := rfl
@[simp] theorem extendZero_succ {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    extendZero d x i.succ = x i := rfl

@[simp] theorem cumulativeExtend_castSucc {d : ℕ} (q : ℝ) (x : Fin d → ℝ) (i : Fin (d+1)) :
    cumulativeExtend q x i.castSucc = extendZero d x i := by
  simp [cumulativeExtend,extendZero]
@[simp] theorem cumulativeExtend_last {d : ℕ} (q : ℝ) (x : Fin d → ℝ) :
    cumulativeExtend q x (Fin.last (d+1)) = q := by simp [cumulativeExtend]

noncomputable def sourceChart (d : ℕ) (q : ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun i => q⁻¹ •
    (((LinearMap.proj i.succ : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) -
      LinearMap.proj i.castSucc).comp (extendZero d))

theorem sourceChart_apply {d : ℕ} (q : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    sourceChart d q x i = q⁻¹ * (extendZero d x i.succ - extendZero d x i.castSucc) := rfl

theorem prefixSum_mul_left {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (k : ℕ) :
    prefixSum (fun i => c*a i) k = c * prefixSum a k := by
  simp [prefixSum,Finset.mul_sum]

theorem sourceChart_prefix {d : ℕ} (q : ℝ) (x : Fin d → ℝ) (i : Fin (d+1)) :
    prefixSum (sourceChart d q x) i.val = q⁻¹ * extendZero d x i := by
  rw [show sourceChart d q x = fun j => q⁻¹ *
    (extendZero d x j.succ - extendZero d x j.castSucc) by rfl, prefixSum_mul_left, prefixSum_adjacent]
  simp

theorem sourceChart_bijective {d : ℕ} {q : ℝ} (hq : q ≠ 0) :
    Function.Bijective (sourceChart d q) := by
  constructor
  · intro x y he
    funext i
    have hh := sourceChart_prefix q x i.succ
    rw [he,sourceChart_prefix] at hh
    exact mul_left_cancel₀ (inv_ne_zero hq) hh.symm
  · intro y
    let x (i : Fin d) := q * prefixSum y i.succ.val
    have hx (i : Fin (d+1)) : extendZero d x i = q * prefixSum y i.val := by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [prefixSum_zero]
      · rfl
    refine ⟨x,?_⟩
    funext i
    rw [sourceChart_apply,hx,hx,Fin.val_succ,Fin.val_castSucc,prefixSum_succ _ _ i.isLt]
    simp only [Fin.eta]
    field_simp [hq]
    ring

noncomputable def sourceChartEquiv (d : ℕ) {q : ℝ} (hq : q ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofBijective (sourceChart d q) (sourceChart_bijective hq)

theorem homBary_sourceChart {d : ℕ} {q : ℝ} (hq : q ≠ 0) (x : Fin d → ℝ)
    (i : Fin (d+1)) :
    homBary d (sourceChart d q x) i = sourceDifferences q x i / q := by
  have H (j : Fin d) : homBary d (sourceChart d q x) j.castSucc =
      sourceDifferences q x j.castSucc / q := by
    rw [homBary_castSucc,sourceChart_apply,sourceDifferences,← Fin.castSucc_succ]
    simp only [cumulativeExtend_castSucc]
    ring
  refine Fin.lastCases ?_ H i
  have hsum : ∑ j : Fin (d+1), sourceDifferences q x j / q = 1 := by
    rw [← Finset.sum_div,sourceDifferences_sum,div_self hq]
  have hs := homBary_sum (sourceChart d q x)
  rw [Fin.sum_univ_castSucc] at hs hsum
  rw [show (∑ j : Fin d, homBary d (sourceChart d q x) j.castSucc) =
      ∑ j : Fin d, sourceDifferences q x j.castSucc / q from Finset.sum_congr rfl (fun j _ => H j)] at hs
  linarith

theorem cumulativeExtend_mono_sorted {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {x : Fin d → ℝ} (hx : x ∈ sortedBox d q) :
    Monotone (cumulativeExtend q x) := by
  have hm (i : Fin (d+1)) : 0 ≤ extendZero d x i ∧ extendZero d x i ≤ q := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hq
    · exact hx.2 i
  have hL : Monotone (extendZero d x) := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i
    · intro _
      exact (hm j).1
    · refine Fin.cases ?_ (fun l => ?_) j
      · intro hh
        exact ((not_le.mpr (Fin.succ_pos k)) hh).elim
      · intro hl
        exact hx.1 (Fin.succ_le_succ_iff.mp hl)
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun k => ?_) i
  · intro hi; rw [le_antisymm (Fin.le_last j) hi]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · intro _
      simpa only [cumulativeExtend_last,cumulativeExtend_castSucc] using (hm k).2
    · intro hl
      simpa only [cumulativeExtend_castSucc] using hL (Fin.castSucc_le_castSucc_iff.mp hl)

theorem sourceChart_homRegion_iff {d : ℕ} {q : ℝ} (hq : 0 < q) (x : Fin d → ℝ) :
    sourceChart d q x ∈ homRegion d ↔ x ∈ sortedBox d q := by
  constructor
  · intro hx
    have hm : Monotone (cumulativeExtend q x) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hh := hx i
      change 0 ≤ homBary d (sourceChart d q x) i at hh
      rw [homBary_sourceChart hq.ne' x i,← zero_div q] at hh
      exact sub_nonneg.mp ((div_le_div_iff_of_pos_right hq).mp hh)
    refine ⟨?_,?_⟩
    · intro i j hij
      simpa only [cumulativeExtend_castSucc,extendZero_succ] using
        hm (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
    · intro i
      have ha := hm (Fin.zero_le (Fin.castSucc i.succ))
      have hb := hm (Fin.le_last (Fin.castSucc i.succ))
      change cumulativeExtend q x (Fin.castSucc 0) ≤ _ at ha
      simpa only [cumulativeExtend_castSucc,cumulativeExtend_last,extendZero_zero,extendZero_succ] using And.intro ha hb
  · intro hx i
    rw [homBary_sourceChart hq.ne']
    exact div_nonneg (sub_nonneg.mpr (cumulativeExtend_mono_sorted hq.le hx (by
      change i.val ≤ i.val+1; omega))) hq.le

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset InnerProductSpace

/-- An affine change of coordinates transports the entire underlying
set of a geometric simplicial complex. -/
theorem affineTrace_equiv_space {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E)
    (g : F ≃ᵃ[ℝ] E) :
    (affineTrace K g.toAffineMap g.injective).space = g ⁻¹' K.space := by
  classical
  ext x
  have H (s : Finset F) : g '' convexHull ℝ (s : Set F) =
      convexHull ℝ (s.image g : Set E) := by
    change g.toAffineMap '' _ = _
    rw [g.toAffineMap.image_convexHull,Finset.coe_image]
    rfl
  constructor
  · intro hx
    obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hh : g x ∈ convexHull ℝ (s.image g : Set E) := H s ▸ mem_image_of_mem _ hxs
    change s.image g ∈ K.faces at hs
    exact K.convexHull_subset_space hs hh
  · intro hx
    obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    let t := s.image g.symm
    have ht : t.image g = s := by
      rw [show t = s.image g.symm from rfl,Finset.image_image]
      have he : (g : F → E) ∘ (g.symm : E → F) = id := funext g.apply_symm_apply
      rw [he,Finset.image_id]
    refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t,?_ ,?_⟩
    · change t.image g ∈ K.faces
      rwa [ht]
    · change g x ∈ convexHull ℝ (s : Set E) at hxs
      rw [← ht, ← H] at hxs
      obtain ⟨y,hy,hxy⟩ := hxs
      exact g.injective hxy ▸ hy

noncomputable def sourceInvChart (d : ℕ) {q : ℕ} (hq : 0 < q) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  (sourceChartEquiv d (show (q:ℝ) ≠ 0 by positivity)).symm.toAffineEquiv

theorem sourceChart_sourceInvChart {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    sourceChart d q (sourceInvChart d hq x) = x :=
  (sourceChartEquiv d (show (q:ℝ) ≠ 0 by positivity)).apply_symm_apply x

/-- The actual Section 6 style normalized lattice triangulation:
a face-to-face Kuhn grid in cumulative coordinates, carried to the simplex. -/
noncomputable def sourceGridComplex (d : ℕ) {q : ℕ} (hq : 0 < q) :
    Geometry.SimplicialComplex ℝ (Fin d → ℝ) :=
  affineTrace (sortedKuhnComplex d q) (sourceInvChart d hq).toAffineMap
    (sourceInvChart d hq).injective

theorem sourceGridComplex_finite (d : ℕ) {q : ℕ} (hq : 0 < q) :
    (sourceGridComplex d hq).faces.Finite :=
  affineTrace_finite _ _ _ (finite_sortedKuhnComplex d q)

theorem sourceGridComplex_space (d : ℕ) {q : ℕ} (hq : 0 < q) :
    (sourceGridComplex d hq).space = homRegion d := by
  rw [sourceGridComplex,affineTrace_equiv_space,sortedKuhnComplex_space hq]
  ext x
  change sourceInvChart d hq x ∈ sortedBox d q ↔ _
  rw [← sourceChart_homRegion_iff (by positivity : 0 < (q:ℝ)),sourceChart_sourceInvChart]

/-- Every top cell of the actual grid has its cumulative lifts in one
translated unit box, exactly the witness used in the mesh estimate. -/
theorem sourceGrid_top_boxes {V : Type*} [LinearOrder V]
    {d q : ℕ} (hq : 0 < q) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (w : Fin (d+1) → V)
    (hw : w ∈ regionOrderedCells (sourceGridComplex d hq)
      (sourceGridComplex_finite d hq) (d+1) e) :
    ∃ (base : Fin d → ℝ) (lift : Fin (d+1) → Fin d → ℝ),
      (∀ i j, base j ≤ lift i j ∧ lift i j ≤ base j + 1) ∧
      ∀ i j, p (w i) j = sourceDifferences q (lift i) j / q := by
  classical
  obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells _ _ _ _ _).mp hw
  have hs' : @Finset.image _ _ (Classical.decEq _) (sourceInvChart d hq) s ∈
      (sortedKuhnComplex d q).faces := by
    change s ∈ (sourceGridComplex d hq).faces at hs
    exact hs
  obtain ⟨_,_,⟨a,ha⟩⟩ := hs'
  let lift (i : Fin (d+1)) := sourceInvChart d hq (Function.invFun e (labeledFace e s hc i))
  have hm (i : Fin (d+1)) :
      ∃ x ∈ s, e x = labeledFace e s hc i ∧ lift i = sourceInvChart d hq x := by
    have hh : labeledFace e s hc i ∈ e '' (s : Set _) := range_labeledFace e s hc ▸ mem_range_self i
    obtain ⟨x,hx,he⟩ := hh
    refine ⟨x,hx,he,?_⟩
    change sourceInvChart d hq (Function.invFun e (labeledFace e s hc i)) = _
    rw [← he,Function.leftInverse_invFun e.injective x]
  refine ⟨fun i => (a.1 i).val,lift,?_,?_⟩
  · intro i j
    obtain ⟨x,hx,he,hl⟩ := hm i
    have hmem : sourceInvChart d hq x ∈ kuhnPoints a := by
      let : DecidableEq (Fin d → ℝ) := Classical.decEq _
      exact ha (Finset.mem_image_of_mem _ hx)
    have hh : sourceInvChart d hq x ∈ range (kuhnVertex (fun i => (a.1 i).val) a.2) :=
      coe_kuhnPoints a ▸ hmem
    obtain ⟨k,hk⟩ := hh
    rw [hl,← hk]
    exact kuhnVertex_in_box (fun i => (a.1 i).val) a.2 k j
  · intro i j
    obtain ⟨x,_,he,hl⟩ := hm i
    rw [← he,hp,hl,← homBary_sourceChart (by positivity : (q:ℝ) ≠ 0),sourceChart_sourceInvChart]

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset

/-- The cumulative vertices are precisely the integer points of the
sorted box, including its boundary. -/
theorem mem_sortedKuhn_vertices_iff {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    x ∈ (sortedKuhnComplex d q).vertices ↔
      x ∈ sortedBox d q ∧ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  classical
  change {x} ∈ (sortedKuhnComplex d q).faces ↔ _
  constructor
  · intro hx
    obtain ⟨_,hs,a,ha⟩ := hx
    have hu : x ∈ kuhnPoints a := ha (mem_singleton_self x)
    have h : x ∈ range (kuhnVertex (fun i => (a.1 i).val) a.2) := by
      rw [← coe_kuhnPoints]
      exact hu
    obtain ⟨j,rfl⟩ := h
    refine ⟨hs (mem_singleton_self _),fun i => ?_⟩
    simp only [kuhnVertex]
    split_ifs
    · exact ⟨(a.1 i).val + 1, by push_cast; rfl⟩
    · exact ⟨(a.1 i).val, by simp⟩
  · rintro ⟨hx,hint⟩
    obtain ⟨w,π,hxcell⟩ := normalized_box_coordinates q hq x hx
    let w' (i : Fin d) : ℤ := (w i).val
    have hxcell' : x ∈ convexHull ℝ (range (kuhnVertex (fun i => (w' i : ℝ)) π)) := by
      simpa [w'] using hxcell
    obtain ⟨j,_,hj⟩ := rounded_is_kuhn_vertex w' π x hxcell' (1/2) (by norm_num)
    have he : integerRound x (1/2) = x := by
      funext i
      obtain ⟨z,hz⟩ := hint i
      simp only [integerRound,← hz]
      have h0 := ceil_after_threshold z (r:=0) (t:=1/2) (by norm_num) (by norm_num)
      norm_num at h0
      rw [h0]
    change ({x} : Finset _).Nonempty ∧ ↑({x} : Finset (Fin d → ℝ)) ⊆ sortedBox d q ∧
      ∃ a : KuhnData d q, {x} ⊆ kuhnPoints a
    refine ⟨singleton_nonempty _, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hx, (w,π), ?_⟩
    apply Finset.singleton_subset_iff.mpr
    rw [← he, ← hj]
    change _ ∈ Finset.univ.image (kuhnVertex (fun i => ((w i).val : ℝ)) π)
    refine Finset.mem_image.mpr ⟨j, mem_univ _, ?_⟩
    simp [w']

/-- The actual grid vertices in simplex coordinates are exactly those with
integral barycentric coordinates after scaling by the grid parameter. -/
theorem mem_sourceGrid_vertices_iff {d q : ℕ} (hq : 0 < q) (y : Fin d → ℝ) :
    y ∈ (sourceGridComplex d hq).vertices ↔
      y ∈ homRegion d ∧ ∀ i, ∃ z : ℤ, (z : ℝ) = (q : ℝ) * homBary d y i := by
  classical
  let x := sourceInvChart d hq y
  have hp : (0 : ℝ) < q := by positivity
  have hn := hp.ne'
  have he : sourceChart d q x = y := sourceChart_sourceInvChart hq y
  have hm : y ∈ (sourceGridComplex d hq).vertices ↔ x ∈ (sortedKuhnComplex d q).vertices := by
    change ({y} : Finset _).image (sourceInvChart d hq).toAffineMap ∈
      (sortedKuhnComplex d q).faces ↔ {x} ∈ (sortedKuhnComplex d q).faces
    simp [x]
  rw [hm, mem_sortedKuhn_vertices_iff hq, ← sourceChart_homRegion_iff hp, he]
  apply and_congr_right'
  constructor
  · intro hx i
    have H (j : Fin (d+2)) : ∃ z : ℤ, (z : ℝ) = cumulativeExtend q x j := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · exact ⟨q, by simp [cumulativeExtend]⟩
      · refine Fin.cases ?_ (fun l => ?_) k
        · exact ⟨0, by simp [cumulativeExtend]⟩
        · simpa [← Fin.castSucc_succ] using hx l
    obtain ⟨a,ha⟩ := H i.succ
    obtain ⟨b,hb⟩ := H i.castSucc
    refine ⟨a-b, ?_⟩
    rw [Int.cast_sub, ha, hb, ← he, homBary_sourceChart hn]
    rw [mul_div_cancel₀ _ hn]
    rfl
  · intro hi i
    choose z hz using hi
    let s := Finset.univ.filter (fun j : Fin d => j.val < i.succ.val)
    refine ⟨∑ j ∈ s, z j.castSucc, ?_⟩
    rw [Int.cast_sum]
    simp_rw [hz,homBary_castSucc]
    rw [← Finset.mul_sum]
    change (q : ℝ) * prefixSum y i.succ.val = _
    rw [← he,sourceChart_prefix,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    rfl

end KiwiLean.Wave4_5

#print axioms KiwiLean.Wave4_5.sourceGridComplex_space
#print axioms KiwiLean.Wave4_5.mem_sourceGrid_vertices_iff
