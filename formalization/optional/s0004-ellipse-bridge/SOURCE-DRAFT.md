# S0004 coordinate-box / ordinary-AF continuation: explicitly unchecked Lean source

Read [the bridge handoff](../../S0004-ELLIPSE-AF-BRIDGE-DRAFT.md) for precise scope, attribution, dependencies, and what is strictly verified. This Markdown archive records **our local source drafts only**, not the third-party source or a verification claim; no badges. Sources under `optional/s0004-ellipse-bridge/` are standalone module roots for an isolated test with pinned XTT and Kiwi dependencies.

## `KiwiLean/S0004/OrderedSubset.lean`

```lean
import KiwiLean.S0004.Projection
import Mathlib.Data.Finset.Sort

/-! Choose the ordered coarse knot sequence explicitly for any finite subset.
No choice of an increasing parametrization, or proof that it exists, is left to
the caller of the projection theorem. -/
namespace KiwiLean.S0004
open Set
variable {m : ℕ}

/-- Index the sampled endpoints and selected interior positions in order,
continuing monotonically beyond the right endpoint for the chain API. -/
noncomputable def selectedIndex (s : Finset (Fin m)) : ℕ → ℕ
  | 0 => 0
  | r+1 => if h : r<s.card then (s.orderEmbOfFin rfl ⟨r,h⟩).val+1 else m+1+(r-s.card)

lemma selectedIndex_strictMono (s : Finset (Fin m)) : StrictMono (selectedIndex s) := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r with
  | zero => simp only [selectedIndex]; split <;> omega
  | succ r =>
    by_cases h : r<s.card
    · by_cases h' : r+1<s.card
      · have ho := (s.orderEmbOfFin rfl).strictMono (show (⟨r,h⟩ : Fin s.card) < ⟨r+1,h'⟩ by exact Nat.lt_succ_self _)
        change ((s.orderEmbOfFin rfl) ⟨r,h⟩).val < ((s.orderEmbOfFin rfl) ⟨r+1,h'⟩).val at ho
        simpa only [selectedIndex,dite_eq_left h,dite_eq_left h',Nat.add_lt_add_iff_right] using ho
      · simp only [selectedIndex,dite_eq_left h,dite_eq_right h']
        have ht := (s.orderEmbOfFin rfl ⟨r,h⟩).isLt
        omega
    · have h' : ¬r+1<s.card := by omega
      simp only [selectedIndex,dite_eq_right h,dite_eq_right h']; omega

@[simp] lemma selectedIndex_last (s : Finset (Fin m)) : selectedIndex s (s.card+1)=m+1 := by
  simp [selectedIndex]

@[simp] lemma selectedIndex_interior (s : Finset (Fin m)) (i : Fin s.card) :
    selectedIndex s (i.val+1) = (s.orderEmbOfFin rfl i).val+1 := by
  simp [selectedIndex,i.isLt]

/-- Actual sorted restricted chain. As a `Set` of height coordinates it can be
measured directly, even for the empty selection and collapsed ceilings. -/
noncomputable def selectedChain (x : ℕ → ℝ) (U : Fin m → ℝ) (s : Finset (Fin m)) : Set (Fin s.card → ℝ) :=
  PolygonalPoly (x ∘ selectedIndex s) (fun i => U (s.orderEmbOfFin rfl i))

/-- All input data are common endpoint knots, the full ceiling, and the subset.
Both inclusions of the *actual* coordinate projection now follow with no lifting
or coarse-parametrization assumptions. -/
theorem selectedChain_eq_image (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hU : ConcaveChain x U) (s : Finset (Fin m)) :
    (fun y : Fin m → ℝ => fun i : Fin s.card => y (s.orderEmbOfFin rfl i)) '' PolygonalPoly x U =
      selectedChain x U s := by
  apply polygonalPoly_project x (x ∘ selectedIndex s) hx (hx.comp (selectedIndex_strictMono s))
    (s.orderEmbOfFin rfl) rfl _ _ U hU₀ hU
  · simp
  · intro j; simp

#print axioms selectedChain_eq_image
end KiwiLean.S0004
```

## `KiwiLean/S0004/SubsetVolume.lean`

```lean
import KiwiLean.S0004.Projection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.EquivFin

/-! True coordinate projection volumes indexed by finite subsets of the original
knots. All re-enumerations preserve product Lebesgue volume. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped Pointwise
variable {ι κ : Type*}

/-- The linear coordinate restriction, with a chosen enumeration. -/
noncomputable def restrictMap (e : κ → ι) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun y := fun j => y (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma continuous_restrictMap (e : κ → ι) : Continuous (restrictMap e) :=
  continuous_pi fun j => continuous_apply (e j)

/-- Volume of the orthogonal coordinate projection, with product Lebesgue measure
on precisely the retained coordinates (the empty projection lives in dimension zero). -/
noncomputable def projectionMass (K : Set (ι → ℝ)) (s : Finset ι) : ℝ :=
  volume.real (restrictMap (Subtype.val : s → ι) '' K)

lemma projectionMass_enum [Fintype κ] (s : Finset ι) (e : κ ≃ s) (K : Set (ι → ℝ)) :
    volume.real (restrictMap (fun j => (e j).val) '' K) = projectionMass K s := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e
  have hE : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  have he (y : ι → ℝ) : E (restrictMap (fun j => (e j).val) y) = restrictMap Subtype.val y := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    exact MeasurableEquiv.piCongrLeft_apply_apply e _ j
  have hI : E '' (restrictMap (fun j => (e j).val) '' K) = restrictMap Subtype.val '' K := by
    rw [Set.image_image]
    simp only [he]
  rw [projectionMass,← hI,measureReal_def,measureReal_def,E.image_eq_preimage_symm,hE.symm.measure_preimage_equiv]

lemma projectionMass_univ [Fintype ι] (K : Set (ι → ℝ)) :
    projectionMass K Finset.univ = volume.real K := by
  let e : ι ≃ (Finset.univ : Finset ι) :=
    ⟨fun i => ⟨i,Finset.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [← projectionMass_enum Finset.univ e K]
  change volume.real (id '' K) = _
  rw [Set.image_id]

variable [DecidableEq ι]

/-- Enumerate `insert i s` with the newly inserted coordinate in position zero
and any given enumeration of `s` as the tail. -/
noncomputable def insertEnumeration {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s)
    (e : Fin n ≃ s) : Fin (n+1) ≃ ↥(insert i s) := by
  let f : Fin (n+1) → ↥(insert i s) := Fin.cons ⟨i,Finset.mem_insert_self ..⟩
    (fun j => ⟨(e j).val,Finset.mem_insert_of_mem (e j).property⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j k
    refine Fin.cases ?_ (fun u => ?_) j <;> refine Fin.cases ?_ (fun v => ?_) k
    · intro _; rfl
    · intro hh
      have H : i = (e v).val := congrArg Subtype.val hh
      exact (hi (H ▸ (e v).property)).elim
    · intro hh
      have H : (e u).val = i := congrArg Subtype.val hh
      exact (hi (H ▸ (e u).property)).elim
    · intro hh
      have H : (e u).val = (e v).val := congrArg (fun z : ↥(insert i s) => z.val) hh
      exact congrArg Fin.succ (e.injective (Subtype.ext H))
  · rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨0,rfl⟩
    · refine ⟨(e.symm ⟨j,hj⟩).succ,Subtype.ext ?_⟩
      change (e (e.symm ⟨j,hj⟩)).val = j
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)

@[simp] lemma insertEnumeration_zero {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s) (e : Fin n ≃ s) :
    ((insertEnumeration s i hi e) 0).val = i := rfl

@[simp] lemma insertEnumeration_succ {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s) (e : Fin n ≃ s) (j : Fin n) :
    ((insertEnumeration s i hi e) j.succ).val = (e j).val := rfl

variable {m k : ℕ}

/-- The profile that appears in the coordinate-square coefficient is exactly
chain volume, not the volume of some larger projection. -/
theorem projectionMass_polygonal (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (s : Finset (Fin m)) (e : Fin k ≃ s) (ha : x' 0=x 0) (hb : x' (k+1)=x (m+1))
    (hsite : ∀ i : Fin k, x' (i.val+1)=x ((e i).val.val+1)) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) (hU : ConcaveChain x U) :
    projectionMass (PolygonalPoly x U) s = volume.real (PolygonalPoly x' (fun i => U (e i).val)) := by
  rw [← projectionMass_enum s e]
  exact congrArg volume.real (polygonalPoly_project x x' hx hx' (fun i => (e i).val) ha hb hsite U hU₀ hU)

#print axioms projectionMass_polygonal
end KiwiLean.S0004
```

## `KiwiLean/S0004/ConvexChainBody.lean`

```lean
import KiwiLean.S0004.ChainGeometry
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Realize the actual polygonal chains as compact convex Euclidean bodies,
with the correct Lebesgue volume, Minkowski addition, and positive dilations.
This is the input type used by the ordinary Alexandrov–Fenchel inequality. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped BigOperators Pointwise

variable {ι : Type*} [Fintype ι]

lemma neighbor_smul (A : ι → ι → ℝ) (c : ℝ) (y : ι → ℝ) (i : ι) :
    neighbor A (c • y) i = c * neighbor A y i := by
  simp only [neighbor,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma chainPoly_isClosed (A : ι → ι → ℝ) (U : ι → ℝ) : IsClosed (ChainPoly A U) := by
  have he : ChainPoly A U = ⋂ i, {z : ι → ℝ | 0 ≤ z i} ∩ {z | z i ≤ U i} ∩
      {z | neighbor A z i ≤ z i} := by
    ext z
    simp only [ChainPoly,mem_ofPred_eq,mem_iInter,mem_inter_iff,and_assoc]
  rw [he]
  exact isClosed_iInter fun i => ((isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter
    (isClosed_le (continuous_neighbor A i) (continuous_apply i))

lemma chainPoly_isCompact (A : ι → ι → ℝ) (U : ι → ℝ) : IsCompact (ChainPoly A U) :=
  (isCompact_Icc (α := ι → ℝ) (a := 0) (b := U)).of_isClosed_subset (chainPoly_isClosed A U)
    (fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1⟩)

lemma chainPoly_convex (A : ι → ι → ℝ) (U : ι → ℝ) : Convex ℝ (ChainPoly A U) := by
  intro y hy z hz c d hc hd hcd i
  have hlin : neighbor A (c • y + d • z) i = c*neighbor A y i + d*neighbor A z i := by
    rw [neighbor_add,neighbor_smul,neighbor_smul]
  refine ⟨add_nonneg (mul_nonneg hc (hy i).1) (mul_nonneg hd (hz i).1),?_,?_⟩
  · change c*y i+d*z i ≤ U i
    calc
      _ ≤ c*U i+d*U i := add_le_add (mul_le_mul_of_nonneg_left (hy i).2.1 hc)
        (mul_le_mul_of_nonneg_left (hz i).2.1 hd)
      _ = _ := by rw [← add_mul,hcd,one_mul]
  · rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy i).2.2 hc) (mul_le_mul_of_nonneg_left (hz i).2.2 hd)

lemma zero_mem_chainPoly (A : ι → ι → ℝ) {U : ι → ℝ} (hU : ∀ i, 0 ≤ U i) :
    (0 : ι → ℝ) ∈ ChainPoly A U := by
  intro i
  refine ⟨le_rfl,hU i,?_⟩
  simp [neighbor]

lemma smul_mem_chainPoly (A : ι → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) {U y : ι → ℝ}
    (hy : y ∈ ChainPoly A U) : c • y ∈ ChainPoly A (c • U) := by
  intro i
  refine ⟨mul_nonneg hc (hy i).1,mul_le_mul_of_nonneg_left (hy i).2.1 hc,?_⟩
  rw [neighbor_smul]
  exact mul_le_mul_of_nonneg_left (hy i).2.2 hc

lemma chainPoly_smul_pos (A : ι → ι → ℝ) {c : ℝ} (hc : 0 < c) (U : ι → ℝ) :
    ChainPoly A (c • U) = c • ChainPoly A U := by
  ext y
  constructor
  · intro hy
    have H := smul_mem_chainPoly A (inv_nonneg.mpr hc.le) hy
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at H
    exact ⟨c⁻¹ • y,H,by change c • (c⁻¹ • y) = y; rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]⟩
  · rintro ⟨z,hz,rfl⟩
    exact smul_mem_chainPoly A hc.le hz

variable {m : ℕ}

/-- The true chain body in Euclidean space, with the product-coordinate set
transported by the canonical volume-preserving isomorphism. -/
noncomputable def polygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : ConvexBody (EuclideanSpace ℝ (Fin m)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  refine ⟨e '' PolygonalPoly x U,?_,?_,?_⟩
  · rw [polygonalPoly_eq hx]
    exact (chainPoly_convex _ _).linear_image e.toLinearMap
  · rw [polygonalPoly_eq hx]
    exact (chainPoly_isCompact _ _).image e.toLinearMap.continuous_of_finiteDimensional
  · rw [polygonalPoly_eq hx]
    exact ⟨e 0,0,zero_mem_chainPoly _ hU,rfl⟩

theorem volume_polygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : volume (↑(polygonalBody x hx U hU) : Set (EuclideanSpace ℝ (Fin m))) = volume (PolygonalPoly x U) := by
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin m)
  change volume (e '' PolygonalPoly x U) = _
  rw [e.image_eq_preimage_symm,he.symm.measure_preimage_equiv]

theorem polygonalBody_add (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) (hV₀ : ∀ i, 0 ≤ V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    polygonalBody x hx (U+V) (fun i => add_nonneg (hU₀ i) (hV₀ i)) =
      polygonalBody x hx U hU₀ + polygonalBody x hx V hV₀ := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  change (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm '' PolygonalPoly x (U+V) = _
  rw [polygonalPoly_add hx hU₀ hV₀ hU hV]
  exact Set.image_add _

theorem polygonalBody_smul_pos (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) {c : ℝ} (hc : 0<c) :
    polygonalBody x hx (c • U) (fun i => mul_nonneg hc.le (hU₀ i)) = c • polygonalBody x hx U hU₀ := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_smul]
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  change e '' PolygonalPoly x (c • U) = c • (e '' PolygonalPoly x U)
  rw [polygonalPoly_eq hx,polygonalPoly_eq hx,chainPoly_smul_pos _ hc]
  exact image_smul_set e c _

#print axioms volume_polygonalBody
#print axioms polygonalBody_add
#print axioms polygonalBody_smul_pos

end KiwiLean.S0004
```

## `KiwiLean/S0004/AFInterpolation.lean`

```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the adjacent Alexandrov–Fenchel inequalities to the full multiplicative
interpolation of endpoint mixed volumes. Positivity is an explicit hypothesis:
nonnegative log-concave sequences by themselves may have internal zero gaps. -/
namespace KiwiLean.S0004

open scoped BigOperators

/-- A common positive scale fits finitely many nonnegative rows below strictly
positive ceilings. The expression works on an empty index set as well. -/
theorem exists_positive_common_scale {ι : Type*} [Fintype ι] (w U : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hU : ∀ i, 0<U i) :
    ∃ c : ℝ, 0<c ∧ ∀ i, w i * c < U i := by
  let B : ℝ := 1 + ∑ j, w j / U j
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => div_nonneg (hw j) (hU j).le)
  refine ⟨B⁻¹,inv_pos.mpr hB,fun i => ?_⟩
  have hi : w i / U i ≤ ∑ j, w j / U j :=
    Finset.single_le_sum (f:=fun j => w j / U j) (fun j _ => div_nonneg (hw j) (hU j).le) (Finset.mem_univ _)
  have H := (div_lt_iff₀ (hU i)).mp (show w i / U i < B by dsimp [B]; linarith)
  rw [← div_eq_mul_inv,div_lt_iff₀ hB,mul_comm]
  exact H

/-- The sublevel minimum of a positive finite log-concave sequence is attained
at an endpoint. Its leftmost global minimizer cannot sit strictly below both ends. -/
lemma logConcave_endpoint_min (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {t : ℝ} (h0 : t ≤ a 0) (hm : t ≤ a m) (k : ℕ) (hk : k≤m) : t ≤ a k := by
  classical
  by_contra! hbad
  obtain ⟨i,hi,hmin⟩ := (Finset.range (m+1)).exists_min_image a ⟨0,by simp⟩
  have he : ∃ n, n ≤ m ∧ a n = a i := ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),rfl⟩
  let j := Nat.find he
  have hj : j ≤ m ∧ a j = a i := Nat.find_spec he
  have hJ (n : ℕ) (hn : n≤m) : a j ≤ a n := hj.2.trans_le (hmin n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hlow : a j < t := (hJ k hk).trans_lt hbad
  have hjne : j ≠ 0 := by intro h; rw [h] at hlow; exact hlow.not_ge h0
  have hjm : j < m := lt_of_le_of_ne hj.1 (by intro h; rw [h] at hlow; exact hlow.not_ge hm)
  have hneq : a (j-1) ≠ a j := by
    intro H
    exact (Nat.find_min he (show j-1<j by omega)) ⟨by omega,H.trans hj.2⟩
  have hprev : a j < a (j-1) := lt_of_le_of_ne (hJ (j-1) (by omega)) hneq.symm
  have hnext := hJ (j+1) (by omega)
  have contrad : a j*a j < a (j-1)*a (j+1) :=
    (mul_lt_mul_of_pos_right hprev (ha _ hj.1)).trans_le
      (mul_le_mul_of_nonneg_left hnext (ha (j-1) (by omega)).le)
  have H := hAF (j-1) (by omega)
  rw [show j-1+2=j+1 by omega,show j-1+1=j by omega,pow_two] at H
  exact contrad.not_ge H

/-- A positive log-concave sequence dominates every geometric sequence below
its two endpoints. This uses only adjacent inequalities, never a global AF assumption. -/
theorem logConcave_geometric_bound (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {t q : ℝ} (hq : 0<q) (h0 : t ≤ a 0) (hm : t*q^m ≤ a m) (k : ℕ) (hk : k≤m) :
    t*q^k ≤ a k := by
  let v (i : ℕ) := a i / q^i
  have hv (i : ℕ) (hi : i≤m) : 0<v i := div_pos (ha i hi) (pow_pos hq _)
  have hV (i : ℕ) (hi : i+2≤m) : v i * v (i+2) ≤ v (i+1)^2 := by
    change (a i / q^i)*(a (i+2)/q^(i+2)) ≤ (a (i+1)/q^(i+1))^2
    rw [div_mul_div_comm,div_pow]
    have he : q^i * q^(i+2) = (q^(i+1))^2 := by simp only [pow_succ]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (hAF i hi) (sq_nonneg _)
  have h := logConcave_endpoint_min v m hv hV (show t ≤ v 0 by simpa [v] using h0)
    ((le_div_iff₀ (pow_pos hq m)).mpr hm) k hk
  exact (le_div_iff₀ (pow_pos hq k)).mp h

/-- The geometric lower bound with the actual `m`th roots at the two ends,
ready for the binomial mixed-volume expansion. -/
theorem adjacent_AF_interpolation (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {A B : ℝ} (hA : 0<A) (hB : 0<B) (h0 : A^m ≤ a 0) (hm : B^m ≤ a m)
    (k : ℕ) (hk : k≤m) : A^(m-k)*B^k ≤ a k := by
  have qpos := div_pos hB hA
  have cancel (n : ℕ) : A^n*(B/A)^n = B^n := by
    rw [← mul_pow,mul_comm A (B/A),div_mul_cancel₀ B hA.ne']
  have H := logConcave_geometric_bound a m ha hAF qpos h0 (by rw [cancel]; exact hm) k hk
  calc
    _ = A^(m-k)*(A^k*(B/A)^k) := by rw [cancel]
    _ = A^m*(B/A)^k := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
    _ ≤ _ := H

#print axioms logConcave_geometric_bound
#print axioms adjacent_AF_interpolation

end KiwiLean.S0004
```

## `KiwiLean/S0004/SelectedCluster.lean`

```lean
import KiwiLean.S0004.OrderedSubset
import KiwiLean.S0004.ClusterAveraging
import Mathlib.MeasureTheory.Constructions.Pi

/-! S0004 §4: consume the individual-chain DCT on *every* complementary pair
of actual restricted knots of one physical cluster. Pure assignments vanish
after the common normalization, and the same normalization works for every
mixed assignment. No black-box limit for the summed assignment profile. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The ceiling seen in the common endpoint sample space. Weak inequalities
allow boundary endpoint draws as well as a zero limiting clearance. -/
structure ClusterCeiling (m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (B : ℝ) where
  sample : ℝ → Ω → Fin m → ℝ
  limit : Ω → ℝ
  meas (e : ℝ) (i : Fin m) : Measurable (fun ω => sample e ω i)
  bounds : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ω i, 0 ≤ sample e ω i ∧ sample e ω i ≤ B
  limit_nonneg (ω : Ω) : 0 ≤ limit ω
  conv (ω : Ω) (i : Fin m) : Tendsto (fun e => sample e ω i) (𝓝[>] (0:ℝ)) (𝓝 (limit ω))

variable {k m : ℕ}

/-- The full cluster has `k+2` points and the sorted offsets are precisely
`0,1,...,k+1`. One arbitrary strictly ordered offset sequence is enough to get
a strict open set, so no search over offsets is needed. -/
def uniformCluster (k : ℕ) (a s b e : ℝ) : ℕ → ℝ :=
  clusterSites (k+1) a s b e (fun j => (j:ℝ))

def selectedMass (x : ℕ → ℝ) (U : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  volume.real (selectedChain x U S)

lemma selectedMass_empty (x : ℕ → ℝ) (U : Fin m → ℝ) : selectedMass x U ∅ = 1 := by
  let : IsEmpty (Fin (∅ : Finset (Fin m)).card) := by
    change IsEmpty (Fin 0)
    infer_instance
  have H : selectedChain x U ∅ = Set.univ := by
    ext z
    simp [selectedChain,PolygonalPoly,ConcaveChain]
  rw [selectedMass,H,measureReal_def,Measure.volume_pi_eq_dirac (0 : Fin (∅ : Finset (Fin m)).card → ℝ)]
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _),ENNReal.toReal_one]

/-- `offset S j` is the actual full-cluster index of the `j`th selected point. -/
def selectedOffset (S : Finset (Fin m)) (j : ℕ) : ℝ := (selectedIndex S (j+1) : ℝ)-1

lemma selectedOffset_strictMono (S : Finset (Fin m)) : StrictMono (selectedOffset S) := by
  intro i j hij
  have h := (selectedIndex_strictMono S) (Nat.succ_lt_succ hij)
  unfold selectedOffset
  exact sub_lt_sub_right (Nat.cast_lt.mpr h) _

/-- The extension beyond the right endpoint has been chosen consistently in
both definitions, so in fact the entire knot maps, not just used knots, agree. -/
lemma select_uniformCluster (S : Finset (Fin (k+2))) (r : ℕ) (hr : S.card=r+1) (a s b e : ℝ) :
    uniformCluster k a s b e ∘ selectedIndex S = clusterSites r a s b e (selectedOffset S) := by
  funext j
  cases j with
  | zero => simp [uniformCluster,selectedIndex,clusterSites_left]
  | succ j =>
    by_cases hj : j<S.card
    · have hJ : j≤r := by omega
      let i : Fin S.card := ⟨j,hj⟩
      let p := S.orderEmbOfFin rfl i
      have hp : p.val≤k+1 := by have H := p.isLt; omega
      change clusterSites (k+1) a s b e (fun n => (n:ℝ)) (selectedIndex S (j+1)) = _
      have H : selectedIndex S (j+1) = p.val+1 := by simp [p,i,selectedIndex,hj]
      rw [H,clusterSites_mid _ _ _ _ _ _ hp,clusterSites_mid _ _ _ _ _ _ hJ]
      simp [selectedOffset,H]
    · have hm : ¬ j+1≤r+1 := by omega
      have hn : ¬ k+2+1+(j-S.card)≤k+1+1 := by omega
      have hR : selectedIndex S (j+1) = k+2+1+(j-S.card) := by simp [selectedIndex,hj]
      change clusterSites (k+1) a s b e (fun n => (n:ℝ)) (selectedIndex S (j+1)) = _
      have hf : ¬k+2+1+(j-S.card)=0 := by omega
      simp only [hR,clusterSites,Nat.succ_ne_zero,hf,hm,hn,ite_false]
      rw [Nat.cast_add,Nat.cast_sub (by omega : S.card ≤ j),hr]
      push_cast
      ring

/-- The `Fin` cast comes only from spelling a nonempty cardinal as a successor.
The chain measure stays in precisely the original selected coordinates. -/
lemma selectedMass_cast (S : Finset (Fin m)) {p : ℕ} (h : S.card=p) (x : ℕ → ℝ) (U : Fin m → ℝ) :
    selectedMass x U S = volume.real (PolygonalPoly (x ∘ selectedIndex S)
      (fun i : Fin p => U (S.orderEmbOfFin rfl (Fin.cast h.symm i)))) := by
  subst p
  rfl

lemma selectedMass_cluster (S : Finset (Fin (k+2))) (r : ℕ) (hr : S.card=r+1)
    (a s b e : ℝ) (U : Fin (k+2) → ℝ) :
    selectedMass (uniformCluster k a s b e) U S =
      volume.real (PolygonalPoly (clusterSites r a s b e (selectedOffset S))
        (fun i : Fin (r+1) => U (S.orderEmbOfFin rfl (Fin.cast hr.symm i)))) := by
  exact (selectedMass_cast S hr _ _).trans (by rw [select_uniformCluster S r hr])

def selectedWeight (S : Finset (Fin m)) (a s b : ℝ) : ℝ :=
  clusterCoeff (S.card-1) a s b (selectedOffset S)

lemma selectedWeight_pos (S : Finset (Fin m)) {a s b : ℝ} (has : a<s) (hsb : s<b) :
    0 < selectedWeight S a s b := clusterCoeff_pos _ has hsb _ (selectedOffset_strictMono S)

/-- The full surviving polynomial contribution has degree exactly the total
number of points; the extra powers from a pure chain will vanish instead. -/
lemma integral_selected_pair_cluster (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b B : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B)
    (U V : ClusterCeiling (k+2) Ω B) (S : Finset (Fin (k+2)))
    (hS : S.Nonempty) (hT : Sᶜ.Nonempty) :
    Tendsto (fun e => ∫ ω, (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
      selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ) / e^k ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω, selectedWeight S a s b * U.limit ω^S.card *
        (selectedWeight Sᶜ a s b * V.limit ω^Sᶜ.card) ∂μ)) := by
  let r := S.card-1
  let t := Sᶜ.card-1
  have hr : S.card=r+1 := by dsimp [r]; have H := Finset.card_pos.mpr hS; omega
  have ht : Sᶜ.card=t+1 := by dsimp [t]; have H := Finset.card_pos.mpr hT; omega
  have hrt : k=r+t := by have H := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at H; omega
  let u := fun e (ω : Ω) (i : Fin (r+1)) => U.sample e ω (S.orderEmbOfFin rfl (Fin.cast hr.symm i))
  let v := fun e (ω : Ω) (i : Fin (t+1)) => V.sample e ω (Sᶜ.orderEmbOfFin rfl (Fin.cast ht.symm i))
  have H := integral_product_cluster_limit μ r t has hsb hB (selectedOffset S) (selectedOffset Sᶜ)
    (selectedOffset_strictMono _) (selectedOffset_strictMono _) u v U.limit V.limit
    (fun e i => U.meas e _) (fun e i => V.meas e _)
    (U.bounds.mono fun e H ω i => H ω _) (V.bounds.mono fun e H ω i => H ω _)
    U.limit_nonneg V.limit_nonneg (fun ω i => U.conv ω _) (fun ω i => V.conv ω _)
  have Hf (e : ℝ) (ω : Ω) : (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
      selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ)/e^k =
      volume.real (PolygonalPoly (clusterSites r a s b e (selectedOffset S)) (u e ω)) / e^r *
      (volume.real (PolygonalPoly (clusterSites t a s b e (selectedOffset Sᶜ)) (v e ω)) / e^t) := by
    rw [selectedMass_cluster S r hr,selectedMass_cluster Sᶜ t ht,div_mul_div_comm,← pow_add,← hrt]
  simp_rw [Hf]
  change Tendsto _ _ (𝓝 (∫ ω, clusterCoeff r a s b (selectedOffset S)*U.limit ω^S.card *
    (clusterCoeff t a s b (selectedOffset Sᶜ)*V.limit ω^Sᶜ.card) ∂μ))
  simpa only [← hr,← ht] using H

/-- The common `e^(m-2)` normalization sends a true full chain to zero.
No lower bound on the limiting ceiling is assumed. -/
lemma integral_selected_full_vanish (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b B : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B) (U : ClusterCeiling (k+2) Ω B) :
    Tendsto (fun e => ∫ ω, selectedMass (uniformCluster k a s b e) (U.sample e ω) Finset.univ / e^k ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let S : Finset (Fin (k+2)) := Finset.univ
  have hc : S.card=(k+1)+1 := by simp [S]
  let u := fun e (ω : Ω) (i : Fin ((k+1)+1)) => U.sample e ω (S.orderEmbOfFin rfl (Fin.cast hc.symm i))
  have H := integral_scaled_polygonalPoly_limit μ (k+1) has hsb hB (selectedOffset S) (selectedOffset_strictMono S)
    u U.limit (fun e i => U.meas e _) (U.bounds.mono fun e H ω i => H ω _) U.limit_nonneg (fun ω i => U.conv ω _)
  have he : Tendsto (fun e :ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have H0 := he.mul H
  rw [zero_mul] at H0
  apply H0.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  change e*(volume.real (PolygonalPoly _ (u e ω))/e^(k+1)) = selectedMass _ _ S/e^k
  rw [selectedMass_cluster S (k+1) hc,pow_succ]
  have hne : e ≠ 0 := (Set.mem_Ioi.mp he).ne'
  dsimp only [u]
  field_simp [hne]

/-- Profile of the endpoint-averaged assignment sum, written as a finite sum of
integrals. This presentation is literally valid prior to grouping pure cases. -/
def averagedCluster (μ : Measure Ω) (k : ℕ) (a s b B : ℝ)
    (U V : ClusterCeiling (k+2) Ω B) (e : ℝ) : ℝ :=
  ∑ S : Finset (Fin (k+2)), ∫ ω, (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
    selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ) / e^k ∂μ

/-- Transparent all-subset/fixed-scale assembly, including both pure chains. -/
theorem tendsto_averagedCluster (μ : Measure Ω) [IsFiniteMeasure μ] {a s b B : ℝ}
    (has : a<s) (hsb : s<b) (hB : 0≤B) (U V : ClusterCeiling (k+2) Ω B) :
    Tendsto (averagedCluster μ k a s b B U V) (𝓝[>] (0:ℝ))
    (𝓝 (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (k+2)) => S.Nonempty ∧ Sᶜ.Nonempty),
      ∫ ω, selectedWeight S a s b * U.limit ω^S.card * (selectedWeight Sᶜ a s b * V.limit ω^Sᶜ.card) ∂μ)) := by
  classical
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro S _
  by_cases h : S.Nonempty ∧ Sᶜ.Nonempty
  · rw [ite_eq_left h]
    exact integral_selected_pair_cluster μ has hsb hB U V S h.1 h.2
  · rw [ite_eq_right h]
    by_cases he : S=∅
    · subst S
      simpa only [Finset.compl_empty,selectedMass_empty,one_mul] using integral_selected_full_vanish μ has hsb hB V
    · have hc : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hT => h ⟨Finset.nonempty_iff_ne_empty.mpr he,hT⟩)
      have hu : S=Finset.univ := by simpa using congrArg (fun t : Finset (Fin (k+2)) => tᶜ) hc
      subst S
      simpa only [Finset.compl_univ,selectedMass_empty,mul_one] using integral_selected_full_vanish μ has hsb hB U

#print axioms tendsto_averagedCluster
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004BoxAxis.lean`

```lean
import KiwiLean.S0004.SubsetVolume
import AFEquality.Extrusion

/-! True projection-volume recurrences for Minkowski addition of a coordinate
segment. The extrusion theorem used below is by Julius Chandler (XTT), from
AFEquality at 35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5 (Apache-2.0).
This bridge is written in the campaign's source port to keep dependencies explicit. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

noncomputable def axisMap (i : ι) : ℝ →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.toSpanSingleton ℝ _ (Pi.single i (1 : ℝ))

omit [Fintype ι] in
@[simp] lemma axisMap_apply (i : ι) (r : ℝ) (j : ι) : axisMap i r j = if j=i then r else 0 := by
  change r * (Pi.single i (1 : ℝ) : ι → ℝ) j = _
  rw [Pi.single_apply]
  split <;> simp

noncomputable def coordinateSegment (i : ι) (r : ℝ≥0) : ConvexBody (ι → ℝ) :=
  ⟨axisMap i '' Icc 0 (r:ℝ),(convex_Icc ..).linear_image _,
    isCompact_Icc.image (axisMap i).continuous_of_finiteDimensional,
    (nonempty_Icc.mpr r.2).image _⟩

noncomputable def coordBody (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) : Body n := by
  let E := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (restrictMap e)
  exact ⟨E '' (K : Set _),K.convex.linear_image _,K.isCompact.image E.continuous_of_finiteDimensional,
    K.nonempty.image _⟩

omit [DecidableEq ι] in
lemma bodyVolume_coordBody (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) :
    bodyVolume (coordBody e K) = volume.real (restrictMap e '' (K : Set _)) := by
  let E := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving E volume volume := PiLp.volume_preserving_toLp _
  change (volume ((fun y => E (restrictMap e y)) '' (K : Set _))).toReal = _
  rw [← Set.image_image,E.image_eq_preimage_symm,he.symm.measure_preimage_equiv]
  rfl

omit [DecidableEq ι] in
lemma coordBody_add (e : Fin n → ι) (K L : ConvexBody (ι → ℝ)) :
    coordBody e (K+L) = coordBody e K + coordBody e L := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  exact Set.image_add (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (restrictMap e)))

omit [DecidableEq ι] in
lemma project_coordBody_cons (i : ι) (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) :
    Extrusion.project 0 (coordBody (Fin.cons i e) K) = coordBody e K := by
  apply SetLike.coe_injective
  change Extrusion.dropCoordinate 0 '' ((fun y => WithLp.toLp 2 (restrictMap (Fin.cons i e) y)) '' (K : Set _)) = _
  rw [Set.image_image]
  rfl

lemma coordBody_cons_segment (i : ι) (e : Fin n → ι) (he : ∀ j, e j ≠ i) (r : ℝ≥0) :
    coordBody (Fin.cons i e) (coordinateSegment i r) = Extrusion.axisSegment 0 r := by
  apply SetLike.coe_injective
  change (fun y => WithLp.toLp 2 (restrictMap (Fin.cons i e) y)) '' (axisMap i '' Icc 0 (r:ℝ)) = _
  rw [Set.image_image]
  change (fun t => WithLp.toLp 2 (restrictMap (Fin.cons i e) (axisMap i t))) '' Icc 0 (r:ℝ) =
    (fun t => t • PiLp.single 2 0 (1:ℝ)) '' Icc 0 (r:ℝ)
  have hh (t : ℝ) : WithLp.toLp 2 (restrictMap (Fin.cons i e) (axisMap i t)) =
      t • PiLp.single 2 0 (1:ℝ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change axisMap i t i = t * (PiLp.single 2 0 (1:ℝ) : Space (n+1)) 0
      rw [PiLp.single_eq_same,mul_one,axisMap_apply,ite_eq_left rfl]
    · change axisMap i t (e j) = t * (PiLp.single 2 0 (1:ℝ) : Space (n+1)) j.succ
      rw [PiLp.single_eq_of_ne (p:=2) (Fin.succ_ne_zero j),mul_zero,axisMap_apply,ite_eq_right (he j)]
  simp only [hh]

lemma projectionMass_segment_insert (K : ConvexBody (ι → ℝ)) (s : Finset ι) (i : ι)
    (hi : i∉s) (r : ℝ≥0) :
    projectionMass (↑(K+coordinateSegment i r)) (insert i s) =
      projectionMass (K : Set _) (insert i s) + r * projectionMass (K : Set _) s := by
  let e := s.equivFin.symm
  let e' := insertEnumeration s i hi e
  let f (j : Fin s.card) := (e j).val
  have he' : (fun j => (e' j).val) = Fin.cons i f := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hf (j : Fin s.card) : f j ≠ i := fun h => hi (h ▸ (e j).property)
  rw [← projectionMass_enum (insert i s) e',← projectionMass_enum (insert i s) e',
    ← projectionMass_enum s e,he']
  rw [← bodyVolume_coordBody,← bodyVolume_coordBody,← bodyVolume_coordBody,coordBody_add,
    coordBody_cons_segment i f hf,Extrusion.bodyVolume_add_axisSegment,project_coordBody_cons]

omit [Fintype ι] in
lemma projectionMass_segment_outside (K : ConvexBody (ι → ℝ)) (s : Finset ι) (i : ι)
    (hi : i∉s) (r : ℝ≥0) :
    projectionMass (↑(K+coordinateSegment i r)) s = projectionMass (K : Set _) s := by
  let P := restrictMap (Subtype.val : s → ι)
  have h0 : P '' (coordinateSegment i r : Set _) = {0} := by
    change P '' (axisMap i '' Icc 0 (r:ℝ)) = {0}
    rw [Set.image_image]
    have hp (t : ℝ) : P (axisMap i t) = 0 := by
      funext j
      change axisMap i t j.val = 0
      have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
      rw [axisMap_apply,ite_eq_right hji]
    simp [hp]
  change volume.real (P '' ((K+coordinateSegment i r : ConvexBody (ι → ℝ)) : Set _)) = _
  rw [ConvexBody.coe_add,Set.image_add,h0,Set.add_singleton]
  simp [projectionMass,P]

#print axioms projectionMass_segment_insert
#print axioms projectionMass_segment_outside
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004BoxPolynomial.lean`

```lean
import S0004BoxAxis
import KiwiLean.S0004.SquareCoefficient
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! From the single-segment extrusion to the full rectangular extrusion
polynomial of a compact convex body. Only the exact projection/segment identity
from the attributed XTT dependency enters. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality MvPolynomial
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box formed by independently adding the indicated coordinate segments. -/
noncomputable def addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) (A : Finset ι) : ConvexBody (ι → ℝ) :=
  K + ∑ i ∈ A, coordinateSegment i (r i)

/-- After any set of coordinate extrusions, the projected volume is the sum of
all subprojections times products of their erased side lengths. -/
theorem projectionMass_addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) (A T : Finset ι) (hAT : A ⊆ T) :
    projectionMass (↑(addBox K r A)) T =
      ∑ D ∈ A.powerset, (∏ i ∈ D, (r i : ℝ)) * projectionMass (K : Set _) (T\D) := by
  induction A using Finset.induction_on generalizing T with
  | empty => simp [addBox]
  | @insert i A hi ih =>
    have hit := hAT (Finset.mem_insert_self i A)
    have hA := (Finset.insert_subset_iff.mp hAT).2
    have hAE : A ⊆ T.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj),hA hj⟩
    have he : addBox K r (insert i A) = addBox K r A + coordinateSegment i (r i) := by
      simp only [addBox,Finset.sum_insert hi]; abel
    rw [he]
    have H := projectionMass_segment_insert (addBox K r A) (T.erase i) i (Finset.notMem_erase i T) (r i)
    rw [Finset.insert_erase hit] at H
    rw [H,ih T hA,ih _ hAE,Finset.sum_powerset_insert hi,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D hD
    have hiD : i∉D := fun h => hi (Finset.mem_powerset.mp hD h)
    have Hdiff : T.erase i \ D = T \ insert i D := by
      ext j; simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]; tauto
    rw [Finset.prod_insert hiD,Hdiff,mul_assoc]

/-- Complete multivariate polynomial identity for the *actual* box-volume, in
all nonnegative side lengths and without interior/positive-volume assumptions. -/
theorem eval_volume_addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) :
    eval (fun i => (r i : ℝ)) (projectedVolumePolynomial (projectionMass (K : Set _))) =
      volume.real (↑(addBox K r Finset.univ) : Set (ι → ℝ)) := by
  rw [← projectionMass_univ,projectionMass_addBox K r Finset.univ Finset.univ (fun _ h => h),
    eval_projectedVolumePolynomial,Finset.powerset_univ]
  let e : Equiv.Perm (Finset ι) := compl_involutive.toPerm _
  have he := Equiv.sum_comp e (fun D : Finset ι => (∏ i ∈ D, (r i:ℝ)) * projectionMass (K : Set _) Dᶜ)
  convert he using 1
  · apply Finset.sum_congr rfl
    intro S hS
    change _ = (∏ i ∈ Sᶜ, (r i:ℝ)) * projectionMass (K : Set _) Sᶜᶜ
    rw [compl_compl,mul_comm]

/-- The product polynomial represents the true product-body box volumes and
has exactly the complementary projection-volume coefficient. -/
theorem product_box_polynomial (K L : ConvexBody (ι → ℝ)) :
    ∃ p : MvPolynomial ι ℝ,
      (∀ r : ι → ℝ≥0, eval (fun i => (r i : ℝ)) p =
        volume.real ((↑(addBox K r Finset.univ) : Set (ι → ℝ)) ×ˢ (↑(addBox L r Finset.univ) : Set (ι → ℝ)))) ∧
      p.coeff (subsetExponent Finset.univ) =
        ∑ S : Finset ι, projectionMass (K:Set _) S * projectionMass (L:Set _) Sᶜ := by
  refine ⟨projectedVolumePolynomial (projectionMass (K:Set _)) *
    projectedVolumePolynomial (projectionMass (L:Set _)),?_,squarefree_coefficient_complementary ..⟩
  intro r
  rw [map_mul,eval_volume_addBox,eval_volume_addBox,Measure.volume_eq_prod,measureReal_prod_prod]

#print axioms product_box_polynomial
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004DoubleBody.lean`

```lean
import S0004BoxPolynomial
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! Doubling the two actual chain spaces. The product body is realized inside the
Euclidean space on `Fin (m+m)` used by polarized volume, rather than a formal
symbol for its product measure. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {m : ℕ}

noncomputable def doubleCoords (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] Space (m+m) where
  toFun p := WithLp.toLp 2 (Fin.addCases p.1 p.2)
  map_add' p q := by
    ext j
    change Fin.addCases (motive:=fun _=>ℝ) (p.1+q.1) (p.2+q.2) j =
      Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 j + Fin.addCases (motive:=fun _=>ℝ) q.1 q.2 j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [Fin.addCases_left,Pi.add_apply]
    · simp only [Fin.addCases_right,Pi.add_apply]
  map_smul' c p := by
    ext j
    change Fin.addCases (motive:=fun _=>ℝ) (c • p.1) (c • p.2) j =
      c * Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [Fin.addCases_left,Pi.smul_apply,smul_eq_mul]
    · simp only [Fin.addCases_right,Pi.smul_apply,smul_eq_mul]

noncomputable def doubleEquiv (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) ≃ᵐ Space (m+m) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Fin m) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv)).trans
      (MeasurableEquiv.toLp 2 (Fin (m+m) → ℝ))

lemma doubleEquiv_apply (p : (Fin m → ℝ) × (Fin m → ℝ)) : doubleEquiv m p = doubleCoords m p := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Equiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv _ (Fin.castAdd m i) = Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 (Fin.castAdd m i)
    rw [Fin.addCases_left]
    exact Equiv.piCongrLeft_sumInl (fun _ : Fin (m+m) => ℝ) finSumFinEquiv p.1 p.2 i
  · change Equiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv _ (Fin.natAdd m i) = Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 (Fin.natAdd m i)
    rw [Fin.addCases_right]
    exact Equiv.piCongrLeft_sumInr (fun _ : Fin (m+m) => ℝ) finSumFinEquiv p.1 p.2 i

lemma doubleEquiv_preserving (m : ℕ) : MeasurePreserving (doubleEquiv m) volume volume :=
  (PiLp.volume_preserving_toLp (Fin (m+m))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => ℝ)))

noncomputable def doubleBody (K L : ConvexBody (Fin m → ℝ)) : Body (m+m) :=
  ⟨doubleCoords m '' ((K : Set _) ×ˢ (L : Set _)),(K.convex.prod L.convex).linear_image _,
    (K.isCompact.prod L.isCompact).image (doubleCoords m).continuous_of_finiteDimensional,
    (K.nonempty.prod L.nonempty).image _⟩

lemma bodyVolume_doubleBody (K L : ConvexBody (Fin m → ℝ)) :
    bodyVolume (doubleBody K L) = volume.real (K : Set (Fin m → ℝ)) * volume.real (L : Set (Fin m → ℝ)) := by
  have hd : (doubleCoords m : _ → _) = doubleEquiv m := funext fun p => (doubleEquiv_apply p).symm
  change (volume (doubleCoords m '' ((K : Set _) ×ˢ (L : Set _)))).toReal = _
  rw [hd,(doubleEquiv m).image_eq_preimage_symm,(doubleEquiv_preserving m).symm.measure_preimage_equiv]
  change volume.real ((K : Set (Fin m → ℝ)) ×ˢ (L : Set (Fin m → ℝ))) = _
  rw [Measure.volume_eq_prod,measureReal_prod_prod]

lemma doubleBody_add (K L K' L' : ConvexBody (Fin m → ℝ)) :
    doubleBody (K+K') (L+L') = doubleBody K L + doubleBody K' L' := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  change doubleCoords m '' (((↑(K+K') : Set _) ×ˢ (↑(L+L') : Set _))) = _
  rw [ConvexBody.coe_add,ConvexBody.coe_add,← Set.prod_add_prod_comm]
  exact Set.image_add _

@[simp] lemma doubleBody_zero (m : ℕ) : doubleBody (0 : ConvexBody (Fin m → ℝ)) 0 = 0 := by
  apply SetLike.coe_injective
  change doubleCoords m '' (({0} : Set _) ×ˢ ({0} : Set _)) = {0}
  simp
  exact (doubleCoords m).map_zero

lemma doubleBody_nsmul (K L : ConvexBody (Fin m → ℝ)) (q : ℕ) :
    doubleBody (q • K) (q • L) = q • doubleBody K L := by
  induction q with
  | zero => simp
  | succ q ih => rw [succ_nsmul,succ_nsmul,succ_nsmul,doubleBody_add,ih]

noncomputable def coordinateSquare (m : ℕ) (i : Fin m) : Body (m+m) :=
  doubleBody (coordinateSegment i 1) (coordinateSegment i 1)

lemma doubleBody_addBox (K L : ConvexBody (Fin m → ℝ)) (B : Finset (Fin m)) :
    doubleBody (addBox K (fun _ => 1) B) (addBox L (fun _ => 1) B) =
      doubleBody K L + ∑ i ∈ B, coordinateSquare m i := by
  induction B using Finset.induction_on with
  | empty => simp [addBox]
  | @insert i B hi ih =>
    have he (M : ConvexBody (Fin m → ℝ)) : addBox M (fun _ => 1) (insert i B) =
        addBox M (fun _ => 1) B + coordinateSegment i 1 := by
      simp [addBox,Finset.sum_insert hi,add_left_comm,add_comm]
    rw [he,he,doubleBody_add,ih,Finset.sum_insert hi,coordinateSquare]
    abel

#print axioms bodyVolume_doubleBody
#print axioms doubleBody_addBox

end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004EndpointMarginal.lean`

```lean
import S0004FibreData
import KiwiLean.ThirdParty.HoBrunnMinkowski.PrekopaLeindler
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Quasiconvex

/-! Convert the already-vendored Ho sum-form Prékopa–Leindler into the usual
normalized barycentric version for the *two actual extreme-height coordinates*.
No alternate upstream library is needed. The dilation Jacobians exactly cancel
the published Ho prefactor. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology
noncomputable section

lemma lintegral_endpoint_dilate (f : EndpointPlane → ℝ≥0∞) (hf : Measurable f) {c:ℝ} (hc : 0<c) :
    (∫⁻ x : EndpointPlane, f (c⁻¹ • x)) = ENNReal.ofReal (c^2) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul _),Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'),
    lintegral_smul_measure,smul_eq_mul,Module.finrank_fin_fun,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg c)]

/-- The factor on the left of the Ho theorem is canceled by the two true
area Jacobians; the functions may vanish or take the value infinity. -/
theorem endpoint_prekopa {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫⁻ x, f x)^a * (∫⁻ x, g x)^b ≤ ∫⁻ x, h x := by
  have h1 : b<1 := by linarith
  have ha' : 1-b=a := by linarith
  let F (x : EndpointPlane) := f (a⁻¹ • x)
  let G (x : EndpointPlane) := g (b⁻¹ • x)
  have hp : KiwiLean.ThirdParty.HoBrunnMinkowski.PLConditions 2 b F G h := by
    refine ⟨hb,h1,hf.comp (measurable_const_smul _),hg.comp (measurable_const_smul _),hh,fun x y => ?_⟩
    simpa [F,G,ha',smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne'] using H (a⁻¹ • x) (b⁻¹ • y)
  have hp' := KiwiLean.ThirdParty.HoBrunnMinkowski.prekopa_leindler (d:=1) hp
  change ENNReal.ofReal (((1-b)^((1+1)*(1-b)) * b^((1+1)*b))⁻¹) * (∫⁻ x, f (a⁻¹ • x))^(1-b) *
    (∫⁻ x, g (b⁻¹ • x))^b ≤ ∫⁻ x, h x at hp'
  rw [ha',show (1+1:ℝ)=2 by norm_num,lintegral_endpoint_dilate f hf ha,lintegral_endpoint_dilate g hg hb,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    ENNReal.ofReal_rpow_of_pos (pow_pos ha 2),ENNReal.ofReal_rpow_of_pos (pow_pos hb 2)] at hp'
  have ap : (a^2)^a = a^(2*a) := (Real.rpow_natCast_mul ha.le 2 a).symm
  have bp : (b^2)^b = b^(2*b) := (Real.rpow_natCast_mul hb.le 2 b).symm
  rw [ap,bp] at hp'
  let A := a^(2*a)
  let B := b^(2*b)
  have hpA : 0<A := Real.rpow_pos_of_pos ha _
  have hpB : 0<B := Real.rpow_pos_of_pos hb _
  have cancel : ENNReal.ofReal ((A*B)⁻¹) * ENNReal.ofReal A * ENNReal.ofReal B = 1 := by
    rw [mul_assoc,← ENNReal.ofReal_mul hpA.le,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hpA hpB).le),
      inv_mul_cancel₀ (mul_pos hpA hpB).ne',ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) hp'
  calc
    _ = (ENNReal.ofReal ((A*B)⁻¹)*ENNReal.ofReal A*ENNReal.ofReal B) * ((∫⁻ x, f x)^a*(∫⁻ x, g x)^b) := by rw [cancel,one_mul]
    _ = _ := by dsimp only [A,B]; ac_rfl

/-- Real-valued normalized version, using measurability and finiteness of the
actual compactly supported rectangle profiles. -/
theorem endpoint_prekopa_real {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (fn : ∀x,0≤f x) (gn : ∀x,0≤g x) (hn : ∀x,0≤h x)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫ x, f x)^a * (∫ x, g x)^b ≤ ∫ x, h x := by
  have HP := endpoint_prekopa ha hb hab (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x))
    (fun x => ENNReal.ofReal (h x)) hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal (by
      intro x y
      rw [ENNReal.ofReal_rpow_of_nonneg (fn x) ha.le,ENNReal.ofReal_rpow_of_nonneg (gn y) hb.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (fn x) a)]
      exact ENNReal.ofReal_le_ofReal (H x y))
  rw [←ofReal_integral_eq_lintegral_ofReal fi (.of_forall fn),←ofReal_integral_eq_lintegral_ofReal gi (.of_forall gn),
    ←ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fn) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg gn) hb.le,←ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fn) _)] at HP
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp HP

/-- Convex superlevels of the normalized, physical two-coordinate integral. -/
theorem quasiconcave_endpoint_integral (D : Set ℝ) (hD : Convex ℝ D) (f : ℝ → EndpointPlane → ℝ)
    (hm : ∀t∈D,Measurable (f t)) (hi : ∀t∈D,Integrable (f t)) (hn : ∀t∈D,∀x,0≤f t x)
    (hc : ∀t∈D, ∀u∈D, ∀a b:ℝ, 0<a → 0<b → a+b=1 → ∀x y,
      f t x ^ a * f u y ^ b ≤ f (a*t+b*u) (a • x+b • y)) :
    QuasiconcaveOn ℝ D (fun t => ∫ x, f t x) := by
  intro r t ht u hu a b ha hb hab
  have htu : a*t+b*u ∈ D := hD ht.1 hu.1 ha hb hab
  refine ⟨htu,?_⟩
  change r ≤ ∫ x, f (a*t+b*u) x
  rcases ha.eq_or_lt with he | ha
  · have hb1 : b=1 := by linarith
    simpa [←he,hb1] using hu.2
  rcases hb.eq_or_lt with he | hb
  · have ha1 : a=1 := by linarith
    simpa [←he,ha1] using ht.2
  by_cases hr : 0<r
  · have hp := endpoint_prekopa_real ha hb hab (f t) (f u) (f (a*t+b*u)) (hm t ht.1) (hm u hu.1) (hm _ htu)
      (hi t ht.1) (hi u hu.1) (hi _ htu) (hn t ht.1) (hn u hu.1) (hn _ htu) (hc t ht.1 u hu.1 a b ha hb hab)
    have hp' := mul_le_mul (Real.rpow_le_rpow hr.le ht.2 ha.le) (Real.rpow_le_rpow hr.le hu.2 hb.le)
      (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (integral_nonneg (hn t ht.1)) _)
    rw [←Real.rpow_add hr,hab,Real.rpow_one] at hp'
    exact hp'.trans hp
  · exact (le_of_not_gt hr).trans (integral_nonneg (hn _ htu))

#print axioms quasiconcave_endpoint_integral
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004ExtrusionBridge.lean`

```lean
import KiwiLean.S0004.Projection
import KiwiLean.S0004.ConvexChainBody
import AFEquality.Extrusion

/-! Concrete interface to the coordinate extrusion theorem from Julius Chandler
(XTT), AFEquality, commit 35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5 (Apache-2.0).
This file is tested in an isolated source port, not a dependency of main. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal
variable {m : ℕ}

lemma euclidean_project_chain_body (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (i : Fin (m+1)) (ha : x' 0=x 0) (hb : x' (m+1)=x (m+2))
    (hs : ∀ j : Fin m, x' (j.val+1)=x ((i.succAbove j).val+1))
    (U : Fin (m+1) → ℝ) (hU₀ : ∀ j, 0 ≤ U j) (hU : ConcaveChain x U) :
    Extrusion.project i (polygonalBody x hx U hU₀) =
      polygonalBody x' hx' (fun j => U (i.succAbove j)) (fun j => hU₀ (i.succAbove j)) := by
  apply SetLike.coe_injective
  change Extrusion.dropCoordinate i '' (WithLp.toLp 2 '' PolygonalPoly x U) =
    WithLp.toLp 2 '' PolygonalPoly x' (fun j => U (i.succAbove j))
  rw [← polygonalPoly_project x x' hx hx' i.succAbove ha hb hs U hU₀ hU]
  simp only [Set.image_image]
  rfl

/-- The actual one-coordinate term in the box-volume expansion of manuscript §2. -/
theorem chain_volume_add_axisSegment (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (i : Fin (m+1)) (ha : x' 0=x 0) (hb : x' (m+1)=x (m+2))
    (hs : ∀ j : Fin m, x' (j.val+1)=x ((i.succAbove j).val+1))
    (U : Fin (m+1) → ℝ) (hU₀ : ∀ j, 0 ≤ U j) (hU : ConcaveChain x U) (r : ℝ≥0) :
    bodyVolume (polygonalBody x hx U hU₀ + Extrusion.axisSegment i r) =
      volume.real (PolygonalPoly x U) + r * volume.real (PolygonalPoly x' (fun j => U (i.succAbove j))) := by
  rw [Extrusion.bodyVolume_add_axisSegment,euclidean_project_chain_body x x' hx hx' i ha hb hs U hU₀ hU]
  simp only [bodyVolume,measureReal_def,volume_polygonalBody]

/-- The corresponding *polarized* coefficient, with its dimension factor and
true Euclidean volume of the concrete restricted chain body. -/
theorem chain_mixedVolume_axisSegment (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (i : Fin (m+1)) (ha : x' 0=x 0) (hb : x' (m+1)=x (m+2))
    (hs : ∀ j : Fin m, x' (j.val+1)=x ((i.succAbove j).val+1))
    (U : Fin (m+1) → ℝ) (hU₀ : ∀ j, 0 ≤ U j) (hU : ConcaveChain x U) (r : ℝ≥0) :
    ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons (Extrusion.axisSegment i r)
      (fun _ : Fin m => polygonalBody x hx U hU₀)) =
      r * volume.real (PolygonalPoly x' (fun j => U (i.succAbove j))) := by
  rw [Extrusion.mixedVolume_axisSegment]
  change (r : ℝ) * mixedVolume (fun _ : Fin m => Extrusion.project i (polygonalBody x hx U hU₀)) = _
  rw [euclidean_project_chain_body x x' hx hx' i ha hb hs U hU₀ hU,mixedVolume_self]
  simp only [bodyVolume,measureReal_def,volume_polygonalBody]

#print axioms euclidean_project_chain_body
#print axioms chain_volume_add_axisSegment
#print axioms chain_mixedVolume_axisSegment
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004FibreComparison.lean`

```lean
import S0004FibreData
import S0004PolarizedProduct
import S0004MixedBrunn

/-! From normalized actual polarized volume to the **physical chain assignment
sum**. Only the easy Minkowski inclusion is required, not the obstacle split.
The zero-mass case need not pass through AF. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory AFEquality
open scoped Pointwise BigOperators
noncomputable section

variable {d m : ℕ}

lemma bagMV_repeat_mono (X Y : Body d) (inc : (X : Set (Space d)) ⊆ Y)
    (m : ℕ) (T : Multiset (Body d)) (h : m+T.card=d) :
    bagMV (m • {X}+T) ≤ bagMV (m • {Y}+T) := by
  induction m generalizing T with
  | zero => simp
  | succ m ih =>
    have hs : (m • ({X} : Multiset (Body d))+T).card+1=d := by
      have H (j:ℕ) : (j • ({X} : Multiset (Body d))).card = j := by
        induction j with
        | zero => simp
        | succ j ih => rw [succ_nsmul,Multiset.card_add,ih,Multiset.card_singleton]
      rw [Multiset.card_add,H]; omega
    have H := bagMV_mono X Y (m • {X}+T) hs inc
    have HI := ih ({Y}+T) (by simp; omega)
    rw [show (m+1) • ({X} : Multiset (Body d))+T={X}+(m • {X}+T) by rw [succ_nsmul]; abel,
      show (m+1) • ({Y} : Multiset (Body d))+T=m • {Y}+({Y}+T) by rw [succ_nsmul]; abel]
    have ee : {Y}+(m • ({X} : Multiset (Body d))+T)=m • {X}+({Y}+T) := by abel
    rw [ee] at H
    exact H.trans HI

/-- Weighted geometric form needed for the Prékopa step; proved using actual
geometric-mean interpolation and positive directions, not an assumed BM. -/
lemma mixed_brunn_log (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (hm : 0<m) (h : m+T.card=d) (hd : 2≤d)
    {δ : ℝ} (hδ : 0<δ) (hcomp : (↑(δ • X) : Set (Space d)) ⊆ Y)
    {c e : ℝ} (hc : 0≤c) (he : 0≤e) (hce : c+e=1)
    (hX : 0<bagMV (m • {X}+T)) (hY : 0<bagMV (m • {Y}+T)) :
    bagMV (m • {X}+T)^c * bagMV (m • {Y}+T)^e ≤ bagMV (m • {c • X+e • Y}+T) := by
  let a := bagMV (m • {X}+T)^(m⁻¹:ℝ)
  let b := bagMV (m • {Y}+T)^(m⁻¹:ℝ)
  have ha : 0<a := Real.rpow_pos_of_pos hX _
  have hb : 0<b := Real.rpow_pos_of_pos hY _
  have ha' : a^m=bagMV (m • {X}+T) := Real.rpow_inv_natCast_pow hX.le hm.ne'
  have hb' : b^m=bagMV (m • {Y}+T) := Real.rpow_inv_natCast_pow hY.le hm.ne'
  have H := mixed_brunn_power X Y T h hd hδ hcomp ha hb hc he ha'.le hb'.le
  have hw := Real.geom_mean_le_arith_mean2_weighted hc he ha.le hb.le hce
  have power := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)) hw m
  rw [mul_pow,Real.rpow_pow_comm ha.le,Real.rpow_pow_comm hb.le,ha',hb'] at power
  exact power.trans H

private lemma coe_list_replicate_eq_nsmul {α : Type*} (X : α) (m : ℕ) :
    ((List.replicate m X : List α) : Multiset α) = m • {X} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,succ_nsmul,add_comm]
    change {X}+((List.replicate m X : List α) : Multiset α) = _
    rw [ih]

lemma bagMV_append_const (X : Body (m+m)) (Q : Fin m → Body (m+m)) :
    bagMV (m • {X}+((List.ofFn Q : List _) : Multiset _)) = mixedVolume (Fin.append (fun _ : Fin m => X) Q) := by
  rw [← bagMV_ofFn,List.ofFn_fin_append,List.ofFn_const,← Multiset.coe_add,coe_list_replicate_eq_nsmul]

def boxFactor (m : ℕ) : ℝ := (m.factorial:ℝ) / (m+m).factorial

lemma boxFactor_pos (m : ℕ) : 0<boxFactor m := by unfold boxFactor; positivity

lemma chain_bagMV_exact (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hV₀ : ∀ i, 0≤V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    bagMV (m • {doubleBody (piPolygonalBody x hx U hU₀) (piPolygonalBody x hx V hV₀)}+
      ((List.ofFn (coordinateSquare m) : List _) : Multiset _)) = boxFactor m * assignmentMass x U V := by
  rw [bagMV_append_const]
  have H := chain_assignments_as_actual_mixedVolume x hx U V hU₀ hV₀ hU hV
  unfold boxFactor assignmentMass
  field_simp [Nat.factorial_ne_zero] at H ⊢
  linarith

lemma chain_blend_mem (x : ℕ → ℝ) (hx : StrictMono x) {U W y z : Fin m → ℝ}
    {c e :ℝ} (hc : 0≤c) (he :0≤e) (hy : y ∈ PolygonalPoly x U) (hz : z ∈ PolygonalPoly x W) :
    c • y+e • z ∈ PolygonalPoly x (c • U+e • W) := by
  rw [polygonalPoly_eq hx] at *
  intro i
  obtain ⟨hy0,hyu,hyc⟩ := hy i
  obtain ⟨hz0,hzu,hzc⟩ := hz i
  refine ⟨add_nonneg (mul_nonneg hc hy0) (mul_nonneg he hz0),
    add_le_add (mul_le_mul_of_nonneg_left hyu hc) (mul_le_mul_of_nonneg_left hzu he),?_⟩
  rw [neighbor_add,neighbor_smul,neighbor_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hyc hc) (mul_le_mul_of_nonneg_left hzc he)

lemma chain_blend_concave (x : ℕ → ℝ) (hx : StrictMono x) {U W : Fin m → ℝ}
    {c e :ℝ} (hc : 0≤c) (he :0≤e) (hU : ConcaveChain x U) (hW : ConcaveChain x W) :
    ConcaveChain x (c • U+e • W) := by
  rw [chain_concave_iff_neighbor hx] at *
  intro i
  rw [neighbor_add,neighbor_smul,neighbor_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hU i) hc) (mul_le_mul_of_nonneg_left (hW i) he)

/-- A common positive scalar fits both ceiling pairs (the product-body
containment used in mixed-row interpolation). -/
lemma paired_ceiling_scale (U V U' V' : Fin m → ℝ) (hU : ∀i,0≤U i) (hV :∀i,0≤V i)
    (hU' : ∀i,0<U' i) (hV' :∀i,0<V' i) : ∃δ:ℝ,0<δ ∧ (∀i,δ*U i≤U' i) ∧ (∀i,δ*V i≤V' i) := by
  obtain ⟨a,ha,H⟩ := exists_positive_common_scale U U' hU hU'
  obtain ⟨b,hb,J⟩ := exists_positive_common_scale V V' hV hV'
  refine ⟨min a b,lt_min ha hb,fun i => ?_,fun i => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hU i)).trans (by simpa only [mul_comm] using (H i).le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hV i)).trans (by simpa only [mul_comm] using (J i).le)

/-- At fixed knots, the true complementary-assignment mass is jointly
log-concave on strictly positive concave upper/lower ceilings. All geometric
quantities and normalizations are computed, and no AF, projection, or volume
identity is left to the caller. This is the precise precursor to marginalizing
the two endpoint heights on their open rectangle. -/
theorem assignmentMass_logconcave (x : ℕ → ℝ) (hx : StrictMono x) (hm : 0<m)
    (U V U' V' : Fin m → ℝ) (hU₀ : ∀i,0<U i) (hV₀ : ∀i,0<V i) (hU'₀ : ∀i,0<U' i) (hV'₀ : ∀i,0<V' i)
    (hU : ConcaveChain x U) (hV : ConcaveChain x V) (hU' : ConcaveChain x U') (hV' : ConcaveChain x V')
    {c e :ℝ} (hc : 0<c) (he :0<e) (hce : c+e=1) :
    assignmentMass x U V^c * assignmentMass x U' V'^e ≤ assignmentMass x (c • U+e • U') (c • V+e • V') := by
  let W := c • U+e • U'
  let H := c • V+e • V'
  have hW (i) : 0≤W i := add_nonneg (mul_nonneg hc.le (hU₀ i).le) (mul_nonneg he.le (hU'₀ i).le)
  have hH (i) : 0≤H i := add_nonneg (mul_nonneg hc.le (hV₀ i).le) (mul_nonneg he.le (hV'₀ i).le)
  let X := doubleBody (piPolygonalBody x hx U (fun i => (hU₀ i).le)) (piPolygonalBody x hx V (fun i => (hV₀ i).le))
  let Y := doubleBody (piPolygonalBody x hx U' (fun i => (hU'₀ i).le)) (piPolygonalBody x hx V' (fun i => (hV'₀ i).le))
  let Z := doubleBody (piPolygonalBody x hx W hW) (piPolygonalBody x hx H hH)
  let T : Multiset (Body (m+m)) := (List.ofFn (coordinateSquare m) : List _)
  have hcard : m+T.card=m+m := by simp [T]
  have hMX : bagMV (m • {X}+T) = boxFactor m * assignmentMass x U V := chain_bagMV_exact x hx U V _ _ hU hV
  have hMY : bagMV (m • {Y}+T) = boxFactor m * assignmentMass x U' V' := chain_bagMV_exact x hx U' V' _ _ hU' hV'
  have hMZ : bagMV (m • {Z}+T) = boxFactor m * assignmentMass x W H := chain_bagMV_exact x hx W H _ _
    (chain_blend_concave x hx hc.le he.le hU hU') (chain_blend_concave x hx hc.le he.le hV hV')
  obtain ⟨δ,hδ,ds,dt⟩ := paired_ceiling_scale U V U' V' (fun i => (hU₀ i).le) (fun i => (hV₀ i).le) hU'₀ hV'₀
  have dom : (↑(δ • X) : Set _) ⊆ Y := by
    rintro z ⟨w,⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩,rfl⟩
    refine ⟨⟨δ • y,δ • v⟩,⟨?_,?_⟩,(doubleCoords m).map_smul δ (y,v)⟩
    · apply polygonalPoly_mono x ds
      rw [polygonalPoly_eq hx] at hy ⊢
      exact smul_mem_chainPoly _ hδ.le hy
    · apply polygonalPoly_mono x dt
      rw [polygonalPoly_eq hx] at hv ⊢
      exact smul_mem_chainPoly _ hδ.le hv
  have inc : (↑(c • X + e • Y) : Set _) ⊆ Z := by
    rintro z ⟨_,⟨_,⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩,rfl⟩,_,⟨_,⟨⟨y',v'⟩,⟨hy',hv'⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨⟨c • y+e • y',c • v+e • v'⟩,
      ⟨chain_blend_mem x hx hc.le he.le hy hy',chain_blend_mem x hx hc.le he.le hv hv'⟩,?_⟩
    change doubleCoords m (c • (y,v)+e • (y',v')) = _
    rw [map_add,map_smul,map_smul]
  have h₀ := assignmentMass_nonneg x U V
  have h₁ := assignmentMass_nonneg x U' V'
  rcases h₀.eq_or_lt with h₀ | p₀
  · rw [← h₀,Real.zero_rpow hc.ne',zero_mul]; exact assignmentMass_nonneg ..
  rcases h₁.eq_or_lt with h₁ | p₁
  · rw [← h₁,Real.zero_rpow he.ne',mul_zero]; exact assignmentMass_nonneg ..
  have Hlog := mixed_brunn_log X Y T hm hcard (by omega) hδ dom hc.le he.le hce
    (by rw [hMX]; exact mul_pos (boxFactor_pos _) p₀) (by rw [hMY]; exact mul_pos (boxFactor_pos _) p₁)
  have HH := Hlog.trans (bagMV_repeat_mono _ _ inc m T hcard)
  rw [hMX,hMY,hMZ,Real.mul_rpow (boxFactor_pos m).le p₀.le,Real.mul_rpow (boxFactor_pos m).le p₁.le] at HH
  have scal : boxFactor m^c * boxFactor m^e = boxFactor m := by rw [← Real.rpow_add (boxFactor_pos m),hce,Real.rpow_one]
  apply (mul_le_mul_iff_right₀ (boxFactor_pos m)).mp
  change boxFactor m*(assignmentMass x U V^c*assignmentMass x U' V'^e) ≤ boxFactor m*assignmentMass x W H
  calc
    _ = (boxFactor m^c * assignmentMass x U V^c)*(boxFactor m^e * assignmentMass x U' V'^e) := by rw [mul_mul_mul_comm,scal]
    _ ≤ _ := HH

#print axioms assignmentMass_logconcave
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004FibreData.lean`

```lean
import KiwiLean.S0004.OrderedSubset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-! Lightweight physical data shared by the independent iid measure layer
and the AF geometric inequality. Neither XTT nor Prékopa is needed to define
and integrate the genuine complementary assignment mass. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped Pointwise BigOperators
noncomputable section

abbrev EndpointPlane := Fin 2 → ℝ

variable {m : ℕ}

/-- The actual, unnormalized-by-chord-width two-chain sum. -/
def assignmentMass (x : ℕ → ℝ) (U V : Fin m → ℝ) : ℝ :=
  ∑ S : Finset (Fin m), volume.real (selectedChain x U S) * volume.real (selectedChain x V Sᶜ)

lemma assignmentMass_nonneg (x : ℕ → ℝ) (U V : Fin m → ℝ) : 0≤assignmentMass x U V :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg

end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004MixedBrunn.lean`

```lean
import AFEquality.OrdinaryInequality
import AFEquality.EqualityCriterion
import KiwiLean.S0004.AFInterpolation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Multiset.Basic

/-! Repeated-slot Brunn–Minkowski for *the polarized volume itself*. The only
geometric inequality invoked is XTT's ordinary Alexandrov–Fenchel theorem;
there is no hypothesis asserting AF, multinomial expansion, or root concavity.
A genuine positive containment of two bodies propagates positivity to all
intermediate coefficients without requiring the mixed areas of flat squares to
be approximated by full-dimensional bodies. -/
namespace KiwiLean.S0004
open Set AFEquality
open scoped Pointwise
noncomputable section

variable {d : ℕ}

/-- The order-independent list of direction arguments. The helper is defined
also off the proper cardinality; all geometric lemmas impose the true dimension. -/
def bagMV (s : Multiset (Body d)) : ℝ := volumeDifferences s.toList 0 / d.factorial

lemma bagMV_list (l : List (Body d)) : bagMV (l : Multiset (Body d)) = volumeDifferences l 0 / d.factorial := by
  unfold bagMV
  rw [volumeDifferences_perm (Multiset.coe_eq_coe.mp (Multiset.coe_toList (l : Multiset (Body d))))]

lemma bagMV_ofFn (f : Fin d → Body d) : bagMV ((List.ofFn f : List _) : Multiset _) = mixedVolume f :=
  bagMV_list (List.ofFn f)

private lemma listOf_card {α : Type*} (s : Multiset α) {k : ℕ} (h : s.card = k) :
    ∃ f : Fin k → α, ((List.ofFn f : List α) : Multiset α) = s := by
  subst k
  let f (i : Fin s.card) : α := s.toList.get (Fin.cast s.length_toList.symm i)
  refine ⟨f,?_⟩
  have he : List.ofFn f = s.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [f]
  rw [he,Multiset.coe_toList]

private lemma bagMV_pair_eq {k : ℕ} (X Y : Body (k+2)) (f : Fin k → Body (k+2)) :
    bagMV ({X} + {Y} + (List.ofFn f : List _)) = afVolume X Y f := by
  change _ = mixedVolume (Fin.cons X (Fin.cons Y f))
  rw [← bagMV_ofFn,List.ofFn_cons,List.ofFn_cons]
  congr 1
  rw [add_assoc]
  rfl

/-- The adjacent AF comparison is true on genuine bags, including flat bodies. -/
lemma bagMV_AF (X Y : Body d) (s : Multiset (Body d)) (h : s.card + 2 = d) :
    bagMV ({X}+{X}+s) * bagMV ({Y}+{Y}+s) ≤ bagMV ({X}+{Y}+s)^2 := by
  obtain ⟨k,hd⟩ : ∃ k, d=k+2 := ⟨s.card,h.symm⟩
  subst d
  obtain ⟨f,he⟩ := listOf_card s (show s.card = k by omega)
  rw [← he,bagMV_pair_eq,bagMV_pair_eq,bagMV_pair_eq]
  exact alexandrov_fenchel k X Y f

lemma bagMV_mono (X Y : Body d) (s : Multiset (Body d)) (h : s.card+1=d)
    (hXY : (X : Set (Space d)) ⊆ Y) : bagMV ({X}+s) ≤ bagMV ({Y}+s) := by
  obtain ⟨k,hd⟩ : ∃ k, d=k+1 := ⟨s.card,h.symm⟩
  subst d
  obtain ⟨f,he⟩ := listOf_card s (show s.card = k by omega)
  have H (K : Body (k+1)) : bagMV ({K}+s) = mixedVolume (Fin.cons K f) := by
    rw [← bagMV_ofFn,List.ofFn_cons,← he]
    rfl
  rw [H,H]
  exact mixedVolume_mono_of_area (mixedAreaMeasure_represents f) hXY

/-- A positive combination in one direction argument splits linearly. This
uses the *proved* mixed-area representation rather than an assumed multilinear axiom. -/
lemma bagMV_weighted_head (X Y : Body d) (s : Multiset (Body d)) (h : s.card+1=d) (hd : 2≤d)
    {c e : ℝ} (hc : 0≤c) (he : 0≤e) :
    bagMV ({c • X+e • Y}+s) = c*bagMV ({X}+s)+e*bagMV ({Y}+s) := by
  obtain ⟨k,hk⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  subst d
  obtain ⟨g,hg⟩ := listOf_card s (show s.card=k+1 by omega)
  let W := g 0
  let f := Fin.tail g
  have tail : s = {W} + ((List.ofFn f : List _) : Multiset _) := by
    rw [← hg,List.ofFn_succ]
    rfl
  have H (K : Body (k+2)) : bagMV ({K}+s) = afVolume K W f := by rw [tail,← add_assoc,bagMV_pair_eq]
  rw [H,H,H,afVolume_perturb (mixedAreaMeasure_represents _) _ _ he]
  have zero : afVolume (0 : Body (k+2)) W f = 0 := by
    exact mixedVolume_point (Ks := Fin.cons 0 (Fin.cons W f)) 0 0 rfl
  have scale := afVolume_perturb (mixedAreaMeasure_represents (Fin.cons W f)) (0 : Body (k+2)) X hc
  rw [zero_add,zero,zero_add] at scale
  rw [scale]

private lemma bagCard_repeat {α : Type*} (A : α) (m : ℕ) : (m • ({A} : Multiset α)).card = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,Multiset.card_add,ih,Multiset.card_singleton]

/-- `j` copies of the second body replace `j` copies of the first. -/
def mixedRow (X Y : Body d) (T : Multiset (Body d)) (m j : ℕ) : ℝ :=
  bagMV ((m-j) • {X}+j • {Y}+T)

lemma mixedRow_AF (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d)
    (j : ℕ) (hj : j+2≤m) :
    mixedRow X Y T m j * mixedRow X Y T m (j+2) ≤ (mixedRow X Y T m (j+1))^2 := by
  let s : Multiset (Body d) := (m-(j+2)) • {X} + j • {Y} + T
  have hs : s.card+2=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
  have h0 : mixedRow X Y T m j = bagMV ({X}+{X}+s) := by
    unfold mixedRow s; congr 1
    rw [show m-j=(m-(j+2))+2 by omega,add_nsmul,two_nsmul]; abel
  have h2 : mixedRow X Y T m (j+2) = bagMV ({Y}+{Y}+s) := by
    unfold mixedRow s; congr 1
    rw [show (j+2) • ({Y} : Multiset (Body d)) = j • {Y}+({Y}+{Y}) by rw [add_nsmul,two_nsmul]]; abel
  have h1 : mixedRow X Y T m (j+1) = bagMV ({X}+{Y}+s) := by
    unfold mixedRow s; congr 1
    rw [show m-(j+1)=(m-(j+2))+1 by omega,succ_nsmul,succ_nsmul]; abel
  rw [h0,h1,h2]
  exact bagMV_AF X Y s hs

/-- No interior-zero lapse in the AF sequence: each step dominates a positive
scalar times its predecessor, as a consequence of actual containment. -/
lemma mixedRow_pos (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d) (hd : 2≤d)
    {c : ℝ} (hc : 0<c) (hcomp : (↑(c • X) : Set (Space d)) ⊆ Y)
    (h0 : 0<bagMV (m • {X}+T)) (j : ℕ) (hj : j≤m) : 0 < mixedRow X Y T m j := by
  induction j with
  | zero => simpa [mixedRow] using h0
  | succ j ih =>
    let s : Multiset (Body d) := (m-(j+1)) • {X}+j • {Y}+T
    have hs : s.card+1=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
    have hX : mixedRow X Y T m j = bagMV ({X}+s) := by
      unfold mixedRow s; congr 1
      rw [show m-j=(m-(j+1))+1 by omega,succ_nsmul]; abel
    have hY : mixedRow X Y T m (j+1) = bagMV ({Y}+s) := by
      unfold mixedRow s; congr 1; rw [succ_nsmul]; abel
    have H := bagMV_weighted_head X X s hs hd hc.le (show (0:ℝ)≤0 by rfl)
    simp only [zero_smul,add_zero,zero_mul] at H
    have hp := ih (by omega)
    rw [hX] at hp
    rw [hY]
    exact (mul_pos hc hp).trans_le ((le_of_eq H.symm).trans (bagMV_mono (c • X) Y s hs hcomp))

/-- Expand only one slot at a time. This avoids an auxiliary binomial theorem
about mixed volumes and permits a scalar prefactor in the induction. -/
private lemma bagMV_diagonal_bound (X Y : Body d) (c e a b : ℝ) (hc : 0≤c) (he : 0≤e)
    (hd : 2≤d) (m : ℕ) (T : Multiset (Body d)) (q : ℝ) (h : m+T.card=d)
    (hrow : ∀ j≤m, q*a^(m-j)*b^j ≤ mixedRow X Y T m j) :
    q*(c*a+e*b)^m ≤ bagMV (m • {c • X+e • Y}+T) := by
  induction m generalizing T q with
  | zero => simpa [mixedRow] using hrow 0 (Nat.zero_le _)
  | succ m ih =>
    let Z := c • X + e • Y
    have ha := ih ({X}+T) (q*a) (by simp; omega) (by
      intro j hj
      have H := hrow j (by omega)
      have hn : m+1-j=(m-j)+1 := by omega
      rw [hn,pow_succ] at H
      have eq : mixedRow X Y T (m+1) j = mixedRow X Y ({X}+T) m j := by
        unfold mixedRow; congr 1; rw [hn,succ_nsmul]; abel
      rw [eq] at H; simpa only [mul_assoc,mul_comm,mul_left_comm] using H)
    have hb := ih ({Y}+T) (q*b) (by simp; omega) (by
      intro j hj
      have H := hrow (j+1) (by omega)
      have hn : m+1-(j+1)=m-j := by omega
      rw [hn,pow_succ] at H
      have eq : mixedRow X Y T (m+1) (j+1) = mixedRow X Y ({Y}+T) m j := by
        unfold mixedRow; congr 1; rw [hn,succ_nsmul]; abel
      rw [eq] at H; simpa only [mul_assoc,mul_comm,mul_left_comm] using H)
    let s : Multiset (Body d) := m • {Z}+T
    have hs : s.card+1=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
    have qZ : (m+1) • ({Z} : Multiset (Body d))+T = {Z}+s := by dsimp [s]; rw [succ_nsmul]; abel
    have adj (W : Body d) : (m • ({Z} : Multiset (Body d))+({W}+T)) = {W}+s := by dsimp [s]; abel
    change _ ≤ bagMV ((m+1) • {Z}+T)
    rw [qZ,bagMV_weighted_head X Y s hs hd hc he]
    rw [← adj X,← adj Y]
    have H := add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb he)
    exact (show q*(c*a+e*b)^(m+1) = c*(q*a*(c*a+e*b)^m)+e*(q*b*(c*a+e*b)^m) by ring).le.trans H

/-- The actual generalized Brunn–Minkowski inequality in power form, valid even
when all the fixed arguments are lower-dimensional. Positive endpoint roots and
one-sided comparability are the only nontriviality hypotheses. -/
theorem mixed_brunn_power (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d) (hd : 2≤d)
    {δ : ℝ} (hδ : 0<δ) (hcomp : (↑(δ • X) : Set (Space d)) ⊆ Y)
    {a b c e :ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (he : 0≤e)
    (hX : a^m ≤ bagMV (m • {X}+T)) (hY : b^m ≤ bagMV (m • {Y}+T)) :
    (c*a+e*b)^m ≤ bagMV (m • {c • X+e • Y}+T) := by
  have hpos := mixedRow_pos X Y T h hd hδ hcomp ((pow_pos ha m).trans_le hX)
  have H := adjacent_AF_interpolation (mixedRow X Y T m) m hpos (mixedRow_AF X Y T h) ha hb
    (by simpa [mixedRow] using hX) (by simpa [mixedRow] using hY)
  simpa using bagMV_diagonal_bound X Y c e a b hc he hd m T 1 h (by simpa using H)

#print axioms mixed_brunn_power
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004PolarizedProduct.lean`

```lean
import S0004DoubleBody
import S0004SquarePolarization
import KiwiLean.S0004.ConvexChainBody
import KiwiLean.S0004.OrderedSubset

/-! Direct normalized mixed volume of `m` product-body copies and the `m`
coordinate squares, via genuine finite differences of Lebesgue volume. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
lemma coordBody_zero (e : Fin m → ι) : coordBody e (0 : ConvexBody (ι→ℝ)) = 0 := by
  apply SetLike.coe_injective
  change ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp (restrictMap e)) '' {0} = {0}
  simp

omit [DecidableEq ι] in
lemma coordBody_nsmul (e : Fin m → ι) (K : ConvexBody (ι→ℝ)) (q : ℕ) :
    coordBody e (q • K) = q • coordBody e K := by
  induction q with
  | zero => simp [coordBody_zero]
  | succ q ih => rw [succ_nsmul,coordBody_add,ih,succ_nsmul]

omit [DecidableEq ι] in
lemma projectionMass_nsmul (K : ConvexBody (ι→ℝ)) (q : ℕ) (s : Finset ι) :
    projectionMass (↑(q • K)) s = (q:ℝ)^s.card * projectionMass (K:Set _) s := by
  rw [← projectionMass_enum s s.equivFin.symm,← bodyVolume_coordBody,coordBody_nsmul,
    bodyVolume_nsmul,bodyVolume_coordBody,projectionMass_enum]

lemma volume_addUnitBox_stretch (K : ConvexBody (ι→ℝ)) (q : ℕ) (B : Finset ι) :
    volume.real (↑(addBox (q • K) (fun _ => 1) B) : Set (ι → ℝ)) = ∑ S : Finset ι,
      if Sᶜ ⊆ B then (q:ℝ)^S.card * projectionMass (K:Set _) S else 0 := by
  classical
  rw [← projectionMass_univ,projectionMass_addBox (q • K) (fun _ => 1) B Finset.univ (Finset.subset_univ B)]
  simp only [NNReal.coe_one,Finset.prod_const_one,one_mul,projectionMass_nsmul]
  let f (s : Finset ι) : ℝ := if sᶜ ⊆ B then (q:ℝ)^s.card * projectionMass (K:Set _) s else 0
  let e : Equiv.Perm (Finset ι) := compl_involutive.toPerm _
  change _ = ∑ S : Finset ι, f S
  rw [← Equiv.sum_comp e f]
  change _ = ∑ D : Finset ι, if Dᶜᶜ ⊆ B then (q:ℝ)^Dᶜ.card * projectionMass (K:Set _) Dᶜ else 0
  simp only [compl_compl]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun D : Finset ι => D⊆B) = B.powerset := by ext D; simp
  rw [he]
  rfl

lemma doubleBody_active_squares (K L : ConvexBody (Fin m→ℝ)) (q : ℕ) (B : Finset (Fin m)) :
    bodyVolume (q • doubleBody K L + ∑ i ∈ B, coordinateSquare m i) =
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), if Sᶜ ∪ Tᶜ ⊆ B then
        projectionMass (K:Set _) S * projectionMass (L:Set _) T * (q:ℝ)^(S.card+T.card) else 0 := by
  rw [← doubleBody_nsmul,← doubleBody_addBox,bodyVolume_doubleBody,volume_addUnitBox_stretch,volume_addUnitBox_stretch]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : sᶜ ⊆ B <;> by_cases ht : tᶜ ⊆ B <;> simp [Finset.union_subset_iff,hs,ht,pow_add]
  ring

lemma volumeDifferences_square_family (Y : Body (m+m)) (l : List (Fin m)) (hl : l.Nodup)
    (B : Finset (Fin m)) (hB : ∀ i∈l, i∉B) :
    volumeDifferences (l.map (coordinateSquare m)) (Y + ∑ i∈B, coordinateSquare m i) =
      squareDifferences l (fun B => bodyVolume (Y + ∑ i∈B, coordinateSquare m i)) B := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hl1,hl2⟩ := List.nodup_cons.mp hl
    have H := hB i (List.mem_cons_self ..)
    have hb (j) (hj : j∈l) := hB j (List.mem_cons_of_mem _ hj)
    have hbi (j) (hj : j∈l) : j∉insert i B := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h
      · exact hl1 hj
      · exact hb _ hj h
    let Q := coordinateSquare m
    have he : (Y + ∑ j∈B, Q j) + Q i = Y + ∑ j∈insert i B, Q j := by rw [Finset.sum_insert H]; abel
    change volumeDifferences (l.map Q) ((Y + ∑ j∈B, Q j) + Q i) - volumeDifferences (l.map Q) (Y + ∑ j∈B, Q j) = _
    rw [he,ih hl2 _ hbi,ih hl2 _ hb]
    rfl

lemma volumeDifferences_diagonal_and_tail {n : ℕ} (Y : Body n) (L : List (Body n))
    (f : ℝ → ℝ) (hf : ∀ j : ℕ, volumeDifferences L (j • Y) = f j) (k q : ℕ) :
    volumeDifferences (List.replicate k Y ++ L) (q • Y) = ((fwdDiff (1 : ℝ))^[k] f) q := by
  induction k generalizing q with
  | zero => exact hf q
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,Function.iterate_succ_apply',fwdDiff]
    change volumeDifferences (List.replicate k Y ++ L) (q • Y + Y) -
      volumeDifferences (List.replicate k Y ++ L) (q • Y) = _
    rw [← succ_nsmul,ih,ih,Nat.cast_succ]

/-- The actual finite-difference polarization, without a mixed-volume
multilinearity or AF hypothesis. Scaled form avoids division at the statement. -/
theorem mixedVolume_product_squares (K L : ConvexBody (Fin m→ℝ)) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m => doubleBody K L) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m), projectionMass (K:Set _) S * projectionMass (L:Set _) Sᶜ := by
  let a (S T : Finset (Fin m)) := projectionMass (K:Set _) S * projectionMass (L:Set _) T
  let f (q : ℝ) := ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), if Disjoint S T then a S T*q^(S.card+T.card) else 0
  let Q := coordinateSquare m
  let Y := doubleBody K L
  let l := List.finRange m
  have hl : l.Nodup := List.nodup_finRange m
  have hu : l.toFinset = Finset.univ := by ext i; simp [l]
  have hf (q : ℕ) : volumeDifferences (l.map Q) (q • Y) = f q := by
    have H := volumeDifferences_square_family (q • Y) l hl ∅ (by simp)
    simp only [Finset.sum_empty,add_zero] at H
    rw [H]
    change squareDifferences l (fun B => bodyVolume (q • doubleBody K L + ∑ i∈B, coordinateSquare m i)) ∅ = _
    simp only [doubleBody_active_squares]
    exact squareDifferences_assignments l hl hu _
  have endeq := volumeDifferences_diagonal_and_tail Y (l.map Q) f hf m 0
  simp only [zero_nsmul,Nat.cast_zero] at endeq
  have hd := diagonalDifferences_assignments a
  simp only [Fintype.card_fin] at hd
  have hp : (List.ofFn Q) = l.map Q := List.ofFn_eq_map
  unfold mixedVolume
  rw [List.ofFn_fin_append,List.ofFn_const,hp]
  change (↑(m+m).factorial :ℝ) * (volumeDifferences (List.replicate m Y ++ l.map Q) 0 / ↑(m+m).factorial) = _
  rw [mul_div_cancel₀ _ (by positivity),endeq]
  exact hd

/-- The same concave chain polytope, before the doubling map into Euclidean space. -/
noncomputable def piPolygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : ConvexBody (Fin m → ℝ) := by
  refine ⟨PolygonalPoly x U,?_,?_,?_⟩
  · rw [polygonalPoly_eq hx]; exact chainPoly_convex ..
  · rw [polygonalPoly_eq hx]; exact chainPoly_isCompact ..
  · rw [polygonalPoly_eq hx]; exact ⟨0,zero_mem_chainPoly _ hU⟩

/-- Equation (3) for the actual chain polytopes. Each mass on the right is the
Lebesgue measure of the restricted polygonal chain by `projectionMass_polygonal`. -/
theorem mixedVolume_polygonal_product (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m =>
      doubleBody (piPolygonalBody x hx U hU) (piPolygonalBody x hx V hV)) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m),
        projectionMass (PolygonalPoly x U) S * projectionMass (PolygonalPoly x V) Sᶜ :=
  mixedVolume_product_squares (piPolygonalBody x hx U hU) (piPolygonalBody x hx V hV)

lemma projectionMass_eq_volume_selectedChain (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hU : ConcaveChain x U) (s : Finset (Fin m)) :
    projectionMass (PolygonalPoly x U) s = volume.real (selectedChain x U s) := by
  rw [← projectionMass_enum s (s.orderIsoOfFin rfl).toEquiv]
  exact congrArg volume.real (selectedChain_eq_image x hx U hU₀ hU s)

/-- Manuscript equation (3), with the coefficient expressed in the *intrinsic*
original sorted knot sequences for `S` and its complement. No reparametrization,
volume identity, or separate positivity hypothesis is left to the caller. -/
theorem chain_assignments_as_actual_mixedVolume (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hV₀ : ∀ i, 0≤V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m =>
      doubleBody (piPolygonalBody x hx U hU₀) (piPolygonalBody x hx V hV₀)) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m),
        volume.real (selectedChain x U S) * volume.real (selectedChain x V Sᶜ) := by
  rw [mixedVolume_polygonal_product]
  simp only [projectionMass_eq_volume_selectedChain x hx U hU₀ hU,projectionMass_eq_volume_selectedChain x hx V hV₀ hV]

#print axioms chain_assignments_as_actual_mixedVolume
#print axioms mixedVolume_polygonal_product
#print axioms mixedVolume_product_squares
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004PositiveChains.lean`

```lean
import KiwiLean.S0004.ClusterAveraging
import KiwiLean.S0004.Projection
import KiwiLean.S0004.AFInterpolation

/-! Positive ceilings give positive actual Lebesgue volume for every chain.
Consequently all feasible positive pairs compare under a common dilation, the
zero-gap issue in adjacent mixed-volume interpolation. -/
namespace KiwiLean.S0004
open Set MeasureTheory Matrix
open scoped Pointwise BigOperators
variable {ι : Type*} [Fintype ι]

/-- A positive-side cubic block of slope drops works for any finite coefficient
matrix. Hence it also works for the true Dirichlet Green matrix. -/
theorem cube_in_dropPolytope (G : ι → ι → ℝ) (U : ι → ℝ) (hU : ∀ i, 0<U i) :
    ∃ c : ℝ, 0<c ∧ Icc (fun _ : ι => (0:ℝ)) (fun _ => c) ⊆ dropPolytope G U := by
  obtain ⟨c,hc,H⟩ := exists_positive_common_scale (fun i => ∑ j, |G i j|) U
    (fun i => Finset.sum_nonneg fun j _ => abs_nonneg _) hU
  refine ⟨c,hc,fun d hd => ⟨hd.1,fun i => ?_⟩⟩
  calc
    ∑ j, G i j * d j ≤ ∑ j, |G i j| * c := Finset.sum_le_sum fun j _ =>
      mul_le_mul (le_abs_self _) (hd.2 j) (hd.1 j) (abs_nonneg _)
    _ = (∑ j, |G i j|) * c := (Finset.sum_mul ..).symm
    _ ≤ U i := (H i).le

/-- No concavity of the *ceiling* is required for strict positivity, only that
the listed interior knots and all ceilings are strictly positive. -/
theorem polygonalPoly_volume_pos_of_positive {m : ℕ} (x : ℕ → ℝ) (hx : StrictMono x)
    (U : Fin m → ℝ) (hU : ∀ i, 0<U i) : 0 < volume.real (PolygonalPoly x U) := by
  cases m with
  | zero =>
    have hp : 0 < volume.real (Icc (fun _ : Fin 0 => (0:ℝ)) (fun _ => (0:ℝ))) := by
      rw [measureReal_def,Real.volume_Icc_pi_toReal (fun _ => le_rfl)]; simp
    apply hp.trans_le (measureReal_mono _ (polygonalPoly_volume_ne_top x U))
    exact fun _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n =>
    let G := interiorGreen (n+1) x
    obtain ⟨c,hc,hsub⟩ := cube_in_dropPolytope G U hU
    let D := Icc (fun _ : Fin (n+1) => (0:ℝ)) (fun _ => c)
    have hdet : 0<G.det := by
      change 0<(siteGreen (n+1) _ _ _).det
      rw [siteGreen_det n _ _ _ (fun i j hij => hx.monotone (by omega)) (hx (by omega)) (hx (by omega))]
      have h₀ : 0 < x (0+1) - x 0 := sub_pos.mpr (hx (by omega))
      have hend : 0 < x (n+2)-x (n+1) := sub_pos.mpr (hx (by omega))
      have htotal : 0 < x (n+2)-x 0 := sub_pos.mpr (hx (by omega))
      have hp : 0 < ∏ j ∈ Finset.range n, (x (j+1+1) - x (j+1)) :=
        Finset.prod_pos fun i _ => sub_pos.mpr (hx (by omega))
      exact div_pos (mul_pos (mul_pos h₀ hp) hend) htotal
    have hcube : 0<volume.real D := by
      rw [measureReal_def,Real.volume_Icc_pi_toReal (fun _ => hc.le)]
      exact Finset.prod_pos fun _ _ => by simpa using hc
    have hI : G.toLin' '' D ⊆ PolygonalPoly x U := by
      rw [← greenHeightSet_eq_polygonalPoly n x hx U]
      exact Set.image_mono hsub
    have hp : 0 < volume.real (G.toLin' '' D) := by
      rw [real_volume_matrix_image,abs_of_pos hdet]; exact mul_pos hdet hcube
    exact hp.trans_le (measureReal_mono hI (polygonalPoly_volume_ne_top x U))

end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004QuasiconcaveLimit.lean`

```lean
import KiwiLean.S0004.Strictness
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Basic

/-! Passing a boundary comparison to the strictly better clustered positions.
No fixed root of the averaged profile is needed. It suffices that its upper
level sets are convex (so log concavity, including zero cases, is enough). -/
namespace KiwiLean.S0004
open Set Filter Polynomial
open scoped Polynomial Topology

lemma even_quasiconcave_bounds {v : ℝ → ℝ} (hv : QuasiconcaveOn ℝ (Icc (-1) 1) v)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, v (-t)=v t) {s : ℝ} (hs : s∈Icc (-1:ℝ) 1) :
    v 1 ≤ v s ∧ v s ≤ v 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hm1 : (-1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hns : -s∈Icc (-1:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  constructor
  · have H := (hv (v 1)) (x:=-1) ⟨hm1,(he 1 h1).ge⟩ (y:=1) ⟨h1,le_rfl⟩
      (a:=(1-s)/2) (b:=(1+s)/2) (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
    have heq : ((1-s)/2) • (-1:ℝ) + ((1+s)/2) • (1:ℝ) = s := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2
  · have H := (hv (v s)) (x:=s) ⟨hs,le_rfl⟩ (y:=-s) ⟨hns,(he s hs).ge⟩
      (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1/2:ℝ) • s+(1/2:ℝ) • (-s) = 0 := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2

/-- The nonconstant limit polynomial forces eventual *strict* improvement for
the actual approximants. Only pointwise convergence, symmetry and quasiconcavity
are assumed; no uniformity, root positivity, or log-limit division is used. -/
theorem eventually_strict_comparison_of_cluster {α : Type*} {l : Filter α} [l.NeBot]
    (v : α → ℝ → ℝ) (P : ℝ[X]) (hnc : 0 < P.natDegree)
    (hv : ∀ᶠ a in l, QuasiconcaveOn ℝ (Icc (-1) 1) (v a))
    (he : ∀ᶠ a in l, ∀ t∈Icc (-1:ℝ) 1, v a (-t)=v a t)
    (hlim : ∀ t∈Icc (-1:ℝ) 1, Tendsto (fun a => v a t) l (𝓝 (P.eval t))) :
    ∀ᶠ a in l, v a 1 < v a 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have bounds (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : P.eval 1 ≤ P.eval t ∧ P.eval t ≤ P.eval 0 := by
    have H : ∀ᶠ a in l, v a 1 ≤ v a t ∧ v a t ≤ v a 0 := by
      filter_upwards [hv,he] with a ha He using even_quasiconcave_bounds ha He ht
    exact ⟨le_of_tendsto_of_tendsto (hlim 1 h1) (hlim t ht) (H.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hlim t ht) (hlim 0 h0) (H.mono fun _ h => h.2)⟩
  have hs : P.eval 1 < P.eval 0 := by
    apply lt_of_le_of_ne (bounds 1 h1).2
    intro H
    have hconst : P = C (P.eval 0) := by
      apply eq_of_infinite_eval_eq
      refine (Icc_infinite (show (-1:ℝ)<1 by norm_num)).mono ?_
      intro t ht
      have B := bounds t ht
      simpa using le_antisymm B.2 (H ▸ B.1)
    rw [hconst,natDegree_C] at hnc
    exact Nat.lt_irrefl _ hnc
  exact (hlim 1 h1).eventually_lt (hlim 0 h0) hs

end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004SquarePolarization.lean`

```lean
import KiwiLean.S0004.SquareCoefficient
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

/-! Finite-difference polarization of a rectangular product volume. First take
the differences in the coordinate squares, then the repeated diagonal body.
Only complementary assignment pairs have the surviving highest degree. -/
namespace KiwiLean.S0004
open Finset
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

noncomputable def squareDifferences : List ι → (Finset ι → ℝ) → Finset ι → ℝ
  | [], f, B => f B
  | i::A, f, B => squareDifferences A f (insert i B) - squareDifferences A f B

omit [Fintype ι] in
lemma squareDifferences_sum {κ : Type*} (A : List ι) (D : Finset κ) (f : κ → Finset ι → ℝ) (B : Finset ι) :
    squareDifferences A (fun B => ∑ j ∈ D, f j B) B = ∑ j ∈ D, squareDifferences A (f j) B := by
  induction A generalizing B with
  | nil => rfl
  | cons i A ih => simp only [squareDifferences,ih,Finset.sum_sub_distrib]

omit [Fintype ι] in
lemma squareDifferences_indicator (A : List ι) (hA : A.Nodup) (D B : Finset ι)
    (hAB : ∀ i ∈ A, i∉B) (v : ℝ) :
    squareDifferences A (fun B => if D ⊆ B then v else 0) B =
      if A.toFinset ⊆ D ∧ D ⊆ B ∪ A.toFinset then v else 0 := by
  induction A generalizing B with
  | nil => simp [squareDifferences]
  | cons i A ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hA
    have hiB := hAB i (List.mem_cons_self ..)
    have hAB' (j) (hj : j∈A) := hAB j (List.mem_cons_of_mem _ hj)
    have hABi (j) (hj : j∈A) : j∉insert i B := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hh
      · exact hi hj
      · exact hAB' j hj hh
    simp only [squareDifferences,ih hnd (insert i B) hABi,ih hnd B hAB',List.toFinset_cons,
      Finset.insert_subset_iff]
    have hu : insert i B ∪ A.toFinset = B ∪ insert i A.toFinset := by
      ext j; simp only [Finset.mem_union,Finset.mem_insert]; tauto
    rw [hu]
    by_cases hAD : A.toFinset ⊆ D
    · by_cases hiD : i∈D
      · have hb : ¬ D⊆B∪A.toFinset := by
          intro h; rcases Finset.mem_union.mp (h hiD) with hb | ha
          · exact hiB hb
          · exact hi (List.mem_toFinset.mp ha)
        simp [hAD,hiD,hb]
      · have hh : D ⊆ B ∪ insert i A.toFinset ↔ D ⊆ B ∪ A.toFinset := by
          constructor
          · intro h j hj
            rcases Finset.mem_union.mp (h hj) with hb | hh
            · exact Finset.mem_union_left _ hb
            · rcases Finset.mem_insert.mp hh with rfl | hh
              · exact (hiD hj).elim
              · exact Finset.mem_union_right _ hh
          · exact fun h => h.trans (Finset.union_subset_union_right (Finset.subset_insert ..))
        simp only [hh]
        simp [hAD,hiD]
    · simp [hAD]

/-- The box-square polarization kills exactly the pairs with a common retained
coordinate. This is the cancellation required before taking the diagonal difference. -/
theorem squareDifferences_assignments (l : List ι) (h : l.Nodup) (hu : l.toFinset=Finset.univ)
    (a : Finset ι → Finset ι → ℝ) :
    squareDifferences l (fun B => ∑ S : Finset ι, ∑ T : Finset ι,
      if Sᶜ ∪ Tᶜ ⊆ B then a S T else 0) ∅ =
      ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then a S T else 0 := by
  simp only [squareDifferences_sum,squareDifferences_indicator l h _ ∅ (by simp),hu,
    Finset.empty_union,Finset.subset_univ,and_true]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  have he : Finset.univ ⊆ Sᶜ ∪ Tᶜ ↔ Disjoint S T := by
    rw [Finset.disjoint_left]
    constructor
    · intro h j hs ht
      rcases Finset.mem_union.mp (h (Finset.mem_univ j)) with h | h
      · exact (Finset.mem_compl.mp h) hs
      · exact (Finset.mem_compl.mp h) ht
    · intro h j _
      by_cases hj : j∈S
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (h hj))
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hj)
  simp only [he]

lemma disjoint_card_lt_or_compl (s t : Finset ι) (h : Disjoint s t) :
    t=sᶜ ∨ s.card+t.card<Fintype.card ι := by
  have ht : t ⊆ sᶜ := fun j hj => Finset.mem_compl.mpr fun hs => Finset.disjoint_left.mp h hs hj
  by_cases he : t=sᶜ
  · exact Or.inl he
  · have hh : t.card < sᶜ.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩)
    have hcard := Finset.card_add_card_compl s
    omega

/-- The derivative-like factorial multiplier is the *actual* polarized-volume
normalization. A disjoint but non-complementary pair has insufficient diagonal
degree and disappears. -/
theorem diagonalDifferences_assignments (a : Finset ι → Finset ι → ℝ) :
    ((fwdDiff (1 : ℝ))^[Fintype.card ι] (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι,
        if Disjoint S T then a S T * q^(S.card+T.card) else 0)) 0 =
      (Fintype.card ι).factorial * ∑ S : Finset ι, a S Sᶜ := by
  classical
  let g (s t : Finset ι) : ℝ → ℝ := if Disjoint s t then a s t • (fun q : ℝ => q^(s.card+t.card)) else 0
  have hg (q : ℝ) (s t : Finset ι) : g s t q = if Disjoint s t then a s t*q^(s.card+t.card) else 0 := by
    by_cases h : Disjoint s t <;> simp [g,h]
  change ((fwdDiff (1 : ℝ))^[Fintype.card ι] (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι,
    if Disjoint S T then a S T*q^(S.card+T.card) else 0)) 0 = _
  have he : (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then a S T*q^(S.card+T.card) else 0) =
      ∑ S : Finset ι, ∑ T : Finset ι, g S T := by ext q; simp only [Finset.sum_apply,hg]
  rw [he]
  simp only [fwdDiff_iter_finsetSum,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single sᶜ]
  · simp only [g,disjoint_compl_right,ite_true,Finset.card_add_card_compl,fwdDiff_iter_const_smul,
      fwdDiff_iter_eq_factorial,Pi.smul_apply,smul_eq_mul]
    simp [mul_comm]
  · intro t _ ht
    by_cases h : Disjoint s t
    · have hlt := (disjoint_card_lt_or_compl s t h).resolve_left ht
      simp [g,h,fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt hlt]
    · simp [g,h,fwdDiff_iter_eq_sum_shift]
  · simp

#print axioms squareDifferences_assignments
#print axioms diagonalDifferences_assignments

end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004StrictAverage.lean`

```lean
import KiwiLean.S0004.SelectedCluster
import KiwiLean.S0004.ClusterPolynomial
import S0004QuasiconcaveLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Assemble the strict cluster comparison for actual finite sums of chain
volumes. The shift may depend continuously on the common compact rectangle of
endpoint samples. No polynomial, coefficient integrability, scaling limit, or
positive gap is postulated by the caller. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory Polynomial
open scoped Polynomial BigOperators Topology
noncomputable section

private lemma continuous_coeff_product {f g : ℝ → ℝ[X]}
    (hf : ∀j, Continuous (fun x => (f x).coeff j)) (hg : ∀j, Continuous (fun x => (g x).coeff j)) (j:ℕ) :
    Continuous (fun x => (f x*g x).coeff j) := by
  simp_rw [coeff_mul]
  exact continuous_finsetSum _ (fun i _ => (hf i.1).mul (hg i.2))

lemma continuous_shifted_coeff (P : ℝ[X]) (δ : ℝ) (j : ℕ) :
    Continuous (fun x : ℝ => (P.comp (C x + C δ * X)).coeff j) := by
  let F (t : ℝ) : ℝ[X] := C t + C δ * X
  have hF (i : ℕ) : Continuous (fun x => (F x).coeff i) := by
    simp only [F,coeff_add,coeff_C]
    by_cases h : i=0 <;> simp [h] <;> fun_prop
  have hpow (n : ℕ) (i : ℕ) : Continuous (fun x => ((F x)^n).coeff i) := by
    induction n generalizing i with
    | zero => simp; exact continuous_const
    | succ n ih => simp only [pow_succ]; exact continuous_coeff_product ih hF i
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [add_comp,coeff_add] using hp.add hq
  | monomial n c => simp only [monomial_comp,coeff_C_mul]; exact continuous_const.mul (hpow n j)

/-- The nontrivial assignments on the actual finite sample set. -/
def properAssignments (k : ℕ) : Finset (Finset (Fin (k+2))) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ Sᶜ.Nonempty)

lemma properAssignments_nonempty (k : ℕ) : (properAssignments k).Nonempty := by
  let i : Fin (k+2) := ⟨0,by omega⟩
  let j : Fin (k+2) := ⟨1,by omega⟩
  have ne : j≠i := by intro h; have H:=congrArg Fin.val h; omega
  refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,⟨j,?_⟩⟩⟩
  simpa using ne

/-- The true normalized polynomial of the surviving assignments. -/
def actualClusterPoly (k : ℕ) (a s b W : ℝ) : ℝ[X] :=
  clusterPolynomial (properAssignments k) (k+2) W
    (fun S => selectedWeight S a s b * selectedWeight Sᶜ a s b) Finset.card

lemma actualClusterPoly_nonconstant (k : ℕ) {a s b W : ℝ} (has : a<s) (hsb : s<b) (hW : 0<W) :
    0 < (actualClusterPoly k a s b W).natDegree := by
  apply clusterPolynomial_nonconstant _ (properAssignments_nonempty k) _ W hW
  · intro j _; exact mul_pos (selectedWeight_pos _ has hsb) (selectedWeight_pos _ has hsb)
  · intro j hj
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hj
    have H := j.card_add_card_compl
    simp only [Fintype.card_fin] at H
    exact ⟨Finset.card_pos.mpr h1,by have := Finset.card_pos.mpr h2; omega⟩

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

def rawClusterAverage (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) : ℝ :=
  ∑ S : Finset (Fin (k+2)), ∫ ω, selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
    selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ ∂μ

lemma averagedCluster_eq_raw_div (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) :
    averagedCluster μ k a s b B U V e = rawClusterAverage μ k a s b B U V e / e^k := by
  simp only [averagedCluster,rawClusterAverage,integral_div,Finset.sum_div]

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]

/-- Eventual *unscaled* strict gain at distinct physical clustered positions,
obtained from the all-assignment DCT and nonconstant shifted polynomial.
The remaining geometric inputs here, evenness and quasiconcavity at actual
positions, belong to the separate conditional Steiner/mixed-volume argument. -/
theorem strict_raw_cluster_average (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b W B δ : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B) (hW : 0<W) (hδ : δ≠0)
    (hμ : μ.real univ ≠ 0) (r : Ω → ℝ) (hr : Continuous r)
    (U V : ℝ → ClusterCeiling (k+2) Ω B)
    (hu : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (U t).limit ω = r ω + δ*t)
    (hv : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (V t).limit ω = W-(r ω + δ*t))
    (hqc : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1)
      (fun t => rawClusterAverage μ k a s b B (U t) (V t) e))
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1,
      rawClusterAverage μ k a s b B (U (-t)) (V (-t)) e = rawClusterAverage μ k a s b B (U t) (V t) e) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), rawClusterAverage μ k a s b B (U 1) (V 1) e <
      rawClusterAverage μ k a s b B (U 0) (V 0) e := by
  let P := actualClusterPoly k a s b W
  let Q := shiftedAverage μ P r δ
  let J (e t : ℝ) := averagedCluster μ k a s b B (U t) (V t) e
  have hj (e t : ℝ) : J e t = rawClusterAverage μ k a s b B (U t) (V t) e / e^k :=
    averagedCluster_eq_raw_div ..
  have hnc : 0<Q.natDegree := shiftedAverage_nonconstant μ P r δ hδ hμ (actualClusterPoly_nonconstant k has hsb hW)
  have hqcJ : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1) (J e) := by
    filter_upwards [hqc,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hq he0
    simp_rw [show J e = (fun z : ℝ => z/e^k) ∘ (fun t => rawClusterAverage μ k a s b B (U t) (V t) e) by funext t; exact hj e t]
    exact QuasiconcaveOn.monotone_comp (fun _ _ h => div_le_div_of_nonneg_right h (pow_pos he0 k).le) hq
  have heJ : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1, J e (-t)=J e t :=
    he.mono (fun e H t ht => by rw [hj,hj,H t ht])
  have hi (j : ℕ) : Integrable (fun ω => (P.comp (C (r ω)+C δ*X)).coeff j) μ :=
    ((continuous_shifted_coeff P δ j).comp hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lim (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : Tendsto (fun e => J e t) (𝓝[>] (0:ℝ)) (𝓝 (Q.eval t)) := by
    have H := tendsto_averagedCluster μ has hsb hB (U t) (V t)
    have heq : (∑ S ∈ properAssignments k, ∫ ω, selectedWeight S a s b * (U t).limit ω^S.card *
      (selectedWeight Sᶜ a s b * (V t).limit ω^Sᶜ.card) ∂μ) = Q.eval t := by
      rw [eval_shiftedAverage μ P r δ hδ (fun j _ => hi j) t]
      simp only [P,actualClusterPoly,clusterPolynomial_eval]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro S _
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        rw [hu t ht ω,hv t ht ω,Finset.card_compl,Fintype.card_fin]
        ring
      · intro S _
        apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        fun_prop
    exact heq ▸ H
  have H := eventually_strict_comparison_of_cluster J Q hnc hqcJ heJ lim
  filter_upwards [H,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hh he0
  rw [hj,hj] at hh
  exact (div_lt_div_iff_of_pos_right (pow_pos he0 k)).mp hh

#print axioms strict_raw_cluster_average
end
end KiwiLean.S0004
```
