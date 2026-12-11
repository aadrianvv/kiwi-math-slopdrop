import KiwiLean.Wave4_5SpernerSupport.GeometricLedger
import KiwiLean.Wave4_5SpernerSupport.DiameterBound
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Weighted and mesh-q Sperner bounds for actual triangulations, with Euclidean grid specialization. -/

namespace KiwiLean.Wave4_5
open Set Finset InnerProductSpace

/-- The full arbitrary-subdivision weighted diameter inequality, with
no external incidence hypothesis. The chart recovers geometric distances
by the chosen outer simplex edge basis; `δ` can be the exact diameter. -/
theorem geometric_sperner_weighted_diameter {V E : Type*} [LinearOrder V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d)]
    (b : Module.Basis (Fin d) ℝ E) (o : Orientation ℝ E (Fin d))
    (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (l : V → Fin (d+1)) (hS : ∀ v, p v (l v) ≠ 0)
    (δ : (Fin (d+1) → V) → ℝ) (D : ℝ) (hD : 0 < D)
    (hδ : ∀ w ∈ regionOrderedCells K hfin (d+1) e, 0 ≤ δ w)
    (hx : ∀ w ∈ regionOrderedCells K hfin (d+1) e, ∀ i : Fin d,
      ‖baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))‖ ≤ δ w)
    (hy : ∀ a z : Fin (d+1), ‖baryPoint b (unitLabel a) - baryPoint b (unitLabel z)‖ ≤ D)
    (r : ℕ) (hr : r ≤ d) :
    o.volumeForm b / D^r ≤
      ∑ w ∈ (regionOrderedCells K hfin (d+1) e).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card), δ w ^ (d-r) := by
  classical
  let c := orientedChain (regionOrderedCells K hfin (d+1) e) p
  have hsum (v : V) (hv : Active c v) : ∑ i, p v i = 1 := by
    obtain ⟨w,hw,j,rfl⟩ := hv
    obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells K hfin _ e _).mp hw
    have hh : labeledFace e s hc j ∈ e '' (s : Set _) :=
      range_labeledFace e s hc ▸ mem_range_self j
    obtain ⟨u,_,hu⟩ := hh
    rw [← hu,hp,homBary_sum]
  exact sperner_weighted_diameter_of_facetLedger b o c p l
    (geometric_facet_ledger d K hfin hK e p hp) hS hsum
    (fun w _ => orientedChain_weight _ _ w) δ D hD hδ hx hy r hr

/-- The corresponding mesh count for every geometric triangulation.
The geometric estimate needed for any concrete mesh is isolated in `hmeshCell`. -/
theorem geometric_sperner_mesh_count {V E : Type*} [LinearOrder V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d)]
    (b : Module.Basis (Fin d) ℝ E) (o : Orientation ℝ E (Fin d))
    (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (l : V → Fin (d+1)) (hS : ∀ v, p v (l v) ≠ 0)
    (mesh D : ℝ) (hm : 0 < mesh) (hD : 0 < D)
    (hmeshCell : ∀ w ∈ regionOrderedCells K hfin (d+1) e, ∀ i : Fin d,
      ‖baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))‖ ≤ mesh)
    (hy : ∀ a z : Fin (d+1), ‖baryPoint b (unitLabel a) - baryPoint b (unitLabel z)‖ ≤ D)
    (r : ℕ) (hr : r ≤ d) :
    o.volumeForm b / (D^r * mesh^(d-r)) ≤
      ((regionOrderedCells K hfin (d+1) e).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card := by
  classical
  apply sperner_mesh_count_of_weighted _ r d (fun _ => mesh) mesh D _ hm hD
    (fun _ _ => ⟨hm.le,le_rfl⟩)
  exact geometric_sperner_weighted_diameter b o K hfin hK e p hp l hS
    (fun _ => mesh) D hD (fun _ _ => hm.le) hmeshCell hy r hr

/-- The uniform mesh-q lower bound: for cells of diameter at most M/q,
the number with at least r+1 labels grows as q^(d-r), with explicit constant. -/
theorem geometric_sperner_mesh_q {V E : Type*} [LinearOrder V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d)]
    (b : Module.Basis (Fin d) ℝ E) (o : Orientation ℝ E (Fin d))
    (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (l : V → Fin (d+1)) (hS : ∀ v, p v (l v) ≠ 0)
    (M D q : ℝ) (hM : 0 < M) (hD : 0 < D) (hq : 0 < q)
    (hmeshCell : ∀ w ∈ regionOrderedCells K hfin (d+1) e, ∀ i : Fin d,
      ‖baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))‖ ≤ M/q)
    (hy : ∀ a z : Fin (d+1), ‖baryPoint b (unitLabel a) - baryPoint b (unitLabel z)‖ ≤ D)
    (r : ℕ) (hr : r ≤ d) :
    (o.volumeForm b / (D^r * M^(d-r))) * q^(d-r) ≤
      ((regionOrderedCells K hfin (d+1) e).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card := by
  convert geometric_sperner_mesh_count b o K hfin hK e p hp l hS
    (M/q) D (div_pos hM hq) hD hmeshCell hy r hr using 1
  rw [div_pow]
  field_simp [hM.ne',hD.ne',hq.ne']

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5

/-- Coordinate mesh estimates give the Euclidean mesh bound used for the
lattice simplex. This is valid for each actual pair of vertices. -/
theorem euclidean_norm_le_sqrt_card_mul {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (M : ℝ) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, x i ^ 2 = ∑ i, |x i| ^ 2 := by simp
    _ ≤ ∑ _ : ι, M^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
    _ = _ := by simp [nsmul_eq_mul]

theorem normalized_lattice_pair_mesh {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) (q : ℝ) (hq : 0 < q)
    (hcoord : ∀ i, |u i - v i| ≤ 2) :
    ‖q⁻¹ • (u-v)‖ ≤ 2 * Real.sqrt (Fintype.card ι : ℝ) / q := by
  have hh : ‖u-v‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * 2 :=
    euclidean_norm_le_sqrt_card_mul (u-v) 2 (by norm_num) hcoord
  have hq' := inv_nonneg.mpr hq.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq']
  calc
    q⁻¹ * ‖u-v‖ ≤ q⁻¹ * (Real.sqrt (Fintype.card ι : ℝ) * 2) :=
      mul_le_mul_of_nonneg_left hh hq'
    _ = 2 * Real.sqrt (Fintype.card ι : ℝ) / q := by rw [div_eq_mul_inv]; ring

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Finset InnerProductSpace

/-- The ambient Euclidean hyperplane of differences between simplex points. -/
noncomputable def zeroSumSpace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (d+1))) :=
  LinearMap.ker (∑ i : Fin (d+1), (LinearMap.proj i :
    (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin (d+1) → ℝ)).toLinearMap)

theorem mem_zeroSumSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin (d+1))) :
    x ∈ zeroSumSpace d ↔ ∑ i, x i = 0 := by
  simp [zeroSumSpace,LinearMap.sum_apply,LinearMap.comp_apply]

noncomputable def tailOfZeroSum (d : ℕ) : zeroSumSpace d →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x.val i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tailOfZeroSum_bijective (d : ℕ) : Function.Bijective (tailOfZeroSum d) := by
  constructor
  · intro x y he
    have hx := (mem_zeroSumSpace x.val).mp x.property
    have hy := (mem_zeroSumSpace y.val).mp y.property
    rw [Fin.sum_univ_succ] at hx hy
    have hh (i : Fin d) : x.val i.succ = y.val i.succ := congrFun he i
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun u => hh u) i
    have hs : ∑ j : Fin d, x.val j.succ = ∑ j : Fin d, y.val j.succ := Finset.sum_congr rfl (fun i _ => hh i)
    linarith
  · intro v
    let x : EuclideanSpace ℝ (Fin (d+1)) := WithLp.toLp 2 (Fin.cons (-∑ i, v i) v)
    have hx : x ∈ zeroSumSpace d := by
      rw [mem_zeroSumSpace,Fin.sum_univ_succ]
      change -(∑ i, v i) + ∑ i, v i = 0
      ring
    exact ⟨⟨x,hx⟩,rfl⟩

noncomputable def zeroSumTailEquiv (d : ℕ) : zeroSumSpace d ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofBijective (tailOfZeroSum d) (tailOfZeroSum_bijective d)

noncomputable def gridEdgeBasis (d : ℕ) : Module.Basis (Fin d) ℝ (zeroSumSpace d) :=
  (Pi.basisFun ℝ (Fin d)).map (zeroSumTailEquiv d).symm

/-- Computing differences via the edge basis is exactly the original
Euclidean difference of the full barycentric-coordinate vectors. -/
theorem grid_baryPoint_sub {d : ℕ} (x y : Fin (d+1) → ℝ)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) :
    (baryPoint (gridEdgeBasis d) x - baryPoint (gridEdgeBasis d) y).val =
      WithLp.toLp 2 (x-y) := by
  let z : EuclideanSpace ℝ (Fin (d+1)) := WithLp.toLp 2 (x-y)
  have hz : z ∈ zeroSumSpace d := by
    rw [mem_zeroSumSpace]
    change ∑ i, (x i - y i) = 0
    rw [Finset.sum_sub_distrib,hx,hy,sub_self]
  have hb (u : Fin (d+1) → ℝ) :
      zeroSumTailEquiv d (baryPoint (gridEdgeBasis d) u) = fun i => u i.succ := by
    simp [baryPoint,gridEdgeBasis]
  have H : baryPoint (gridEdgeBasis d) x - baryPoint (gridEdgeBasis d) y =
      (⟨z,hz⟩ : zeroSumSpace d) := by
    apply (zeroSumTailEquiv d).injective
    rw [map_sub,hb,hb]
    rfl
  rw [H]

theorem grid_baryPoint_mesh {d : ℕ} (x y : Fin (d+1) → ℝ)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) (q : ℝ) (hq : 0 < q)
    (hcoord : ∀ i, |x i - y i| ≤ 2/q) :
    ‖baryPoint (gridEdgeBasis d) x - baryPoint (gridEdgeBasis d) y‖ ≤
      2 * Real.sqrt (d+1:ℝ) / q := by
  have hh : ‖WithLp.toLp 2 (x-y)‖ ≤ Real.sqrt (Fintype.card (Fin (d+1)) : ℝ) * (2/q) :=
    euclidean_norm_le_sqrt_card_mul _ _ (by positivity) hcoord
  change ‖(baryPoint (gridEdgeBasis d) x - baryPoint (gridEdgeBasis d) y).val‖ ≤ _
  rw [grid_baryPoint_sub x y hx hy]
  simpa [Fintype.card_fin,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using hh

theorem unitLabel_sum {d : ℕ} (a : Fin (d+1)) : ∑ i, unitLabel a i = 1 := by
  simp [unitLabel]

/-- Every pair of outer unit-simplex vertices is at distance at most √2
in the actual Euclidean hyperplane metric. -/
theorem grid_outer_diameter {d : ℕ} (a b : Fin (d+1)) :
    ‖baryPoint (gridEdgeBasis d) (unitLabel a) - baryPoint (gridEdgeBasis d) (unitLabel b)‖ ≤
      Real.sqrt 2 := by
  by_cases hab : a=b
  · subst b
    simp
  change ‖(baryPoint (gridEdgeBasis d) (unitLabel a) -
    baryPoint (gridEdgeBasis d) (unitLabel b)).val‖ ≤ _
  rw [grid_baryPoint_sub _ _ (unitLabel_sum a) (unitLabel_sum b)]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num)]
  change (∑ i, (unitLabel a i - unitLabel b i)^2) ≤ 2
  have H (i) : (unitLabel a i - unitLabel b i)^2 = unitLabel a i + unitLabel b i := by
    by_cases ha : i=a
    · subst i; simp [unitLabel,hab]
    · by_cases hb : i=b <;> simp [unitLabel,ha,hb,Ne.symm hab]
  simp only [H,Finset.sum_add_distrib,unitLabel_sum]
  norm_num

theorem grid_finrank (d : ℕ) : Module.finrank ℝ (zeroSumSpace d) = d := by
  simpa using (zeroSumTailEquiv d).finrank_eq

/-- Kernel-checked grid lower bound for every geometric subdivision with
the source's coordinate pair bound 2/q. It is not a finite grid search. -/
theorem geometric_sperner_grid_lower_bound {V : Type*} [LinearOrder V]
    {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x)
    (l : V → Fin (d+1)) (hS : ∀ v, p v (l v) ≠ 0)
    (q : ℝ) (hq : 0 < q)
    (hcoord : ∀ w ∈ regionOrderedCells K hfin (d+1) e, ∀ i : Fin d, ∀ j,
      |p (w i.succ) j - p (w 0) j| ≤ 2/q)
    (r : ℕ) (hr : r ≤ d) :
    let b := gridEdgeBasis d
    letI : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
    (b.orientation.volumeForm b / ((Real.sqrt 2)^r * (2 * Real.sqrt (d+1:ℝ))^(d-r))) *
      q^(d-r) ≤
      ((regionOrderedCells K hfin (d+1) e).filter
        (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card := by
  dsimp only
  let : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
  let b := gridEdgeBasis d
  have hsum (w : Fin (d+1) → V) (hw : w ∈ regionOrderedCells K hfin (d+1) e) (j : Fin (d+1)) :
      ∑ i, p (w j) i = 1 := by
    obtain ⟨s,_,hc,rfl⟩ := (mem_regionOrderedCells K hfin _ e _).mp hw
    have hh := range_labeledFace e s hc ▸ (mem_range_self j : labeledFace e s hc j ∈ range (labeledFace e s hc))
    obtain ⟨x,_,hx⟩ := hh
    rw [← hx,hp,homBary_sum]
  exact geometric_sperner_mesh_q b b.orientation K hfin hK e p hp l hS
    (2 * Real.sqrt (d+1:ℝ)) (Real.sqrt 2) q (by positivity) (by positivity) hq
    (fun w hw i => grid_baryPoint_mesh _ _ (hsum w hw _) (hsum w hw _) q hq (hcoord w hw i))
    grid_outer_diameter r hr

theorem grid_volume_positive {d : ℕ} (hd : 0 < d) :
    let b := gridEdgeBasis d
    letI : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
    0 < b.orientation.volumeForm b := by
  dsimp only
  let : Fact (Module.finrank ℝ (zeroSumSpace d) = d) := ⟨grid_finrank d⟩
  let b := gridEdgeBasis d
  let o := b.orientation
  let B := o.finOrthonormalBasis hd (grid_finrank d)
  have he : B.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  rw [o.volumeForm_robust B he]
  exact (B.toBasis.orientation_eq_iff_det_pos b).mp he

end KiwiLean.Wave4_5

#print axioms KiwiLean.Wave4_5.geometric_facet_ledger
#print axioms KiwiLean.Wave4_5.geometric_sperner_weighted_diameter
#print axioms KiwiLean.Wave4_5.geometric_sperner_mesh_q
#print axioms KiwiLean.Wave4_5.geometric_sperner_grid_lower_bound
#print axioms KiwiLean.Wave4_5.grid_volume_positive
