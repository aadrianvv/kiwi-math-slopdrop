import KiwiLean.R404.Dec23ClusterBandIdentity
import KiwiLean.R404.Dec23UnmarkedAreaObservable
import KiwiLean.R398.ArmDomain

/-! The area ensemble lives in the equilateral complex plane whereas the
bounded lattice aperture was proved in the axial lattice sup metric. A
linear chart transports the two measured supports; Euclidean circle
calibration is kept separate. The binary radial detector below is exactly
the detector of the physical Bernoulli cluster, not a comparable surrogate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def areaAxialChart : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re-z.im/Real.sqrt 3, 2*z.im/Real.sqrt 3)
  invFun u := ⟨u.1+u.2/2,Real.sqrt 3*u.2/2⟩
  left_inv z := by
    apply Complex.ext <;> dsimp <;> field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)] <;> ring
  right_inv u := by
    apply Prod.ext <;> dsimp <;> field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def areaPoint (R:ℝ) (x:Site):ℝ×ℝ:=areaAxialChart (R⁻¹ • center x)

theorem areaPoint_coordinates (R:ℝ) (x:Site):
    areaPoint R x=((x.1:ℝ)/R,(x.2:ℝ)/R):=by
  apply Prod.ext
  · change R⁻¹*((x.1:ℝ)+(x.2:ℝ)/2)-(R⁻¹*(Real.sqrt 3*(x.2:ℝ)/2))/Real.sqrt 3=_
    rw [div_eq_mul_inv (x.1:ℝ) R]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]
    <;> ring
  · change 2*(R⁻¹*(Real.sqrt 3*(x.2:ℝ)/2))/Real.sqrt 3=_
    rw [div_eq_mul_inv (x.2:ℝ) R]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]
    <;> ring

theorem areaPoint_dist {R:ℝ} (rp:0<R) (x y:Site):
    dist (areaPoint R x) (areaPoint R y) = (latticeDist x y:ℝ)/R:=by
  simp only [areaPoint_coordinates,Prod.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos rp,
    latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,Nat.cast_max,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  rw [abs_sub_comm (x.1:ℝ),abs_sub_comm (x.2:ℝ),max_div_div_right rp.le]

theorem areaPoint_cell {R:ℝ} (rp:0<R) (x z:Site) (t:ℕ):
    z∈reservoirCore x t ↔ dist (areaPoint R x) (areaPoint R z)≤((t/20:ℕ):ℝ)/R:=by
  rw [mem_reservoirCore,areaPoint_dist rp,div_le_div_iff_of_pos_right rp]
  exact_mod_cast Iff.rfl

def areaFiniteSupport (R:ℝ) (C:Finset Site) (h:C.Nonempty):NonemptyCompacts (ℝ×ℝ) where
  carrier:=areaPoint R '' (C:Set Site)
  isCompact':=(C.finite_toSet.image _).isCompact
  nonempty':=h.to_set.image _

theorem finite_view_radius_max {R:ℝ} (rp:0<R) (C:Finset Site) (h:C.Nonempty) (z:Site):
    ∃y∈C,UnmarkedArea.viewRadius (areaFiniteSupport R C h) (areaPoint R z)=(latticeDist z y:ℝ)/R ∧
        ∀x∈C,latticeDist z x≤latticeDist z y:=by
  obtain ⟨y,hy,top⟩:=C.exists_max_image (latticeDist z) h
  let S:=areaFiniteSupport R C h
  have B:0≤(latticeDist z y:ℝ)/R:=div_nonneg (Nat.cast_nonneg _) rp.le
  have cap:UnmarkedArea.viewRadius S (areaPoint R z)≤(latticeDist z y:ℝ)/R:=by
    apply (UnmarkedArea.viewRadius_le_iff S _ B).mpr
    rintro u ⟨x,hx,rfl⟩
    rw [dist_comm,areaPoint_dist rp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast top x hx) rp.le
  have opp:dist (areaPoint R y) (areaPoint R z)≤UnmarkedArea.viewRadius S (areaPoint R z):=
    (UnmarkedArea.viewRadius_le_iff S _ dist_nonneg).mp le_rfl _ ⟨y,hy,rfl⟩
  rw [dist_comm,areaPoint_dist rp] at opp
  exact ⟨y,hy,le_antisymm cap opp,top⟩

/-- Literal Bernoulli band equals the finite measured-support test.
The normalized total mass is card(C)/n. The farthest (Hausdorff)
viewing radius is read in the transported axial metric. -/
theorem finite_cluster_weight_is_area_test {R:ℝ} (rp:0<R) (C:Finset Site) (h:C.Nonempty)
    {n:ℕ} (np:0<n) (m s:ℕ) (z:Site):
    let r:=UnmarkedArea.viewRadius (areaFiniteSupport R C h) (areaPoint R z)
    clusterBandWeight n m s (C:Set Site) z=
      if 1≤(C.card:ℝ)/(n:ℝ) ∧ (C.card:ℝ)/(n:ℝ)<2 ∧ r<(m:ℝ)/R ∧ (s:ℝ)/R≤r then 1 else 0:=by
  intro r
  obtain ⟨y,hy,e,top⟩:=finite_view_radius_max rp C h z
  change r=(latticeDist z y:ℝ)/R at e
  have near (j:ℕ):(∃x∈(C:Set Site),j≤latticeDist z x)↔(j:ℝ)/R≤r:=by
    rw [e,div_le_div_iff_of_pos_right rp]
    constructor
    · rintro ⟨x,hx,low⟩
      exact_mod_cast low.trans (top x hx)
    · intro H
      exact ⟨y,hy,by exact_mod_cast H⟩
  have pos:0<(n:ℝ):=Nat.cast_pos.mpr np
  have lo:((n:ℕ∞)≤(C:Set Site).encard) ↔ 1≤(C.card:ℝ)/(n:ℝ):=by
    rw [Set.encard_coe_eq_coe_finsetCard,le_div_iff₀ pos,one_mul]
    exact_mod_cast Iff.rfl
  have hi:((C:Set Site).encard < ((2*n:ℕ):ℕ∞)) ↔ (C.card:ℝ)/(n:ℝ)<2:=by
    rw [Set.encard_coe_eq_coe_finsetCard,div_lt_iff₀ pos]
    exact_mod_cast Iff.rfl
  simp only [clusterBandWeight,lo,hi,near,not_le]

#print axioms areaPoint_cell
#print axioms finite_view_radius_max
#print axioms finite_cluster_weight_is_area_test
end KiwiLean.R404.Triangular.RecordCross
end
