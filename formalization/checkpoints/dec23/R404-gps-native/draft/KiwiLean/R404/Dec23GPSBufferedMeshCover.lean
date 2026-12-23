import KiwiLean.R404.Dec23GPSFixedPatchCover

/-! Fixed strictly nested charts: an independent discretization of a
strictly smaller connector always sits inside both independent parent
discretizations. All rounding errors are paid in physical coordinates;
equality of different polygon discretization conventions is unnecessary. -/
noncomputable section
open Real Set Metric Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Grid

/-- A common obstacle clearance also includes the outer frame. It may be
a minimum over any finite set of signed face clearances; no global shape
of the perforated frame enters the proof. -/
def patchMargin (z:ℝ×ℝ) (r a:ℝ) (clear:(ℝ×ℝ)→ℝ):Set (ℝ×ℝ):=
  {y|dist y z<r ∧ a<clear y}

theorem nested_mesh_cover {R η e:ℝ} (rp:0<R) (ep:0<e) (small:4*e≤η)
    {h:ℕ} (size:(h+1:ℝ)<(η/2)*R)
    (clear:(ℝ×ℝ)→ℝ) (P:Site→Set Site) (K:Site→Site→Set Site)
    (pIn:∀j,axialMesh R ⁻¹' patchMargin (center η j) (3*η-e) e clear⊆P j)
    (pOut:∀j,P j⊆axialMesh R ⁻¹' patchMargin (center η j) (3*η+e) (-e) clear)
    (kIn:∀i j,axialMesh R ⁻¹' (patchMargin (center η i) (2*η-e) (3*e) clear∩
                         patchMargin (center η j) (2*η-e) (3*e) clear)⊆K i j)
    (kOut:∀i j,K i j⊆axialMesh R ⁻¹' (patchMargin (center η i) (2*η+e) e clear∩
                         patchMargin (center η j) (2*η+e) e clear))
    (U:Set Site):
    let pick:=fun z=>address η (axialMesh R z)
    let D:=U∩{x|3*e<clear (axialMesh R x)}
    (∀j,U∩P j⊆U∩{x| -e<clear (axialMesh R x)}) ∧
    (∀x∈D,D∩boxAround x h⊆P (pick x)) ∧
    (∀x∈D,∀y∈D,adjacent x y→D∩boxAround x h⊆K (pick x) (pick y)) ∧
    (∀i j,U∩K i j⊆(U∩P i)∩P j):=by
  dsimp only
  have η0:0<η:=by linarith only [ep,small]
  have close (x z:Site) (near:latticeDist x z≤h+1):
      dist (axialMesh R z) (center η (address η (axialMesh R x)))<2*η-e:=by
    have d:dist (axialMesh R z) (axialMesh R x)<η/2:=by
      rw [dist_comm,dist_scaledCoordinates rp];apply (div_lt_iff₀ rp).mpr
      exact (show (latticeDist x z:ℝ)≤h+1 by exact_mod_cast near).trans_lt size
    exact (dist_triangle _ (axialMesh R x) _).trans_lt (by linarith only [d,rounding η0 (axialMesh R x),small,ep])
  refine ⟨fun j x hx=>⟨hx.1,(pOut j hx.2).2⟩,?_,?_,?_⟩
  · intro x _ z hz
    have d:=close x z ((show latticeDist x z≤h from hz.2).trans (Nat.le_succ h))
    exact pIn _ ⟨by linarith only [d,η0],by have k:3*e<clear (axialMesh R z):=hz.1.2;linarith only [k,ep]⟩
  · intro x _ y _ ad z hz
    have dz:latticeDist x z≤h:=hz.2
    have yd: latticeDist y z≤h+1:=by
      have :=(latticeDist_triangle y x z).trans (Nat.add_le_add (adjacent_latticeDist_le_one (adjacent_symm ad)) dz)
      omega
    exact kIn _ _ ⟨⟨close x z (dz.trans (Nat.le_succ h)),hz.1.2⟩,⟨close y z yd,hz.1.2⟩⟩
  · intro i j z hz
    obtain ⟨a,b⟩:=kOut i j hz.2
    have shift:2*η+e≤3*η-e:=by linarith only [small,ep]
    exact ⟨⟨hz.1,pIn _ ⟨a.1.trans_le shift,a.2⟩⟩,pIn _ ⟨b.1.trans_le shift,b.2⟩⟩

#print axioms nested_mesh_cover
end KiwiLean.R404.Triangular.GPSNetwork.Grid
