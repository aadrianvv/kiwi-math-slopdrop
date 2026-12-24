import KiwiLean.R404.Dec23GPSOccupiedHexBags
import KiwiLean.R404.Dec23GPSPhysicalClusterBag

/-! The precise planar ensemble in the unmarked critical cluster theorem
determines the finite-network port state: closed occupied hexagons are
uniformly close to their own centers, and the continuous inverse physical
chart carries *all* these centers to their very same axial lattice cluster.
Multiple seeds of the same component cause no multiplicity in either bag. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.GPSNetwork
open GPSPlane GPSWire

def axialInverse (z:GPSPlane.Plane):ℝ×ℝ:=(z 0-z 1/Real.sqrt 3,2*(z 1)/Real.sqrt 3)
theorem cont_axialInverse : Continuous axialInverse:=by unfold axialInverse;fun_prop

theorem inverse_mesh (R:ℝ) (i:Site): axialInverse (GPSPlane.scaled R i)=axialMesh R i:=by
  have sq:Real.sqrt 3≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
  apply Prod.ext <;>
    simp [axialInverse,GPSPlane.scaled,equilateral,PiLp.smul_apply,smul_eq_mul,axialMesh,latticeCoordinates]
    <;> (field_simp [sq] <;> ring)

def axialBag (K:Ensemble GPSPlane.Plane):Ensemble (ℝ×ℝ):=K.map (NonemptyCompacts.map axialInverse cont_axialInverse)
  cont_axialInverse.nonemptyCompacts_map
theorem cont_axialBag:Continuous axialBag:=cont_axialInverse.nonemptyCompacts_map.compacts_map

abbrev Seed (U:Set Site) (h:ℕ):= {z:Site//largeSeed U h z}

def seedSites (U:Set Site) (fu:U.Finite) (h:ℕ) (i:Seed U h):Finset Site:=
  ((show (baseComponent U i.val).Finite from fu.subset (fun _ hx=>(show Walk U i.val _ from hx).target_mem))).toFinset

theorem seedSites_coe (U:Set Site) (fu:U.Finite) (h:ℕ) (i:Seed U h):
    (seedSites U fu h i:Set Site)=baseComponent U i.val:=by
  ext z;exact Set.Finite.mem_toFinset _

theorem seedSites_live (U:Set Site) (fu:U.Finite) (h:ℕ) (i:Seed U h):
    (seedSites U fu h i).Nonempty :=
  ⟨i.val,show i.val∈(seedSites U fu h i:Set Site) by rw [seedSites_coe];exact Walk.refl i.prop.1⟩

theorem finite_seeds (U:Set Site) (fu:U.Finite) (h:ℕ):Finite (Seed U h):=
  Set.finite_coe_iff.mpr ((show {i:Site|largeSeed U h i}.Finite from fu.subset (fun _ H=>H.1)))

def oldHexBag {R:ℝ} (rp:0<R) (U:Set Site) (fu:U.Finite) (h:ℕ):Ensemble GPSPlane.Plane:=by
  letI : Finite (Seed U h):=finite_seeds U fu h
  exact physicalBag (fun i:Seed U h=>hexPiece rp (seedSites U fu h i) (seedSites_live U fu h i))

theorem chart_center_piece (R:ℝ) (U:Set Site) (fu:U.Finite) (h:ℕ) (i:Seed U h):
    (centerPiece R (seedSites U fu h i) (seedSites_live U fu h i)).map axialInverse cont_axialInverse=seedPiece R U fu h i :=by
  apply NonemptyCompacts.ext
  change axialInverse '' (GPSPlane.scaled R '' (seedSites U fu h i:Set Site))=axialMesh R '' baseComponent U i.val
  rw [seedSites_coe,image_image]
  exact congrArg (fun f:Site→ℝ×ℝ=>f '' baseComponent U i.val) (funext (inverse_mesh R))

theorem hex_bag_to_meshBag {J:Type*} {l:Filter J} {R:J→ℝ} (rp:∀j,0<R j)
    (U:J→Set Site) (fu:∀j,(U j).Finite) (h:J→ℕ)
    (m:Tendsto (fun j=>(R j)⁻¹) l (𝓝 0)) {H:Ensemble GPSPlane.Plane}
    (unmarked:Tendsto (fun j=>oldHexBag (rp j) (U j) (fu j) (h j)) l (𝓝 H)):
    Tendsto (fun j=>meshBag (R j) (U j) (fu j) (h j)) l (𝓝 (axialBag H)):=by
  let I:=fun j=>Seed (U j) (h j)
  let : ∀j,Finite (I j):=fun j=>finite_seeds _ (fu j) _
  let K:=fun j=>seedSites (U j) (fu j) (h j)
  let yes:=fun j=>seedSites_live (U j) (fu j) (h j)
  let B:=fun j=>physicalBag (fun i:I j=>centerPiece (R j) (K j i) (yes j i))
  have c:Tendsto B l (𝓝 H):=centers_of_hex_limit rp I K yes m unmarked
  have eq (j:J):axialBag (B j)=meshBag (R j) (U j) (fu j) (h j):=by
    apply Compacts.ext
    change NonemptyCompacts.map axialInverse cont_axialInverse '' Set.range _=Set.range _
    ext y;constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨i,(chart_center_piece _ _ _ _ _).symm⟩
    · rintro ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,chart_center_piece _ _ _ _ _⟩
  have G: Tendsto (fun j=>axialBag (B j)) l (𝓝 (axialBag H)):=(cont_axialBag.tendsto H).comp c
  simpa only [eq] using G

#print axioms chart_center_piece
#print axioms hex_bag_to_meshBag
end KiwiLean.R404.Triangular.GPSNetwork
