import KiwiLean.R404.Dec23GPSMonotoneBalls
import KiwiLean.R404.TriangularSpatialRounding
import Mathlib.Topology.MetricSpace.Closeds

/-! Continuity of a physical marked-ball port under a joint Hausdorff matching
of the *unmodified* critical clusters and arbitrary moving marked centers. A
lattice point adjacent to a box need not be in the box: its exact one-mesh
overshoot is kept. No transversality at any prescribed radius is assumed. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.Triangular.GPSNetwork

def axialMesh (R:ℝ) (i:Site):ℝ×ℝ:=R⁻¹ • latticeCoordinates i

/-- Ordinary and one-step enlarged boundary contacts can be tested at once.
This is the actual cell predicate of the port graph, not an independently
selected observable postulated to converge. -/
def siteHit (K D:Set Site):Prop:=(K∩D).Nonempty

theorem site_incidence_bounds {R:ℝ} (rp:0<R) (i:Site) (r:ℕ) (K D:Set Site)
    (inside:boxAround i r⊆D) (outside:D⊆collar (boxAround i r))
    (C:NonemptyCompacts (ℝ×ℝ)) (literal:(C:Set (ℝ×ℝ))=axialMesh R '' K) :
    (infDist (axialMesh R i) C < (r:ℝ)/R → siteHit K D) ∧
    (siteHit K D → infDist (axialMesh R i) C≤(r:ℝ)/R+1/R) := by
  constructor
  · intro lt
    obtain ⟨p,hp,distp⟩:=(infDist_lt_iff C.nonempty).mp lt
    rw [literal] at hp
    obtain ⟨z,hz,rfl⟩:=hp
    change dist (R⁻¹ • latticeCoordinates i) (R⁻¹ • latticeCoordinates z)<_ at distp
    rw [dist_scaledCoordinates rp] at distp
    have d:(latticeDist i z:ℝ)<(r:ℝ):=(div_lt_div_iff_of_pos_right rp).mp distp
    have L:latticeDist i z≤r:=by exact_mod_cast d.le
    exact ⟨z,hz,inside L⟩
  · rintro ⟨z,hz,mem⟩
    obtain ⟨w,wi,e|ad⟩:=outside mem
    · have h:axialMesh R w∈C:=by
        change axialMesh R w∈(C:Set (ℝ×ℝ));rw [literal];exact ⟨z,hz,congrArg (axialMesh R) e⟩
      have u:=infDist_le_dist_of_mem (x:=axialMesh R i) h
      rw [show dist (axialMesh R i) (axialMesh R w)=(latticeDist i w:ℝ)/R from dist_scaledCoordinates rp _ _] at u
      exact u.trans ((div_le_div_of_nonneg_right (by exact_mod_cast (show latticeDist i w≤r from wi)) rp.le).trans (le_add_of_nonneg_right (by positivity)))
    · have h:axialMesh R z∈C:=by
        change axialMesh R z∈(C:Set (ℝ×ℝ));rw [literal];exact ⟨z,hz,rfl⟩
      have u:=infDist_le_dist_of_mem (x:=axialMesh R i) h
      rw [show dist (axialMesh R i) (axialMesh R z)=(latticeDist i z:ℝ)/R from dist_scaledCoordinates rp _ _] at u
      have L:latticeDist i z≤r+1:=(latticeDist_triangle i w z).trans (Nat.add_le_add (show latticeDist i w≤r from wi)
        (adjacent_latticeDist_le_one (adjacent_symm ad)))
      apply u.trans
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast L) rp.le

theorem actual_port_stable {J:Type*} {l:Filter J} {R:J→ℝ} (pos:∀ᶠ n in l,0<R n)
    (mesh:Tendsto (fun n=>1/R n) l (𝓝 0)) {i:J→Site} {x:ℝ×ℝ}
    (center:Tendsto (fun n=>axialMesh (R n) (i n)) l (𝓝 x))
    {r:J→ℕ} {ρ:ℝ} (width:Tendsto (fun n=>(r n:ℝ)/R n) l (𝓝 ρ))
    (K D:J→Set Site) (fits:∀ᶠ n in l,boxAround (i n) (r n) ⊆ D n ∧ D n ⊆ collar (boxAround (i n) (r n)))
    {C:J→NonemptyCompacts (ℝ×ℝ)} {S:NonemptyCompacts (ℝ×ℝ)}
    (matchC:Tendsto C l (𝓝 S)) (actual:∀ᶠ n in l,(C n:Set (ℝ×ℝ))=axialMesh (R n) '' K n)
    (regular:infDist x S≠ρ):
    ∀ᶠ n in l,siteHit (K n) (D n) ↔ infDist x S<ρ := by
  let F:(ℝ×ℝ)×NonemptyCompacts (ℝ×ℝ)→ℝ:=fun z=>infDist z.1 (z.2:Set (ℝ×ℝ))
  have cf:Continuous F:=(NonemptyCompacts.lipschitz_infDist (α:=ℝ×ℝ)).continuous
  let v:J→(ℝ×ℝ)×NonemptyCompacts (ℝ×ℝ):=fun n=>(axialMesh (R n) (i n),C n)
  have hv:Tendsto v l (𝓝 (x,S)):=center.prodMk_nhds matchC
  have move:Tendsto (fun n=>infDist (axialMesh (R n) (i n)) (C n)) l (𝓝 (infDist x S)):=by
    change Tendsto (F ∘ v) l (𝓝 (F (x,S)))
    exact (cf.tendsto (x,S)).comp hv
  have both:=((pos.and fits).and actual).mono fun n ⟨⟨rp,span⟩,E⟩=>
    site_incidence_bounds rp (i n) (r n) (K n) (D n) span.1 span.2 (C n) E
  rcases regular.lt_or_gt with below|above
  · filter_upwards [both,move.eventually_lt width below] with n H lt
    exact iff_of_true (H.1 lt) below
  · have upper:Tendsto (fun n=>(r n:ℝ)/R n+1/R n) l (𝓝 ρ):=by simpa only [add_zero] using width.add mesh
    filter_upwards [both,upper.eventually_lt move above] with n H lt
    exact iff_of_false (fun h=>lt.not_ge (H.2 h)) above.not_gt

/-- After a single common matching of a finite ensemble, all incidences
stabilize simultaneously; therefore every graph bit and every switch time
may be read from the same critical configuration. -/
theorem finite_ports_stable {I P J:Type*} [Finite I] [Finite P] {l:Filter J}
    (K:I→J→Set Site) (D:P→J→Set Site) (hit:I→P→Prop)
    (stable:∀i p,∀ᶠ n in l,siteHit (K i n) (D p n) ↔ hit i p) :
    ∀ᶠ n in l,∀i p,siteHit (K i n) (D p n) ↔ hit i p :=
  Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (stable i))

#print axioms actual_port_stable
#print axioms finite_ports_stable
end KiwiLean.R404.Triangular.GPSNetwork
