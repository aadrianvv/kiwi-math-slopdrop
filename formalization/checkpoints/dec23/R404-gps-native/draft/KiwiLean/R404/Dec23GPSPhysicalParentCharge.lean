import KiwiLean.R404.Dec23CrowdedComponentPrice

/-! Pointwise charge for wrong whole-child inclusion in a perforated fixed
patch. No multiple-arm theorem in a multiply connected domain: all the
arms on the right are genuine, ambient, ordinary triangular open arms. -/
noncomputable section
open Real Set
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSOwner
open RecordCross

private theorem outside {A:Set Site} {t:ℕ}
    (wide:∃u∈A,∃v∈A,2*t<latticeDist u v) (x:Site):∃v∈A,v∉boxAround x t:=by
  obtain ⟨u,hu,v,hv,d⟩:=wide
  by_cases inU:u∈boxAround x t
  · refine ⟨v,hv,?_⟩;intro inV
    have a:latticeDist x u≤t:=inU
    have b:latticeDist x v≤t:=inV
    have h:=latticeDist_triangle u x v
    rw [latticeDist_comm u x] at h;omega
  · exact ⟨u,hu,inU⟩

theorem child_charged {U A B:Set Site} {ω:Config} (op:U⊆openSites ω)
    (ca:∀x∈A,∀y∈A,Walk U x y) (cb:∀x∈B,∀y∈B,Walk U x y)
    (different:∀x∈A,∀y∈B,¬Walk U x y)
    {s t:ℕ} (sp:0<s) (st:s≤t)
    (bigA:∃u∈A,∃v∈A,2*t<latticeDist u v) (bigB:∃u∈B,∃v∈B,2*t<latticeDist u v)
    (close:∀x∈A,∃y∈B,y∈boxAround x (s-1)):
    ∀x∈A,ω∈fullPlaneArm x (s-1)∩twinOpenAnnulus x s t:=by
  intro x hx
  obtain ⟨y,hy,near⟩:=close x hx
  obtain ⟨a,ha,oa⟩:=outside bigA x
  obtain ⟨b,hb,ob⟩:=outside bigB x
  exact false_component_pays_twice op sp st near (ca x hx a ha) (cb y hy b hb) oa ob (different x hx y hy)

/-- If two different macroscopic parents look like they both contain the
same surviving child, at least one is a different physical component
from the actual child. Its *entire* population is charged, not merely one
witness chosen on a zero-area boundary. -/
theorem two_parents_charge {U C:Set Site} (B:Bool→Set Site) {ω:Config} (op:U⊆openSites ω)
    (cc:∀x∈C,∀y∈C,Walk U x y)
    (cb:∀j,∀x∈B j,∀y∈B j,Walk U x y)
    (apart:∀a∈B false,∀b∈B true,¬Walk U a b)
    {s t:ℕ} (sp:0<s) (st:s≤t) (big:∃u∈C,∃v∈C,2*t<latticeDist u v)
    (wide:∀j,∃u∈B j,∃v∈B j,2*t<latticeDist u v)
    (near:∀j,∀x∈C,∃y∈B j,y∈boxAround x (s-1)):
    ∀x∈C,ω∈fullPlaneArm x (s-1)∩twinOpenAnnulus x s t:=by
  by_cases meet:∃c∈C,∃p∈B false,Walk U c p
  · obtain ⟨c,hc,p,hp,m⟩:=meet
    exact child_charged op cc (cb true) (fun x hx y hy W=>apart p hp y hy (m.symm.trans ((cc c hc x hx).trans W))) sp st big (wide true) (near true)
  · exact child_charged op cc (cb false) (fun x hx y hy W=>meet ⟨x,hx,y,hy,W⟩) sp st big (wide false) (near false)

#print axioms child_charged
#print axioms two_parents_charge
end KiwiLean.R404.Triangular.GPSOwner
