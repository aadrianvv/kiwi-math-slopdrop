import KiwiLean.R404.Dec26SelectedAtlas
import KiwiLean.R404.Dec26SquareAtlas
import KiwiLean.R404.Dec26EightCorners
/-! Remove risky seam contacts only in the witness, never on a new
independent sample. Away from the uniform eight exceptional corner
disks per chart every remaining on-board switch actually has its
whole local cap inside the board. All other ports may be wired
*solely outside*, including near tangencies. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def keepSide (D:Rect)(c:Site)(H:ℕ):Set Site:=
  if boxAround c H⊆D.sites then univ else D.sitesᶜ

theorem retain_contact (D:Rect){ρ:Type*}(cent:ρ→Site)(d r H:ℕ){N:ℕ}
    (sc:r≤H)(trans:∀j,Transverse D (cent j) d H)(Z:Set Site)
    (away:∀u∈Z,u∈D.sites→∀j i,u∉boxAround (crossPoint D (cent j) d i) (r+H)):
    ∀u∈Z,∀i:Port ρ N,u∈bank cent d r i→u∈keepSide D (vertexCenter cent d r i) H:=by
  intro u uz i b
  by_cases inside:u∈D.sites
  · have good:=inside_or_one_of_eight D (cent i.1) u i.2.2 sc (trans i.1) inside b.2.2
    have cap:boxAround (vertexCenter cent d r i) H⊆D.sites:=
      good.elim id (fun ⟨j,h⟩=>(away u uz inside i.1 j h).elim)
    rw [keepSide,ite_eq_left cap]
    trivial
  unfold keepSide
  split
  · trivial
  exact inside

theorem transverse_switches (D:Rect){ρ:Type*}(cent:ρ→Site){d r H h N:ℕ}
    (sc:r≤H)(trans:∀j,Transverse D (cent j) d H)(Z:Set Site)
    (away:∀u∈Z,u∈D.sites→∀j i,u∉boxAround (crossPoint D (cent j) d i) (r+H))
    (dp:0<d)(rp:0<r)(len:4*d<N*r)(cover:∀u∈Z,∃j,u∈boxAround (cent j) d):
    ((finiteAtlas cent N d r h).restrictPatch
      (fun i=>keepSide D (vertexCenter cent d r i) H)).Switches Z:=
  (finiteAtlas cent N d r h).restrictSwitches Z _ (finite_switches cent Z dp rp len cover)
    (retain_contact D cent d r H sc trans Z away)

#print axioms transverse_switches
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

