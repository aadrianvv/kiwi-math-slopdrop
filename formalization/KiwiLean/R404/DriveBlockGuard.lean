import KiwiLean.R404.DriveBlockToggle

/-! A monochromatic circuit in the exposed annulus makes the
interior arbitrary for same-color paths between exterior ports.
Opposite-color paths cannot cross that circuit. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


open Mosaic

private theorem touch (C : AnnularCandidate z t) (hx : x ∉ C.inside) (w : Walk U x y) :
    Walk (U ∩ C.insideᶜ) x y ∨
      ∃ i ∈ C.boundary, Walk (U ∩ C.insideᶜ) x i := by
  rcases w.stay_or_first_exit (show x ∈ C.insideᶜ from hx) with p|⟨a,d,q,e,_,out⟩
  · exact Or.inl p
  exact Or.inr ⟨a,C.val.adjacent_leave_inside (not_not.mp out) (adjacent_symm e)
    q.target_mem.2,q⟩

theorem bypass (C : AnnularCandidate z t) (ht : 20 ≤ t) (board : boxAround z t ⊆ U)
    (hx : x ∉ boxAround z t) (hy : y ∉ boxAround z t)
    (agree : EqOn ω ν (boxAround z (t/4))ᶜ) (w : Walk (U ∩ bit ω b) x y)
    (rim : C.boundary ⊆ bit ν b ∨ Disjoint C.boundary (bit ω b)) :
    Walk (U ∩ bit ν b) x y := by
  have sub : (U ∩ bit ω b) ∩ C.insideᶜ ⊆ U ∩ bit ν b := by
    rintro i ⟨⟨m,a⟩,out⟩
    have e : ω i = ν i := agree (fun q => out (C.inner_box_inside ht q))
    exact ⟨m,e.symm.trans a⟩
  rcases touch C (fun q => hx (C.inside_subset_box q)) w with p|⟨i,m,p⟩
  · exact p.mono sub
  rcases touch C (fun q => hy (C.inside_subset_box q)) (walk_reverse w) with q|⟨j,l,q⟩
  · exact (walk_reverse q).mono sub
  rcases rim with good|off
  · have s : C.boundary ⊆ U ∩ bit ν b := subset_inter (C.boundary_subset_box.trans board) good
    exact ((p.mono sub).trans ((C.val.walk_vertices m l).mono s)).trans ((walk_reverse q).mono sub)
  exact (disjoint_left.mp off m p.target_mem.1.2).elim

structure Room (T : Query) (n : ℕ) (z : Site) (t : ℕ) : Prop where
  board : boxAround z t ⊆ (stretch T.D n).sites
  left : Disjoint (stretch T.P n).sites (boxAround z t)
  right : Disjoint (stretch T.Q n).sites (boxAround z t)

#print axioms bypass

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
