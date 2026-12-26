import KiwiLean.R404.DriveReadBasic
import KiwiLean.R404.DriveReadSearch

/-! The deterministic search above discloses an actual panel vote,
with either sign, on the original critical field. -/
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

variable {U S T : Set Site}

theorem search_chain (U S T : Set Site) (b : Bool) :
    Search (chain U S T b) (ask U S b) := by
  have eq (x : Site) (ω : Config) : ∀ i, i ≠ x → ω i = turn x ω i := by
    intro i e
    simp [turn,e]
  refine ⟨chain_measured ..,ask_measured U S b,fun x ω => (ask_same _ _ _ (eq x ω)).symm,?_⟩
  intro x ω no
  refine ⟨(chain_same T (eq x ω) no).symm,fun y => ?_⟩
  exact or_congr Iff.rfl (chain_same _ (eq x ω) no).symm

theorem Search.neg (h : Search A W) : Search Aᶜ W :=
  ⟨h.answer.compl,h.seen,h.fixed,fun x ω no =>
    ⟨not_congr (h.stable x ω no).1,(h.stable x ω no).2⟩⟩

def sitesRead (T : Query) (n : ℕ) :=
  ask (stretch T.D n).sites (stretch T.P n).sites T.color

theorem vote_search (T : Query) (n : ℕ) : Search (T.vote n) (sitesRead T n) := by
  obtain ⟨D,P,Q,b,_⟩ := T
  have h := search_chain (stretch D n).sites (stretch P n).sites (stretch Q n).sites b
  cases b
  · exact h.neg
  exact h

theorem vote_monotone (T : Query) (n : ℕ) : Monotone (fun ω => ω ∈ T.vote n) := by
  obtain ⟨D,P,Q,b,_⟩ := T
  change Monotone (fun ω => ω ∈ signed (openPath (stretch D) (stretch P) (stretch Q) b) b n)
  rw [← path_vote]
  exact Probe.increasing ..

def reverseRead (T : Query) (n : ℕ) :=
  ask (stretch T.D n).sites (stretch T.Q n).sites T.color

theorem reverse_search (T : Query) (n : ℕ) : Search (T.vote n) (reverseRead T n) := by
  obtain ⟨D,P,Q,b,_⟩ := T
  have h := search_chain (stretch D n).sites (stretch Q n).sites (stretch P n).sites b
  have eq (U S T : Set Site) : chain U S T b = chain U T S b := by
    ext ω
    constructor <;> rintro ⟨x,p,y,q,w⟩ <;> exact ⟨y,q,x,p,walk_reverse w⟩
  rw [eq] at h
  cases b
  · exact h.neg
  exact h

#print axioms reverse_search
#print axioms vote_search
#print axioms vote_monotone

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
