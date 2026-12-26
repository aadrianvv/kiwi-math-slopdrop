import KiwiLean.R404.DriveCellTrace
import KiwiLean.R404.TriangularReservoirResampling

/-! Searching a single cluster from the source terminal. A coordinate
is examined when it lies in the source or next to its reachable set.
Changing any other coordinate preserves both the search and its answer. -/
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

open Mosaic
variable {U S T : Set Site}

def chain (U S T : Set Site) (b : Bool) :=
  {ω : Config | across (U ∩ bit ω b) S T}

def ask (U S : Set Site) (b : Bool) (x : Site) :=
  {ω : Config | x ∈ S ∨ ω ∈ chain U S {y | adjacent y x} b}

theorem chain_measured (U S T : Set Site) (b : Bool) : MeasurableSet (chain U S T b) := by
  apply path_measurable
  intro x
  by_cases h : x ∈ U
  · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and,bit]
    exact (measurableSet_singleton b).preimage (measurable_pi_apply _)
  simp [h]

theorem ask_measured (U S : Set Site) (b : Bool) (x : Site) : MeasurableSet (ask U S b x) := by
  by_cases h : x ∈ S
  · simp [ask,h]
  simpa only [ask,h,false_or,ofPred_mem_eq] using
    chain_measured U S {y | adjacent y x} b

theorem retain (e : ∀ i, i ≠ x → ω i = ν i)
    (no : ν ∉ ask U S b x) (h : ω ∈ chain U S T b) : ν ∈ chain U S T b := by
  obtain ⟨u,s,v,t,p⟩ := h
  have off : u ≠ x := fun eq => no (Or.inl (eq ▸ s))
  have sub : (U ∩ bit ω b) ∩ {i | i ≠ x} ⊆ U ∩ bit ν b :=
    fun i m => ⟨m.1.1,(e i m.2).symm.trans m.1.2⟩
  rcases p.stay_or_first_exit (D:={i | i ≠ x}) off with q|⟨a,d,q,adj,_,out⟩
  · exact ⟨u,s,v,t,q.mono sub⟩
  have eq : d = x := Classical.byContradiction out
  exact (no (Or.inr ⟨u,s,a,eq ▸ adj,q.mono sub⟩)).elim

theorem ask_same (U S : Set Site) (b : Bool) (e : ∀ i, i ≠ x → ω i = ν i) :
    ω ∈ ask U S b x ↔ ν ∈ ask U S b x := by
  constructor
  · rintro (s|p)
    · exact Or.inl s
    exact Classical.byContradiction fun no => no (Or.inr (retain e no p))
  rintro (s|p)
  · exact Or.inl s
  exact Classical.byContradiction fun no => no (Or.inr (retain (fun i h => (e i h).symm) no p))

theorem chain_same (T : Set Site) (e : ∀ i, i ≠ x → ω i = ν i) (no : ω ∉ ask U S b x) :
    ω ∈ chain U S T b ↔ ν ∈ chain U S T b :=
  ⟨retain e (mt (ask_same U S b e).mpr no),retain (fun i h => (e i h).symm) no⟩

#print axioms chain_same

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
