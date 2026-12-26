import KiwiLean.R404.DriveBlockAxis

/-! Uniform packing counts for all disjoint blocks meeting a board,
and for the exceptional ones meeting one of its axis levels. -/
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


def Bunched (F : Finset Site) (t M : ℕ) :=
  ∀ z ∈ F, ∃ x ∈ boxAround z t, x ∈ boxAround 0 (M*t)

def span (M : ℕ) := Finset.Icc (-((M:ℤ)+1)) (M+1)

theorem span_size (M : ℕ) : (span M).card = 2*M+3 := by
  rw [span,Int.card_Icc]
  omega

variable {M : ℕ} (p : 0 < t) (sep : Separated F t) (pack : Bunched F t M)
include p sep pack

theorem size : F.card ≤ (2*M+3)^2 := by
  have h (z) (m : z ∈ F) (b) : coord b z / t ∈ span M := by
    obtain ⟨x,a,d⟩ := pack z m
    exact Finset.mem_Icc.mpr (near_bound a d p b)
  rw [← span_size,pow_two,← Finset.card_product]
  let f := fun z => (coord true z / t,coord false z / t)
  refine Finset.card_le_card_of_injOn f (fun z m => Finset.mem_product.mpr ⟨h z m _,h z m _⟩) ?_
  intro x hx y hy e
  have a : coord true x / t = coord true y / t := congrArg Prod.fst e
  have d : coord false x / t = coord false y / t := congrArg Prod.snd e
  exact meet sep hx hy (marked x true p) (by rw [a];exact marked y true p)
    (marked x false p) (by change near false _ _ _;rw [d];exact marked y false p)

theorem slice (b : Bool) (a : ℤ) :
    (F.filter (near b a t)).card ≤ 2*M+3 := by
  rw [← span_size]
  refine Finset.card_le_card_of_injOn (fun z => coord (!b) z / t) ?_ ?_
  · intro z m
    obtain ⟨x,u,v⟩ := pack z (Finset.mem_filter.mp m).1
    exact Finset.mem_Icc.mpr (near_bound u v p _)
  intro x hx y hy e
  obtain ⟨s,u⟩ := Finset.mem_filter.mp hx
  obtain ⟨l,v⟩ := Finset.mem_filter.mp hy
  change coord (!b) x / t = coord (!b) y / t at e
  exact meet sep s l u v (marked x (!b) p) (by rw [e];exact marked y (!b) p)

#print axioms size
#print axioms slice

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
