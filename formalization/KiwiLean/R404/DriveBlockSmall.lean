import KiwiLean.R404.DriveBlockArm

/-! Search a block from its farther terminal. Even at exceptional
positions by a board edge or port, this bounds the cost of a single
refill without any room assumptions. -/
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


theorem low_search {δ : ℝ} (p : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 20 ≤ t → ∀ n : ℕ, K*t ≤ n → ∀ (T : Query) (z : Site),
      (crit).real (queried (sitesRead T n) (boxAround z t)) ≤ δ ∨
      (crit).real (queried (reverseRead T n) (boxAround z t)) ≤ δ := by
  obtain ⟨K,k,cost⟩ := arm_cost p
  refine ⟨2*K+1,by omega,?_⟩
  intro t ht n big T z
  rw [add_one_mul,mul_assoc] at big
  by_cases q : Disjoint (stretch T.P n).sites (boxAround z (K*t))
  · exact Or.inl (cost t ht _ _ _ _ q)
  refine Or.inr (cost t ht _ _ _ _ (disjoint_left.mpr ?_))
  intro v t₀ m
  obtain ⟨u,s,h⟩ := not_disjoint_iff.mp q
  have a : latticeDist z u ≤ K*t := h
  have b : latticeDist z v ≤ K*t := m
  have gap := stretch_gap T.geometry.off (by omega) s t₀
  have tri := latticeDist_triangle u z v
  rw [latticeDist_comm u z] at tri
  omega

theorem refill_query (h : Search A W) (fin : U.Finite) :
    loss A U ≤ (crit).real (queried W U) := by
  have sub : flips A U ⊆ alt ∅ (queried W U) := by
    rintro ⟨ω,ν⟩
    simp only [flips,errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage,empty]
    intro no
    by_contra miss
    let V := {i ∈ U | ω i ≠ ν i}
    have s : V ⊆ U := fun _ h => h.1
    have eq : refresh U ω ν = invert V ω := by
      funext i
      by_cases a : i ∈ U
      · rw [refresh_in a]
        cases p : ω i <;> cases q : ν i <;> simp [invert,V,a,p,q]
      rw [refresh_out a]
      simp [invert,V,a]
    have off : ω ∉ queried W V := fun q => miss (member.mpr (by
      obtain ⟨i,m,l⟩ := member.mp q
      exact ⟨i,s m,l⟩))
    rw [eq,(unseen h (fin.subset s) off).1] at no
    tauto
  exact (measureReal_mono sub).trans_eq
    ((refresh_preserves ∅).measureReal_preimage (observed h U).nullMeasurableSet)

theorem one {δ : ℝ} (p : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 20 ≤ t → ∀ n : ℕ, K*t ≤ n → ∀ (T : Query) (z : Site),
      loss (T.vote n) (boxAround z t) ≤ δ := by
  obtain ⟨K,k,cost⟩ := low_search p
  refine ⟨K,k,?_⟩
  intro t ht n big T z
  rcases cost t ht n big T z with a|b
  · exact (refill_query (vote_search T n) (finite_boxAround ..)).trans a
  exact (refill_query (reverse_search T n) (finite_boxAround ..)).trans b

#print axioms one

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
