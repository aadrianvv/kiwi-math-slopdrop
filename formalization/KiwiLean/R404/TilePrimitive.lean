import KiwiLean.R404.TileCocycle

/-! Full triangular primitive, including isolated diagonal
edges whose endpoints have no common neighbor in the domain. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Double
variable {x y z p q : Site} {V : Set Site} {ω : Site → Site → ℂ} {P : Site → ℂ}

def Core (V : Set Site) (x : Site) := ∀ y, Near x y → y ∈ V

variable (ok : Closed V ω) (pot : Potential V (fun x => ω x (x+east)) (fun x => ω x (x+north)) P)

include ok pot in
theorem diagonal (a : p ∈ V) (b : q ∈ V) (c : Core V p ∨ Core V q) (e : p+east=q+north) :
    P q - P p = ω p q := by
  let r := p-north
  have rn : r+north = p := sub_add_cancel _ _
  have re : r+east = q := by
    apply add_right_cancel (b := north)
    rwa [add_right_comm,rn]
  rw [← rn] at a
  rw [← re] at b
  rw [← rn,← re] at c ⊢
  have hr : r ∈ V := c.elim (fun h => h r (up r).symm) (fun h => h r (right r).symm)
  have f := ok hr a b (up _) (cross _).symm (right _)
  linear_combination pot.east_step r hr b - pot.north_step r hr a - f

include ok pot in
theorem step (a : p ∈ V) (b : q ∈ V) (c : Core V p ∨ Core V q) (e : Near p q) :
    P q - P p = ω p q := by
  have back (h : P p - P q = ω q p) : P q - P p = ω p q := by
    rw [ok.rev a b e,← h,neg_sub]
  have cases : p=q ∨ q = p+east ∨ p = q+east ∨ q = p+north ∨ p = q+north ∨
      p+east = q+north ∨ q+east = p+north := by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,east,north]
    simp only [near_iff,abs_le] at e
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|d|d
  · rw [sub_self,ok.zero a]
  · exact pot.east_step _ a b
  · exact back (pot.east_step _ b a)
  · exact pot.north_step _ a b
  · exact back (pot.north_step _ b a)
  · exact diagonal ok pot a b c d
  exact back (diagonal ok pot b a c.symm d)

theorem Closed.integrate (h : Closed V ω) (dom : Domain V) :
    ∃ Q : Site → ℂ, ∀ ⦃x y⦄, x ∈ V → y ∈ V → Near x y → Q y-Q x = ω x y := by
  obtain ⟨Q,hQ⟩ := h.pullback.potential (domain dom)
  refine ⟨fun x => Q (x+x),?_⟩
  intro x y a b e
  have u := half e
  have v := (half e.symm).symm
  rw [add_comm y x] at v
  have mx : Core (cover V) (x+x) := fun _ h => ⟨x,a,h⟩
  have my : Core (cover V) (y+y) := fun _ h => ⟨y,b,h⟩
  have p := step h.pullback hQ (even.mpr a) (mx _ u) (Or.inl mx) u
  have q := step h.pullback hQ (mx _ u) (even.mpr b) (Or.inr my) v
  obtain ⟨m,hm⟩ := picked (mx _ u)
  have g := h a m b (project (Or.inl rfl) hm u) (project hm (Or.inl rfl) v) e
  simp only [pull,pick_even a,pick_even b] at p q
  linear_combination p + q + g

#print axioms Closed.integrate
end Double

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
