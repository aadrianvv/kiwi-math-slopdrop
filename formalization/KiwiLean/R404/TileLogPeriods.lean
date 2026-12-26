import KiwiLean.R404.TileLocalLog

/-! The logarithmic jumps are a closed triangular form.
Subtract a constant from its primitive to make every correcting
term a period of the complex exponential. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

open Complex Cardy Boundary Double
variable {x y : Site} {V : Set Site} {f : ℂ → ℂ} {G : Site → ℂ → ℂ}

theorem correct_log (dom : Domain V)
    (log : ∀ x ∈ V, Branch f (G x) (tile x ∩ tileRegion V)) :
    ∃ H : Site → ℂ → ℂ, (∀ x ∈ V, Branch f (H x) (tile x ∩ tileRegion V)) ∧
      ∀ ⦃x y z⦄, x ∈ V → y ∈ V → z ∈ tileRegion V → z ∈ tile x → z ∈ tile y →
        H x z = H y z := by
  have one (x y : Site) (a : x ∈ V) (b : y ∈ V) (e : Near x y) :
      ∃ c : ℂ, exp c = 1 ∧ ∀ z ∈ tileRegion V, z ∈ tile x → z ∈ tile y → c = G x z - G y z := by
    obtain ⟨w,wi,wx,wy⟩ := overlap a b e
    refine ⟨G x w-G y w,?_,fun _ => overlap_log (log x a) (log y b) wi wx wy⟩
    have eq := ((log x a).value w ⟨wx,wi⟩).trans ((log y b).value w ⟨wy,wi⟩).symm
    rw [exp_sub,eq,div_self (exp_ne_zero _)]
  choose! ω per edge using one
  have closed : Closed V ω := by
    intro x y z a b c e f g
    obtain ⟨w,i,j,k,l⟩ := triple a b c e f g
    rw [edge x y a b e w i j k,edge y z b c f w i k l,edge x z a c g w i j l]
    ring
  obtain ⟨P,dP⟩ := closed.integrate dom
  have same (x : Site) (hx : x ∈ V) : exp (P x-P 0) = 1 := by
    obtain ⟨s,w⟩ := dom.2.2.1 x hx
    clear hx
    induction w with
    | refl => rw [sub_self,exp_zero]
    | @tail a b prev h ih =>
      have t := (show Walk V 0 a from ⟨s,prev⟩).target_mem
      have e : Near a b := Or.inr h.1
      rw [← sub_add_sub_cancel (P b) (P a) (P 0),exp_add,ih,dP t h.2 e,per a b t h.2 e,mul_one]
  refine ⟨fun x z => G x z + (P x-P 0),?_,?_⟩
  · intro x hx
    refine ⟨(log x hx).cont.add continuousOn_const,?_⟩
    intro z hz
    rw [exp_add,(log x hx).value z hz,same x hx,mul_one]
  intro x y z a b i j k
  have e : Near x y := touching j k
  have r := (dP a b e).trans (edge x y a b e z i j k)
  linear_combination -r

#print axioms correct_log

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
