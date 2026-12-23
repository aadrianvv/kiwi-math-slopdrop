import KiwiLean.R412.SearchGeometricCoverage

/-! A true winning *physical input*, at the distortion bound using the
actual infimum (not a supplied winning row or an attained optimizer).
It can be located in the original order of the graph-only printer
independently of the types in which the verifier archives its output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Stretch.Cone.Run Spread
variable {X V E:Type} [Fintype X] [DecidableEq X] [Nontrivial X] [Fintype V]
  [Fintype E] [DecidableEq E] [Nonempty E] {H:Diagram V E} {G:SimpleGraph X} {g:Adj X}
theorem fixed_host_winning_input (hh:H.Whole) (hg:Represents g G) (hc:G.Connected)
    (o:X) (xs:List X) (all:∀x,x∈xs) :
    let h:=100*(1+Fintype.card V+Fintype.card E)^2
    ∃ (i:Input h X) (C:Code X H),program g o xs all i=some C ∧
      C.Wins g (2*price h*H.optimum G*Real.log (2*(Fintype.card X:ℝ))^31):=by
  intro h
  obtain ⟨_,_,D,hd,hu,near,⟨realized⟩⟩:=Diagram.optimum_guess hh hc
  obtain ⟨i,C,printed,good⟩:=scaled_covered hg hc o xs all hu realized hd
  refine ⟨i,C,printed,?_⟩
  intro u done
  obtain ⟨p,hit,score⟩:=good u done
  refine ⟨p,hit,score.trans ?_⟩
  have two:2≤h:=by
    have H':1≤(1+Fintype.card V+Fintype.card E)^2:=one_le_pow₀ (by omega)
    dsimp only [h];omega
  have count:1≤(Fintype.card X:ℝ):=by exact_mod_cast Fintype.card_pos (α:=X)
  have lg:0≤Real.log (2*(Fintype.card X:ℝ)):=Real.log_nonneg (by linarith)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg lg _)
  exact (mul_le_mul_of_nonneg_left near (price_pos two).le).trans_eq (by ring)
#print axioms fixed_host_winning_input
end KiwiLean.R412.Routing.Diagram.Search
