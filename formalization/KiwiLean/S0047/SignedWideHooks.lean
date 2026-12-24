import KiwiLean.S0047.SignedHookGeometry
import Mathlib.Tactic
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
theorem wide_hook_cut {h:ℕ} (hm:9≤h) {μ:YoungDiagram} (t:Tableau (staircase (h+1)).card μ)
    (rich:h+1<μ.rowLen 0) (tall:(2,0)∈μ) (no:(1,1)∉μ)
    (IH:∀ν:YoungDiagram, RegularCyclicShape h ν→∀r:Tableau (staircase h).card ν,∀p:Bool,HasSignedCyclic r p):
    ∀p:Bool,HasSignedCyclic t p:=by
  let w:=μ.rowLen 0-1;let H:=μ.colLen 0-1;let d:=w-(h+1)
  have W:μ.rowLen 0=w+1:=by dsimp [w];omega
  have ht:=YoungDiagram.mem_iff_lt_colLen.mp tall
  have Y:μ.colLen 0=H+1:=by dsimp [H];omega
  have H2:2≤H:=by omega
  have A:μ=hookArms w H:=eq_hookArms W Y no
  have E:μ.card=(staircase (h+1)).card:=by simpa using (Fintype.card_congr t).symm
  have J:w+H+1=(staircase h).card+(h+1):=by
    rw [←hookArms_card,←A,E,staircase_card_succ]
  have Z:d+(h+1)=w:=by dsimp [d];omega
  have make (r q:ℕ)(rw':r≤w)(qh:q≤H)(slack:H≤q+1)(three:2≤q)(two:1≤r)
      (wid:r+1≠h)(size:r+q+1=(staircase h).card): ∀p:Bool,HasSignedCyclic t p:=by
    let ν:=hookArms r q
    have ss:HorizontalStrip ν μ:=by rw [A];exact strip_of_shave (hookArms_le rw' qh) (hook_shave_fits slack)
    have G:RegularCyclicShape h ν:=⟨mem_hookArms.mpr (Or.inl ⟨three,rfl⟩),
      mem_hookArms.mpr (Or.inr ⟨rfl,by decide,two⟩),Or.inr (fun q=>wid ((hookArms_width r _).symm.trans q))⟩
    let s:=canonicalTableau ν ((hookArms_card r q).trans size)
    intro p;exact signed_horizontal_cut h t s ss p (IH ν G s p)
  by_cases okay:1≤d ∧ d+1≠h
  · exact make d H (by omega) le_rfl (by omega) H2 okay.1 okay.2 (by omega)
  have hh:3≤H:=by
    by_contra! hsmall
    have X:=staircase_card_double h
    have V:=Nat.mul_le_mul_right h hm
    have denied:d=0 ∨ d+1=h:=by omega
    have low:d≤h:=by omega
    have small:(staircase h).card≤h+3:=by omega
    nlinarith only [X,V,hm,small]
  exact make (d+1) (H-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
#print axioms wide_hook_cut
end
end KiwiLean.S0047.Cut
