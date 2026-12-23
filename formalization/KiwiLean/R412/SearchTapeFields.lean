import KiwiLean.R412.SearchTapeFormula
import KiwiLean.R412.RationalPanel

/-! Fixed arithmetic circuits for the physical derived fields. In
particular, zero divisors are treated by the same total rational division
as the original program, even on a losing candidate. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
inductive PanelSlot
  | raw | right | D | scale | threshold | K | b | dup | layers | verts | radius | pulse | peak | amp | lip | t
open PanelSlot
namespace Form
open CellExpr
abbrev E:=CellExpr PanelSlot
private def a (i:PanelSlot):E := .arg i

def near:E:=0-a .threshold/10
def far:E:=a .threshold/10
def load:E:=100*a .K/a .threshold
def lambda:E:=(1/(100*a .dup))/(100000*a .b)
def fine:E:=a .threshold/(10*a .b)
def coarse:E:=1000*a .threshold
def radius:E:=.op .min (.op .max 0 (a .raw/a .D-10)) (.op .max 0 (a .right/a .D-20))
def score:E:=a .t*a .radius+a .pulse
def lip:E:=(a .layers+4)*a .dup
def amp:E:=1000*(a .b*a .b)*a .lip
def longer:E:=100*a .b*(1+(a .amp*a .peak+a .lip*a .verts))

theorem means (u:PanelSlot→ℚ) :
    near.mean u= -(u .threshold)/10 ∧ far.mean u=u .threshold/10 ∧ load.mean u=100*u .K/u .threshold ∧
    lambda.mean u=(1/(100*u .dup))/(100000*u .b) ∧ fine.mean u=u .threshold/(10*u .b) ∧
    coarse.mean u=1000*u .threshold ∧
    radius.mean u=min (max 0 (u .raw/u .D-10)) (max 0 (u .right/u .D-20)) ∧
    score.mean u=u .t*u .radius+u .pulse ∧ lip.mean u=(u .layers+4)*u .dup ∧
    amp.mean u=1000*(u .b)^2*u .lip ∧ longer.mean u=100*u .b*(1+(u .amp*u .peak+u .lip*u .verts)) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  · change 0-u .threshold/10= -(u .threshold)/10;ring
  change 1000*(u .b*u .b)*u .lip=_;rw [pow_two]
end Form
#print axioms Form.means
end KiwiLean.R412.BitWork
