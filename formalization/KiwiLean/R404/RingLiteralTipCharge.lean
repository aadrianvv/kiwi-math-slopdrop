import KiwiLean.R404.RingBankGap
import KiwiLean.R404.RingShoreAway
import KiwiLean.R404.RingPortPanel
/-! # The angular erosion of each actual outer bank has an ordinary four-tip charge -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.PivotalAngle
open KiwiLean.R404.Triangular.RimRead

theorem angular_charge {I : Type*} {V : Set Site} (D : Pointed V) (angle : I → ℝ) (i j : I)
    {h e cut outer : ℝ} (mesh : D.Mesh e) (small : e+h≤cut) {T : Set Site}
    (far : ∀ y∈T, y∈V → outer≤D.tipDist (angle i) y ∧ outer≤D.tipDist (angle j) y) :
    EndpointCharge V (fun k => D.tipDist (angle k)) cut outer (D.openArcBank (angle i) (angle j))
      (D.openArcBank (angle i+h) (angle j-h)) T := by
  intro x hx miss y hy vy
  obtain ⟨fy,gy⟩ := far y hy vy
  rcases D.bank_lost_at_tip mesh hx miss with lo|hi
  · exact ⟨i,lo.trans small,fy⟩
  exact ⟨j,hi.trans small,gy⟩

def tips (a b c : ℝ) : Fin 4 → ℝ := ![0,a,b,c]

theorem literal_tip_charge {V : Set Site} (D : Pointed V) (dom : Domain V) (a : Triple)
    {g h e s cut outer : ℝ} (mesh : D.Mesh e) (gp : 0<g) (a0 : 0≤a 0)
    (ord : a 1≤a 2) (mid : g≤a 1-a 0) (last : g≤2*π-a 2) (hp : 0≤h) (small : e+h≤cut)
    (low : outer≤g/8-e) (disk : 10*s<1)
    (inner : outer≤1-(10*s + 2*(tileConstant*(radius V)^(-holder))))
    (G : Set Config) (read : (Prop × Prop × Prop) → Prop) :
    let Q := D.quad dom a
    let C := roundTiles D.toDiskMap s
    |(siteLaw critical).real (G ∩ {w | read (netPanel Q C Q.source Q.target w)}) -
      (siteLaw critical).real (G ∩ {w | read (netPanel Q C (D.openArcBank h (a 0-h))
        (D.openArcBank (a 1+h) (a 2-h)) w)})| ≤
      ∑ k : Fin 4, (siteLaw critical).real (arm V (D.tipDist (tips (a 0) (a 1) (a 2) k)) cut outer) := by
  let Q := D.quad dom a
  let C := roundTiles D.toDiskMap s
  change |_ - _| ≤ _
  obtain ⟨src,tgt⟩ := D.quad_banks dom a
  rw [src,tgt]
  have sep := D.bank_tip_clear mesh gp a0 ord mid last
  let p := tips (a 0) (a 1) (a 2)
  have bankL := D.angular_charge p 0 1 mesh small (T:=shore C ∪ D.openArcBank (a 1) (a 2)) (outer:=outer)
  have bankR := D.angular_charge p 2 3 mesh small (T:=shore C ∪ D.openArcBank 0 (a 0)) (outer:=outer)
  have innerAll (y : Site) (hy : y ∈ shore C) (vy : y∈V) (k : Fin 4) :
      outer ≤ D.tipDist (p k) y := inner.trans (D.round_shore_clear disk vy hy _)
  have paidL := bankL (fun y hy vy => by
    rcases hy with hy|hy
    · exact ⟨innerAll y hy vy 0,innerAll y hy vy 1⟩
    exact ⟨low.trans (sep.2 y hy).1,low.trans (sep.2 y hy).2⟩)
  have paidR := bankR (fun y hy vy => by
    rcases hy with hy|hy
    · exact ⟨innerAll y hy vy 2,innerAll y hy vy 3⟩
    exact ⟨low.trans (sep.1 y hy).1,low.trans (sep.1 y hy).2⟩)
  have p1 : p 1 = a 0 := rfl
  have vs : Q.sites = V := rfl
  simpa only [zero_add,p1,vs,Q,C,p] using netPanel_trim_price (siteLaw critical) Q C _ _ _ _
    (fun k => D.tipDist (p k)) (D.bank_trim_sub 0 _ hp) (D.bank_trim_sub _ _ hp)
    paidL paidR G read

#print axioms literal_tip_charge
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
