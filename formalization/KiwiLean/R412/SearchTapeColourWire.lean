import KiwiLean.R412.SearchTapeFields
import KiwiLean.R412.SearchTapeMarkSeeds

/-! The signed per-label colour used by every strip is evaluated on actual
stored records. Its two endpoints and the load limit are computed from the
actual threshold (no positivity assumption and no shifted-bit witness). -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X I : Type}

def thresholdInputs (ε K:Fraction) : PanelSlot→Fraction×ℕ
  | .threshold=>(ε,2)
  | .K=>(K,2)
  | _=>(zeroTape,2)

def thresholdValue (ε K:ℚ) : PanelSlot→ℚ
  | .threshold=>ε
  | .K=>K
  | _=>0

def cutsFee (w:ℕ) := (Form.near.limits w 2).2+(Form.far.limits w 2).2+(Form.load.limits w 2).2+4
def cutsWidth (w:ℕ) := max (Form.near.limits w 2).1 (max (Form.far.limits w 2).1 (Form.load.limits w 2).1)
def thresholds (ε K:Fraction) :=
  let f:=thresholdInputs ε K;let l:=Form.near.run f;let b:=Form.far.run f;let t:=Form.load.run f
  ((l.1,b.1,t.1),l.2+b.2+t.2+4)

attribute [local irreducible] CellExpr.run CellExpr.limits CellExpr.mean

set_option maxHeartbeats 260000 in
theorem thresholds_spec (ε K:Fraction) (w:ℕ) (W:1≤w)
    (E:ε.valid ∧ ε.width≤w) (V:K.valid ∧ K.width≤w) :
    let a:=(thresholds ε K).1.1;let b:=(thresholds ε K).1.2.1;let c:=(thresholds ε K).1.2.2
    (a.valid ∧ a.read= -ε.read/10 ∧ a.width≤cutsWidth w) ∧
    (b.valid ∧ b.read=ε.read/10 ∧ b.width≤cutsWidth w) ∧
    (c.valid ∧ c.read=100*K.read/ε.read ∧ c.width≤cutsWidth w) ∧ (thresholds ε K).2≤cutsFee w := by
  let f:=thresholdInputs ε K;let v:=thresholdValue ε.read K.read
  have H (i:PanelSlot) : (f i).1.valid ∧ (f i).1.read=v i ∧ (f i).1.width≤w ∧ (f i).2≤2 := by
    cases i <;>first | exact ⟨E.1,rfl,E.2,le_rfl⟩ | exact ⟨V.1,rfl,V.2,le_rfl⟩ |
      exact ⟨zeroTape_ok.2.1,zeroTape_ok.1,zeroTape_ok.2.2 ▸ W,le_rfl⟩
  have L:=CellExpr.run_spec Form.near f v w 2 H
  have B:=CellExpr.run_spec Form.far f v w 2 H
  have C:=CellExpr.run_spec Form.load f v w 2 H
  obtain ⟨l,b,c,_⟩:=Form.means v
  dsimp only [thresholds,cutsWidth,cutsFee]
  exact ⟨⟨L.1,L.2.1.trans l,L.2.2.1.trans (le_max_left ..)⟩,
    ⟨B.1,B.2.1.trans b,B.2.2.1.trans ((le_max_left ..).trans (le_max_right ..))⟩,
    ⟨C.1,C.2.1.trans c,C.2.2.1.trans ((le_max_right ..).trans (le_max_right ..))⟩,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add L.2.2.2 B.2.2.2) C.2.2.2) 4⟩

def colourWire (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (f:X→Fraction×ℕ)
    (xs:List X) (z:X) (names:List I) (s ε K:Fraction) (x:X) :=
  let rows:=markSeeds mass point f xs z names;let t:=thresholds ε K;let u:=f x
  let y:=profileWord rows.1 t.1.1 t.1.2.1 t.1.2.2 s u.1
  (y.1,rows.2+t.2+u.2+y.2+5)

attribute [local irreducible] thresholds markSeeds retainedWord

set_option maxHeartbeats 260000 in
theorem colourWire_read (B:Bump.Exact.Weights I X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ)
    (f:X→Fraction×ℕ) (F:X→ℚ) (xs:List X) (z:X) (names:List I) (s ε K:Fraction) (x:X)
    (ev:ε.valid) (kv:K.valid) (N:names.Nodup) (labels:∀i,i∈names ↔ i∈B.labels) (cover:∀x,x∈xs)
    (scalar:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=B.mass i)
    (test:∀i∈names,∀x,(point i x).1=true ↔ x∈B.points i)
    (coord:∀x,(f x).1.valid ∧ (f x).1.read=F x) :
    CertifiedTape (colourWire mass point f xs z names s ε K x).1 ∧
    (colourWire mass point f xs z names s ε K x).1.read=B.colour z F s.read ε.read K.read x := by
  have H:=markSeeds_spec B mass point f F xs z names N labels cover scalar test coord
  let t:=thresholds ε K;let w:=max 1 (max ε.width K.width)
  obtain ⟨A,B',C,_⟩:=thresholds_spec ε K w (le_max_left ..)
    ⟨ev,(le_max_left ε.width K.width).trans (le_max_right ..)⟩
    ⟨kv,(le_max_right ε.width K.width).trans (le_max_right ..)⟩
  have Z:=profileWord_read H t.1.1 t.1.2.1 t.1.2.2 s (f x).1 A.1 B'.1 C.1 (coord x).1
  change CertifiedTape (profileWord _ t.1.1 t.1.2.1 t.1.2.2 s (f x).1).1 ∧ _
  refine ⟨certified_product s _,?_⟩
  exact Z.trans (by rw [A.2.1,B'.2.1,C.2.1,(coord x).2];rfl)

#print axioms thresholds_spec
#print axioms colourWire_read
end KiwiLean.R412.BitWork
