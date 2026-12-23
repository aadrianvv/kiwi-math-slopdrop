import KiwiLean.R412.SearchMetadataFraction
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchRawClockTable

/-! Dyadic menu widths are explicit little-endian bit strings; the common
forest mass is obtained by a metered square and reciprocal word. The
host constants need no graph-dependent advice. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
def powerBit : ℕ→Word×ℕ
  | 0 => ([true],2)
  | j+1 => let v:=powerBit j;(false::v.1,v.2+2)
theorem powerBit_spec (j:ℕ) :
    value (powerBit j).1=2^j ∧ (powerBit j).1.length=j+1 ∧ (powerBit j).2=2*j+2 := by
  induction j with
  | zero=>decide
  | succ j ih=>
    simp only [powerBit,value,List.length_cons,ih.1,ih.2.1,ih.2.2,pow_succ]
    refine ⟨?_,?_,?_⟩
    · change 0+2*2^j=2^j*2;ring
    · trivial
    · omega
def wrapNatural (q:Word×ℕ) := (ratioWords q.1 [true],q.2+q.1.length+4)
theorem wrapNatural_spec (q:Word×ℕ) :
    (wrapNatural q).1.read=(value q.1:ℚ) ∧ (wrapNatural q).1.valid ∧
    (wrapNatural q).1.width≤q.1.length+1 ∧ (wrapNatural q).2=q.2+q.1.length+4 := by
  refine ⟨?_,by change 0<1;decide,?_,rfl⟩
  · simp [wrapNatural,ratioWords_read,value]
  · change max q.1.length 1≤q.1.length+1;omega
def dyadicWire (j:ℕ) := wrapNatural (powerBit j)
theorem dyadicWire_spec (j:ℕ) :
    (dyadicWire j).1.read=(2:ℚ)^j ∧ (dyadicWire j).1.valid ∧
      (dyadicWire j).1.width≤j+2 ∧ (dyadicWire j).2≤3*j+7 := by
  have P:=powerBit_spec j
  have W:=wrapNatural_spec (powerBit j)
  rw [P.1,Nat.cast_pow,Nat.cast_ofNat,P.2.1,P.2.2] at W
  exact ⟨W.1,W.2.1,W.2.2.1,by change (wrapNatural _).2≤_;omega⟩
def massWire (z:ℕ) :=
  let d:=unaryMul z z;let q:=reciprocalWire d.1
  (q.1,d.2+q.2+3)
theorem massWire_spec (z:ℕ) (hz:0<z) :
    (massWire z).1.read=1/((z*z:ℕ):ℚ) ∧ (massWire z).1.valid ∧
     (massWire z).1.width≤z*z+1 ∧ (massWire z).2≤(1+z*(2*z+4))+naturalWireBill (z*z)+3 := by
  have P:=unaryMul_val z z
  have D:=reciprocalWire_spec (z*z) (Nat.mul_pos hz hz)
  simp only [massWire,P.1,P.2]
  exact ⟨D.1,D.2.1,D.2.2.1,Nat.add_le_add_right (Nat.add_le_add_left D.2.2.2 _) 3⟩
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Stretch.Cone.Run Spread StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem metadata_mass (s:b.WordOrder) (o:X) (i:w.Label) :
    (massWire (count (b:=b) (X:=X))).1.read=(w.rawLabels s o).mass i := by
  have H:=massWire_spec (count (b:=b) (X:=X))
    (Fintype.card_pos_iff.mpr ⟨Sum.inl o⟩)
  simpa only [rawLabels,write,TreeId,Fintype.card_fin,pow_two] using H.1
theorem metadata_width (scr:b.Script) (i:Test (X:=X) scr) :
    (dyadicWire i.2.val).1.read=(w.renderMenu scr).width i := (dyadicWire_spec _).1
theorem metadata_D (scr:b.Script) :
    (naturalWire (stepD (b:=b) (D:=D))).1.read=(w.renderMenu scr).D := (naturalWire_spec _).1
theorem metadata_delta (scr:b.Script) :
    (naturalWire (extent h)).1.read=(w.renderMenu scr).Δ := (naturalWire_spec _).1
#print axioms metadata_mass
#print axioms metadata_width
#print axioms metadata_D
#print axioms metadata_delta
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
