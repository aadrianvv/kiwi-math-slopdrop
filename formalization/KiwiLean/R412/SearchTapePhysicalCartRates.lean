import KiwiLean.R412.SearchTapePhysicalBoardRates
import KiwiLean.R412.SearchTapeClockRates

/-! Discharge the clock's complete per-query interface on an
arbitrary original candidate, including public source names, ground
set membership, clipped clock columns and real dynamic profile/mask. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter BoardMeter
variable {h k:ℕ} (a:PriceCase h k)
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "D" => a.pageKeys p scr
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
variable [Nonempty a.z.2.key.Cells]
private theorem boundInk {Y Z:Type} {m:ℕ} (p:ClockCart Y Z m) (M h w:ℕ)
    (zero:zeroTape.width≤w ∧ 2≤w)
    (dup:(textNat M).1.width≤w ∧ (textNat M).2≤w)
    (base:p.base.1.width≤w ∧ p.base.2≤w) (cash:p.bound.1.width≤w ∧ p.bound.2≤w)
    (scale:(p.scale h).1.width≤w ∧ (p.scale h).2≤w) (j:PanelSlot):
    (p.ink M h j).1.width≤w ∧ (p.ink M h j).2≤w:=by
  cases j <;> first | exact zero | exact scale | exact base | exact cash | exact dup
theorem true_cart_rates (M s:ℕ) (v:TapeRow a.w.numCols) (ok:v.ok) (short:Coeffs v s):
    (a.publishedCart p scr M).RawRates v N M (a.cartRate N M s) (a.cartRate N M s):=by
  let c:=a.publishedCart p scr M;let K:=a.cartRate N M s
  have E:a.equalityCash≤K:=by dsimp only [K,cartRate];omega
  have S0:a.supportCash≤K:=by dsimp only [K,cartRate];omega
  have A:a.alphaCash N≤K:=by dsimp only [K,cartRate];omega
  have S1:a.scalarBudget≤K:=by dsimp only [K,cartRate];omega
  have up (x:QRead) (U:x.1.width≤a.scalarBudget ∧ x.2≤a.scalarBudget):x.1.width≤K ∧ x.2≤K:=
    ⟨U.1.trans S1,U.2.trans S1⟩
  have scalar (q:Fraction) (U:fitScalar q a.scalarBudget):
      (Snapshot.copyScalar q).1.width≤K ∧ (Snapshot.copyScalar q).2≤K:=up _ ⟨U.2.1,U.2.2⟩
  have P:(S).labels.point.length=a.cache.labels.1.length*a.m:=by
    change (pairFlagCells a.cache.labels.1 a.cache.points.1 _ a.d).1.length=_
    simp only [pairFlagCells,flagCells,wholeList_val,crossRecords_val,List.length_map,List.length_product]
  have F:=a.all_scalars_fit p scr 0
  have Z:zeroTape.width≤K ∧ 2≤K:=by
    have J:zeroTape.width≤1:=by decide
    dsimp only [K,cartRate]
    omega
  have nat:(textNat M).1.width≤K ∧ (textNat M).2≤K:=by
    have H:=(QueryCap.nat_read M).2
    exact ⟨H.1.trans (by dsimp only [K,cartRate];omega),H.2.trans (by dsimp only [K,cartRate];omega)⟩
  have C:=a.pageDims p scr
  have baseCap:(3*(S).degreeMax+6)+(1+(S).col.length*((S).width+4)+3)+3≤a.alphaCash N:=by
    rw [C.1,C.2.1];change (3*N+6)+(1+a.w.numCols*(a.d+4)+3)+3≤_
    unfold alphaCash;omega
  have extraCap:(3*(S).degreeMax+6)+(3*(S).degreeMax+6)+(1+(S).col.length*((S).width+4)+3)+4=a.alphaCash N:=by
    rw [C.1,C.2.1];rfl
  refine ⟨by dsimp only [cartRate];omega,fun x z=>((S).pointWire_spec D x z).2.trans E,fun _ _=>scalar _ F.1,?_,?_,?_,?_,?_,?_⟩
  · intro i _ x;change ((S).globalMember D i x).2≤K;rw [(S).globalMember_spec]
    have V:=flagRead_fee (S).labels.point (S).width (i,x);rw [P] at V;exact V.trans S0
  · intro j _ slot;have V:=(a.all_scalars_fit p scr j).2.2.2.2.2.2.2
    have scale:(clockScale (S).scaleBank j).1.width≤K ∧ (clockScale (S).scaleBank j).2≤K:=
      up _ ⟨(Nat.le_add_right ..).trans V,(Nat.le_add_left ..).trans V⟩
    exact boundInk c M j K Z nat (scalar _ F.2.1) (scalar _ F.2.2.1) scale slot
  · intro j _ x z;have V:=(a.published_clock_cost p scr j 0 x x z).1
    exact V.trans (baseCap.trans A)
  · intro j _ i _ u x z;have V:=(a.published_clock_cost p scr j i u x z).2
    exact V.trans (extraCap ▸ A)
  · intro j _ x;have V:=a.genuine_board_bills p scr M s v ok short j x x
    exact V.2.2.trans (by dsimp only [K,cartRate];omega)
  · intro j _ x z;have V:=a.genuine_board_bills p scr M s v ok short j x z
    exact ⟨V.1.trans (by dsimp only [K,cartRate];omega),V.2.1.trans (by dsimp only [K,cartRate];omega)⟩
#print axioms true_cart_rates
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
