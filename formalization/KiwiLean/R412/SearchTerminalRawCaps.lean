import KiwiLean.R412.SearchTerminalOrdinalReportCost
import KiwiLean.R412.SearchTapeSignalBankCost

/-! The retained report's literal distance, signal bank and stored paint
rows give uniform bounds for every terminal ordinal query. This counts
both the physical name scans and the certified rational normalization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter Adaptive

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

theorem terminal_report_bounds (xs : FinBook X) (es : FinBook E)
    (w : ℕ) (rep : ReportStore X E) (eq : X→X→Bool×ℕ) (edge : E→E→Bool×ℕ)
    (d s a l : QueryCap) (fs fl : ℕ)
    (D : ∀ x y,d.Holds (rep.distance eq x y))
    (S : ReportPrice.SignalCaps rep.signal edge eq s a l fs fl) :
    let W:=d.width+s.width+a.width+l.width+2
    let T:=2*ordinalFetchFee xs.data.length w+ordinalFetchFee es.data.length w+d.fee+fs+fl+a.fee+l.fee+
      invBill d.width+invBill (s.width+1)+invBill a.width+invBill l.width+12
    PaidBound W T rep.ordinalAmp ∧ PaidBound W T rep.ordinalLong ∧
    (∀ e,PaidBound W T (rep.ordinalLength es w edge e)) ∧
    (∀ e x,PaidBound W T (rep.ordinalScore xs es w eq edge e x)) ∧
    (∀ x y,PaidBound W T (rep.ordinalDist xs w eq x y)) := by
  dsimp only
  have ha:=normalizedRead_fee _ a.width a.fee S.amplitude.2.1 S.amplitude.2.2
  have hl:=normalizedRead_fee _ l.width l.fee S.longer.2.1 S.longer.2.2
  refine ⟨bound_weaken ha (by omega) (by omega),bound_weaken hl (by omega) (by omega),?_,?_,?_⟩
  · intro e
    have H:=normalizedOrdinal₁_work es w (s.width+1) fl (rep.signal.length edge)
      (fun e=>(S.length e).2.1) (fun e=>(S.length e).2.2) e
    exact bound_weaken H (by omega) (by omega)
  · intro e x
    have H:=normalizedOrdinal₂_work es xs w (s.width+1) fs (rep.signal.score edge eq)
      (fun e x=>(S.score e x).2.1) (fun e x=>(S.score e x).2.2) e x
    exact bound_weaken H (by omega) (by omega)
  · intro x y
    have H:=normalizedOrdinal₂_work xs xs w d.width d.fee (rep.distance eq)
      (fun x y=>(D x y).2.1) (fun x y=>(D x y).2.2) x y
    exact bound_weaken H (by omega) (by omega)

theorem paintCell_uniform_fee {l M : ℕ} (rows : List (Fin (l+4)×SplitRows X M))
    (root : X) (cmp : Fin (l+4)→Fin (l+4)→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (L N C K : ℕ)
    (len : rows.length≤L) (width : ∀ p∈rows,p.2.names.length≤N)
    (hc : ∀ a b,(cmp a b).2≤C) (hk : ∀ a b,(tag a b).2≤K)
    (j : Fin (l+4)) (i : Fin M) (x : X) :
    (paintCell rows root cmp tag j i x).2≤1+L*(C+3)+(1+N*(K+3))+3 := by
  let d:SplitRows X M:=⟨[],[]⟩
  let g:=firstCell cmp d j rows
  have A: g.2≤1+L*(C+3):=
    (firstCell_cost cmp C hc d j rows).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
  have B:g.1.names.length≤N:=ReportPrice.firstCell_preserves cmp d j rows
    (fun p=>p.names.length≤N) (Nat.zero_le _) width
  have Q:=(firstCell_cost tag K hk root (i,x) g.1.names).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ B) 1)
  exact Nat.add_le_add_right (Nat.add_le_add A Q) 3

#print axioms terminal_report_bounds
#print axioms paintCell_uniform_fee
end KiwiLean.R412.BitWork
