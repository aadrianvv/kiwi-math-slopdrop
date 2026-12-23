import KiwiLean.R412.SearchTerminalRawCaps
import KiwiLean.R412.SearchTerminalChartGrowth
import KiwiLean.R412.SearchTapeQueryBudget

/-! Growth of the exact raw accessor envelope, rather than a blanket
external work bound. Keeping the polynomial algebra separate from the
actual reached reports avoids unfolding the retained optimizer. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
variable {α : Type} {s : α→ℕ}

theorem ordinalFetch_growth {n w : α→ℕ} (hn : VisitGrowth s n) (hw : VisitGrowth s w) :
    VisitGrowth s (fun i=>ordinalFetchFee (n i) (w i)) := by
  unfold ordinalFetchFee
  exact (((((VisitGrowth.const 3).mul hn).add (VisitGrowth.const 2)).mul
    (hw.add (VisitGrowth.const 1))).add hw).add (VisitGrowth.const 3)

theorem ordinalLocate_growth {n w : α→ℕ} (hn : VisitGrowth s n) (hw : VisitGrowth s w) :
    VisitGrowth s (fun i=>ordinalLocateFee (n i) (w i)) := by
  exact ((VisitGrowth.const 1).add (hn.mul (hw.add (VisitGrowth.const 4)))).add (VisitGrowth.const 3)

theorem report_raw_growth {n e w fs fl : α→ℕ} {d q a l : α→QueryCap}
    (hn : VisitGrowth s n) (he : VisitGrowth s e) (hw : VisitGrowth s w)
    (hd : QueryCap.Grows s d) (hq : QueryCap.Grows s q) (ha : QueryCap.Grows s a)
    (hl : QueryCap.Grows s l) (hfs : VisitGrowth s fs) (hfl : VisitGrowth s fl) :
    VisitGrowth s (fun i=>(d i).width+(q i).width+(a i).width+(l i).width+2) ∧
    VisitGrowth s (fun i=>2*ordinalFetchFee (n i) (w i)+ordinalFetchFee (e i) (w i)+(d i).fee+fs i+fl i+(a i).fee+(l i).fee+
      invBill (d i).width+invBill ((q i).width+1)+invBill (a i).width+invBill (l i).width+12) := by
  refine ⟨(((hd.1.add hq.1).add ha.1).add hl.1).add (VisitGrowth.const 2),?_⟩
  have P:=ordinalFetch_growth hn hw
  have Q:=ordinalFetch_growth he hw
  have I:=inv_growth hd.1
  have J:=inv_growth (hq.1.add (VisitGrowth.const 1))
  have A:=inv_growth ha.1
  have L:=inv_growth hl.1
  exact ((((((((((((VisitGrowth.const 2).mul P).add Q).add hd.2).add hfs).add hfl).add ha.2).add hl.2).add I).add J).add A).add L).add (VisitGrowth.const 12)

theorem paint_raw_growth {n w L N C K : α→ℕ}
    (hn : VisitGrowth s n) (hw : VisitGrowth s w) (hL : VisitGrowth s L) (hN : VisitGrowth s N)
    (hC : VisitGrowth s C) (hK : VisitGrowth s K) :
    VisitGrowth s (fun i=>ordinalFetchFee (n i) (w i)+
      (1+L i*(C i+3)+(1+N i*(K i+3))+3)+ordinalLocateFee (n i) (w i)+3) := by
  have A:VisitGrowth s (fun i=>1+L i*(C i+3)):=(VisitGrowth.const 1).add (hL.mul (hC.add (VisitGrowth.const 3)))
  have B:VisitGrowth s (fun i=>1+N i*(K i+3)):=(VisitGrowth.const 1).add (hN.mul (hK.add (VisitGrowth.const 3)))
  exact (((ordinalFetch_growth hn hw).add ((A.add B).add (VisitGrowth.const 3))).add (ordinalLocate_growth hn hw)).add (VisitGrowth.const 3)

#print axioms report_raw_growth
#print axioms paint_raw_growth
end KiwiLean.R412.BitWork
