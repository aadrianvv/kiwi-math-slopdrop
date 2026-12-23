import KiwiLean.R412.SearchTapeStripPeak

/-! Budget the maximum of all selected coordinate jumps and the signed
aggregate, including the case where the retained index list is empty.
This cost never enumerates the powerset or the possible retained nets. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X α:Type}
def netWidth (L w:ℕ):=3*(w+noneWidth L w)+2
def netFee (L w k:ℕ):=absGapFee (noneWidth L w) (noneFee L w k)+
  (1+L*(absGapFee w k+3))+(1+L*(cmpCap (netWidth L w)+3))+4

theorem netPeak_fee (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x y:X)
    (w k:ℕ) (W:norm.width≤w) (F:∀i∈sel,∀z,(f i z).1.valid ∧ (f i z).1.width≤w ∧ (f i z).2≤k) :
    (netPeak f sel norm left x y).1.width≤netWidth sel.length w ∧
    (netPeak f sel norm left x y).2≤netFee sel.length w k := by
  let L:=sel.length;let n:=noneWidth L w;let g:=noneFee L w k
  let a:=absoluteGap (netNone f sel norm left x) (netNone f sel norm left y)
  let d (i:α):=absoluteGap (f i x) (f i y);let vs:=gather d sel
  let total:=netWidth L w
  have H (z):=(netNone_fee f sel norm left z w k W F)
  have V (z):(netNone f sel norm left z).1.valid:=(quotQ_read _ _).2.1
  have av:a.1.valid:=(absoluteGap_spec _ _ (V x) (V y)).1
  have A:=absoluteGap_fee _ _ n g (H x) (H y)
  have T (i) (hi:i∈sel): (d i).1.valid ∧ (d i).1.width≤total ∧ (d i).2≤absGapFee w k := by
    have B:=absoluteGap_fee (f i x) (f i y) w k (F i hi x).2 (F i hi y).2
    exact ⟨(absoluteGap_spec _ _ (F i hi x).1 (F i hi y).1).1,B.1.trans (by dsimp only [total,netWidth];omega),B.2⟩
  have saved (z) (hz:z∈vs.1) : z.valid ∧ z.width≤total := by
    rw [show vs.1=sel.map _ from gather_rows ..,List.mem_map] at hz
    obtain ⟨i,hi,rfl⟩:=hz;exact ⟨(T i hi).1,(T i hi).2.1⟩
  have aw:a.1.width≤total:=A.1.trans (by dsimp only [total,netWidth];change 3*n+2≤3*(w+n)+2;omega)
  have m:=(compete_attains true a.1 vs.1 av (fun z hz=>(saved z hz).1)).1
  have tw: (compete true a.1 vs.1).1.width≤total:=
    (List.mem_cons.mp m).elim (fun E=>E.symm ▸ aw) (fun u=>(saved _ u).2)
  have va:=gather_cost d sel (absGapFee w k) (fun i hi=>(T i hi).2.2)
  have vc:=compete_work true a.1 vs.1 total ⟨av,aw⟩ saved
  have vl:vs.1.length=L:=by rw [show vs.1=sel.map _ from gather_rows ..,List.length_map]
  rw [vl] at vc
  exact ⟨tw,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A.2 va) vc) 4⟩

theorem netTotal_fee (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x:X)
    (w k:ℕ) (W:norm.width≤w) (F:∀i∈sel,∀z,(f i z).1.valid ∧ (f i z).1.width≤w ∧ (f i z).2≤k) :
    (netTotal f sel norm left x).1.width≤netWidth sel.length w ∧
    (netTotal f sel norm left x).2≤noneFee sel.length w k+qUnit (w+noneWidth sel.length w)+3 := by
  let a:=netNone f sel norm left x;let n:=noneWidth sel.length w
  have N:=netNone_fee f sel norm left x w k W F
  have A:a.1.width≤w+n:=N.1.trans (Nat.le_add_left ..)
  have B:norm.width≤w+n:=W.trans (Nat.le_add_right ..)
  exact ⟨(raw_prod_width A B).trans (Nat.le_succ _),
    Nat.add_le_add_right (Nat.add_le_add N.2 (mulQ_work a.1 norm A B)) 3⟩

#print axioms netPeak_fee
#print axioms netTotal_fee
end KiwiLean.R412.BitWork
