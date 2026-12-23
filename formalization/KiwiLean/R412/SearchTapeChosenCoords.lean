import KiwiLean.R412.SearchTapeColourWire
import KiwiLean.R412.SearchTapeStripSelect
import KiwiLean.R412.RationalPulse

/-! No chosen subtype is an input to the machine. Signed differences are
summed along the selected physical address list. The extra coordinate
really divides by the stored norm, including the zero-norm branch. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X I : Type} {n : ℕ}

def betaGap {α:Type} (f:α→X→Fraction×ℕ) (x y:X) (i:α) :=
  let a:=f i x;let b:=f i y;let t:=minusQ a.1 b.1
  (t.1,a.2+b.2+t.2+5)

theorem betaGap_spec {α:Type} (f:α→X→Fraction×ℕ) (x y:X) (i:α)
    (V:(f i x).1.valid) (U:(f i y).1.valid) :
    CertifiedTape (betaGap f x y i).1 ∧ (betaGap f x y i).1.read=(f i x).1.read-(f i y).1.read :=
  ⟨certified_plus ..,minusQ_read V U⟩

def netNone {α:Type} (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x:X) :=
  let s:=sumValues (betaGap f x left) sel;let q:=quotQ s.1 norm;(q.1,s.2+q.2+3)

theorem netNone_spec (Q:Bump.Exact.Strip X n) (B:Bump.Exact.Weights I X) (s ε K:ℚ)
    (f:Fin (n+1)→X→Fraction×ℕ) (sel:List (Fin (n+1))) (norm:Fraction) (x:X)
    (nd:sel.Nodup) (eq:sel.toFinset=Q.chosen ε) (N:norm.read=Q.norm)
    (F:∀i∈sel,∀x,(f i x).1.valid ∧ (f i x).1.read=Q.beta B s ε K i x) :
    CertifiedTape (netNone f sel norm Q.left x).1 ∧
    (netNone f sel norm Q.left x).1.read=Q.coord B s ε K (Q.chosen ε) none x := by
  let d (i:Fin (n+1)):=Q.beta B s ε K i x-Q.beta B s ε K i Q.left
  have H (i) (hi:i∈sel) := betaGap_spec f x Q.left i (F i hi x).1 (F i hi Q.left).1
  have E (i) (hi:i∈sel) : (betaGap f x Q.left i).1.read=d i := by
    rw [(H i hi).2,(F i hi x).2,(F i hi Q.left).2]
  obtain ⟨_,Z⟩:=sumValues_valid (betaGap f x Q.left) sel (fun i hi=>(H i hi).1.1)
  have L : sel.map (fun i=>(betaGap f x Q.left i).1.read)=sel.map d :=
    List.map_congr_left.mpr E
  let u:=sumValues (betaGap f x Q.left) sel
  obtain ⟨V,C⟩:=quotQ_read u.1 norm
  refine ⟨C,V.trans ?_⟩
  rw [Z,L,orderedSum sel nd d,eq,N]
  change ((∑i∈Q.chosen ε,d i)/Q.norm)=((∑i:Q.chosen ε,d i.val)/Q.norm)
  rw [Finset.sum_coe_sort]

def netTotal {α:Type} (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x:X) :=
  let a:=netNone f sel norm left x;let t:=mulQ a.1 norm;(t.1,a.2+t.2+3)

theorem netTotal_spec (Q:Bump.Exact.Strip X n) (B:Bump.Exact.Weights I X) (s ε K:ℚ)
    (f:Fin (n+1)→X→Fraction×ℕ) (sel:List (Fin (n+1))) (norm:Fraction) (x:X)
    (nd:sel.Nodup) (eq:sel.toFinset=Q.chosen ε) (N:norm.read=Q.norm)
    (F:∀i∈sel,∀x,(f i x).1.valid ∧ (f i x).1.read=Q.beta B s ε K i x) :
    (netTotal f sel norm Q.left x).1.read=Q.total B s ε K x := by
  change (mulQ _ _).1.read=_
  rw [mulQ_read,(netNone_spec Q B s ε K f sel norm x nd eq N F).2,N];rfl

theorem betaGap_fee {α:Type} (f:α→X→Fraction×ℕ) (x y:X) (i:α) (w k:ℕ)
    (A:(f i x).1.width≤w ∧ (f i x).2≤k) (B:(f i y).1.width≤w ∧ (f i y).2≤k) :
    (betaGap f x y i).1.width≤3*w+2 ∧ (betaGap f x y i).2≤k+k+qUnit w+5 := by
  exact ⟨raw_sum_width A.1 (show (flipQ (f i y).1).width≤w from B.1),
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A.2 B.2)
      (addQ_work _ (flipQ (f i y).1) A.1 B.1)) 5⟩

def noneWidth (L w:ℕ):=3*(sumCap L (3*w+2)+1)+1
def noneFee (L w k:ℕ):=sumVisit L (3*w+2) (k+k+qUnit w+5)+quotCap (sumCap L (3*w+2))+3

theorem netNone_fee {α:Type} (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x:X)
    (w k:ℕ) (N:norm.width≤w) (F:∀i∈sel,∀y,(f i y).1.valid ∧ (f i y).1.width≤w ∧ (f i y).2≤k) :
    (netNone f sel norm left x).1.width≤noneWidth sel.length w ∧
      (netNone f sel norm left x).2≤noneFee sel.length w k := by
  have S:=sumValues_spec (betaGap f x left) sel (3*w+2) (k+k+qUnit w+5) (fun i hi=>
    ⟨(betaGap_spec f x left i (F i hi x).1 (F i hi left).1).1.1,
      betaGap_fee f x left i w k (F i hi x).2 (F i hi left).2⟩)
  have W:w≤sumCap sel.length (3*w+2) := by unfold sumCap;omega
  have Q:=quotQ_cost S.2.1 (N.trans W)
  exact ⟨Q.1,Nat.add_le_add_right (Nat.add_le_add S.2.2 Q.2) 3⟩

#print axioms netNone_spec
#print axioms netTotal_spec
#print axioms netNone_fee
end KiwiLean.R412.BitWork
