import KiwiLean.R412.SearchTerminalCrowding
import KiwiLean.R412.RationalBalance

/-! Measured rational balancing and ownership at an actual cut catalog row.
These are the exact polynomial-size finite scans (all maximizing pairs,
including ties, two endpoint coordinates, and the half-open slot floor),
not an assumed continuous assignment oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open scoped Classical
variable {f v j : ℕ}

def addPaid (a b : Fraction×ℕ) : Fraction×ℕ :=
  let q:=addQ a.1 b.1
  (q.1,a.2+b.2+q.2+3)
def subPaid (a b : Fraction×ℕ) : Fraction×ℕ :=
  let q:=addQ a.1 (flipQ b.1)
  (q.1,a.2+b.2+q.2+4)
def timesPaid (a b : Fraction×ℕ) : Fraction×ℕ :=
  let q:=mulQ a.1 b.1
  (q.1,a.2+b.2+q.2+3)
def maximumPaid (a b : Fraction×ℕ) : Fraction×ℕ :=
  let q:=maxTape a.1 b.1
  (q.1,a.2+b.2+q.2+3)
def equalPaid (a b : Fraction×ℕ) : Bool×ℕ :=
  let p:=leQ a.1 b.1
  let q:=leQ b.1 a.1
  (p.1&&q.1,a.2+b.2+p.2+q.2+4)

theorem addPaid_cert (a b : Fraction×ℕ) : CertifiedTape (addPaid a b).1 := certified_plus _ _
theorem subPaid_cert (a b : Fraction×ℕ) : CertifiedTape (subPaid a b).1 := certified_plus _ _
theorem timesPaid_cert (a b : Fraction×ℕ) : CertifiedTape (timesPaid a b).1 := certified_product _ _
theorem maximumPaid_cert {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) : CertifiedTape (maximumPaid a b).1 := maxTape_cert ha hb
theorem addPaid_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) : (addPaid a b).1.read=a.1.read+b.1.read := addQ_read ha.1 hb.1
theorem subPaid_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) : (subPaid a b).1.read=a.1.read-b.1.read := by
  change (addQ a.1 (flipQ b.1)).1.read=_
  rw [addQ_read ha.1 (show (flipQ b.1).valid from hb.1),flipQ_read,sub_eq_add_neg]
theorem timesPaid_read (a b : Fraction×ℕ) : (timesPaid a b).1.read=a.1.read*b.1.read := mulQ_read _ _
theorem maximumPaid_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) : (maximumPaid a b).1.read=max a.1.read b.1.read := maxTape_read ha.1 hb.1
theorem equalPaid_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) : (equalPaid a b).1=true ↔ a.1.read=b.1.read := by
  change ((leQ a.1 b.1).1&&(leQ b.1 a.1).1)=true ↔ _
  rw [Bool.and_eq_true,leQ_read ha.1 hb.1,leQ_read hb.1 ha.1,le_antisymm_iff]

structure CutTape (v f j : ℕ) where
  side : Fin f→Fin v→Bool×ℕ
  cost : Fin f→Fraction×ℕ
  root : Fin v
  leaf : Fin j→Fin v
  u : Fin f→Fin v
  vtx : Fin f→Fin v
  focus : Fin f
  aa : Fin j
  bb : Fin j

namespace CutTape
variable (Q : CutTape v f j)

def mathCuts : Perturbation.Exact.Cuts (Fin v) (Fin f) := ⟨fun e x=>(Q.side e x).1,Q.u,Q.vtx,fun e=>(Q.cost e).1.read⟩

def sep (x y : Fin v) (e : Fin f) : Bool×ℕ :=
  let p:=Q.side e x
  let q:=Q.side e y
  (p.1!=q.1,p.2+q.2+2)

def distance (x y : Fin v) := crowdedSum Q.cost (Q.sep x y)

def radius (z : Fin f→Fraction×ℕ) (i : Fin j) :=
  subPaid (Q.distance Q.root (Q.leaf i)) (timesPaid (bitsOf 2,1) (crowdedSum z (fun e=>Q.side e (Q.leaf i))))

def pair (z : Fin f→Fraction×ℕ) (i k : Fin j) :=
  subPaid (subPaid (Q.distance (Q.leaf i) (Q.leaf k)) (Q.radius z i)) (Q.radius z k)

def point (z : Fin f→Fraction×ℕ) (x : Fin v) :=
  let s:=timesPaid (Q.pair z Q.aa Q.bb) (bitsOf (1/2),1)
  let a:=subPaid (subPaid (Q.distance x (Q.leaf Q.aa)) (Q.radius z Q.aa)) s
  let b:=subPaid (subPaid (Q.distance x (Q.leaf Q.bb)) (Q.radius z Q.bb)) s
  maximumPaid a b

def owns (z : Fin f→Fraction×ℕ) : Bool×ℕ :=
  let a:=Q.pair z Q.aa Q.bb
  let p:=everyQ (fun i=>everyQ (fun k=>let b:=Q.pair z i k;let c:=leQ b.1 a.1;(c.1,b.2+a.2+c.2+3)) (List.finRange j)) (List.finRange j)
  let m:=addPaid (Q.point z (Q.u Q.focus)) (Q.point z (Q.vtx Q.focus))
  let q:=equalPaid m (Q.cost Q.focus)
  (p.1&&q.1,p.2+q.2+3)

def slot (z : Fin f→Fraction×ℕ) (r : Fraction×ℕ) : Signed×ℕ :=
  let a:=Q.point z (Q.u Q.focus)
  let b:=invQ r.1
  let c:=mulQ a.1 b.1
  let d:=floorQ c.1
  (d.1,a.2+r.2+b.2+c.2+d.2+5)

variable (hc : ∀ e,CertifiedTape (Q.cost e).1) (z : Fin f→Fraction×ℕ) (hz : ∀e,CertifiedTape (z e).1)

include hc in
theorem distance_spec (x y : Fin v) : CertifiedTape (Q.distance x y).1 ∧
    (Q.distance x y).1.read=Q.mathCuts.distance x y := by
  obtain ⟨H,E⟩:=crowdedSum_spec Q.cost (Q.sep x y) hc
  refine ⟨H,E.trans ?_⟩
  unfold Perturbation.Exact.Cuts.distance
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (Q.side e x).1=(Q.side e y).1 <;> simp [sep,mathCuts,h]

include hc hz in
theorem radius_spec (i : Fin j) : CertifiedTape (Q.radius z i).1 ∧
    (Q.radius z i).1.read=Q.mathCuts.radius Q.root Q.leaf (fun e=>(z e).1.read) i := by
  let p:=Q.distance Q.root (Q.leaf i)
  let q:=crowdedSum z (fun e=>Q.side e (Q.leaf i))
  have P:=Q.distance_spec hc Q.root (Q.leaf i)
  have H:=crowdedSum_spec z (fun e=>Q.side e (Q.leaf i)) hz
  refine ⟨subPaid_cert ..,?_⟩
  unfold radius Perturbation.Exact.Cuts.radius
  rw [subPaid_read P.1 (timesPaid_cert ..),timesPaid_read,bitsOf_read,P.2,H.2]
  rfl

include hc hz in
theorem pair_spec (i k : Fin j) : CertifiedTape (Q.pair z i k).1 ∧
    (Q.pair z i k).1.read=Q.mathCuts.pair Q.root Q.leaf (fun e=>(z e).1.read) i k := by
  have p:=Q.distance_spec hc (Q.leaf i) (Q.leaf k)
  have a:=Q.radius_spec hc z hz i
  have b:=Q.radius_spec hc z hz k
  refine ⟨subPaid_cert ..,?_⟩
  unfold pair Perturbation.Exact.Cuts.pair
  rw [subPaid_read (subPaid_cert ..) b.1,subPaid_read p.1 a.1,p.2,a.2,b.2]

include hc hz in
theorem point_spec (x : Fin v) : CertifiedTape (Q.point z x).1 ∧
    (Q.point z x).1.read=Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun e=>(z e).1.read) x := by
  have p:=Q.pair_spec hc z hz Q.aa Q.bb
  have da:=Q.distance_spec hc x (Q.leaf Q.aa)
  have db:=Q.distance_spec hc x (Q.leaf Q.bb)
  have ra:=Q.radius_spec hc z hz Q.aa
  have rb:=Q.radius_spec hc z hz Q.bb
  refine ⟨maximumPaid_cert (subPaid_cert ..) (subPaid_cert ..),?_⟩
  unfold point Perturbation.Exact.Cuts.point
  rw [maximumPaid_read (subPaid_cert ..) (subPaid_cert ..)]
  simp only [subPaid_read (subPaid_cert ..) (timesPaid_cert ..),subPaid_read da.1 ra.1,subPaid_read db.1 rb.1,timesPaid_read,bitsOf_read,da.2,db.2,ra.2,rb.2,p.2,div_eq_mul_inv]
  norm_num

private theorem owns_def {V F K : Type*} [Fintype F] [Fintype K]
    (Q : Perturbation.Exact.Cuts V F) (o : V) (leaf : K→V) (g : F) (a b : K) (z : F→ℚ) :
    Q.owns o leaf g a b z=true ↔
      (∀ i k,Q.pair o leaf z i k≤Q.pair o leaf z a b) ∧
      Q.point o leaf a b z (Q.u g)+Q.point o leaf a b z (Q.v g)=Q.cost g := by
  unfold Perturbation.Exact.Cuts.owns;exact decide_eq_true_iff

include hc hz in
theorem owns_read : (Q.owns z).1=true ↔ Q.mathCuts.owns Q.root Q.leaf Q.focus Q.aa Q.bb (fun e=>(z e).1.read)=true := by
  have p:=Q.pair_spec hc z hz Q.aa Q.bb
  have hu:=Q.point_spec hc z hz (Q.u Q.focus)
  have hv:=Q.point_spec hc z hz (Q.vtx Q.focus)
  unfold owns
  rw [Bool.and_eq_true,everyQ_true,equalPaid_read (addPaid_cert ..) (hc Q.focus),addPaid_read hu.1 hv.1,hu.2,hv.2]
  have H : Q.mathCuts.owns Q.root Q.leaf Q.focus Q.aa Q.bb (fun e=>(z e).1.read)=true ↔
    (∀ i k : Fin j,Q.mathCuts.pair Q.root Q.leaf (fun e=>(z e).1.read) i k ≤ Q.mathCuts.pair Q.root Q.leaf (fun e=>(z e).1.read) Q.aa Q.bb) ∧
      Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun e=>(z e).1.read) (Q.u Q.focus)+Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun e=>(z e).1.read) (Q.vtx Q.focus)=(Q.cost Q.focus).1.read := by
    exact owns_def Q.mathCuts Q.root Q.leaf Q.focus Q.aa Q.bb (fun e=>(z e).1.read)
  rw [H]
  apply and_congr _ Iff.rfl
  simp only [everyQ_true,List.mem_finRange,true_implies]
  refine forall_congr' fun i=>forall_congr' fun k=>?_ 
  rw [leQ_read (Q.pair_spec hc z hz i k).1.1 p.1.1,(Q.pair_spec hc z hz i k).2,p.2]

include hc hz in
theorem slot_read (r : Fraction×ℕ) : (Q.slot z r).1.read=⌊Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun e=>(z e).1.read) (Q.u Q.focus)/r.1.read⌋ := by
  have p := Q.point_spec hc z hz (Q.u Q.focus)
  unfold slot
  rw [floorQ_read (mulQ_valid ..),mulQ_read,p.2,invQ_read,div_eq_mul_inv]

#print axioms distance_spec
#print axioms radius_spec
#print axioms pair_spec
#print axioms point_spec
#print axioms owns_read
#print axioms slot_read
end CutTape
end KiwiLean.R412.BitWork
