import KiwiLean.R412.SearchTapeLexicographic

/-! Uniform time for lexicographic reconstruction on every *feasible*
base system. The physical solver first executes its unconditional bit
decision; its negative branch never invokes this optimizer. The face
and bounded-lock invariants here are proved along the actual transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m : ℕ}

def lockSize (m r p s : ℕ) := m+r+p+(m+1)+s+2
def sweepBill (m r p s K : ℕ) := (1+m*(2*m+8)+(m+1)*(m+2)+3)+(lockSize m r p s)^K+5

theorem sweepWords_charge (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (all : ∀j,j∈ps.map Prod.fst) (box : P.box) (hb : P.bits s) (H : ExactLP.Face P (rs.map entered))
    (hr : ExactLP.FitBits (rs.map entered) (ExactLP.queryBits m r s)) (l : List (Fin m))
    (len : l.length+rs.length≤m+1) (K : ℕ)
    (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K) :
    (sweepWords ps s l rs).2≤1+l.length*sweepBill m r ps.length s K := by
  induction l generalizing rs with
  | nil=>simp [sweepWords]
  | cons i l ih =>
    let u:=unitWord i; let k:=minWord ps rs u.1 s; let z:=sweepWords ps s l (⟨k.1,u.1⟩::rs)
    have U : u.1.ok:=unitWord_ok _; have E : u.1.point=ExactLP.unit i := unitWord_read _
    have us : ∀j,Short s (u.1.point j) := by rw [E]; exact ExactLP.unit_short i
    obtain ⟨ko,kread⟩:=minWord_read P ps rs u.1 s base ok bok U
    have mc:=minWord_work P ps rs u.1 s base ok bok U hb hr us
    have mc' : k.2≤(lockSize m r ps.length s)^K := (mc.trans (power ..)).trans
      (Nat.pow_le_pow_left (by unfold lockSize; simp only [List.length_cons] at len; omega) K)
    have hrr : ExactLP.FitBits (rs.map entered) (ExactLP.queryBits m (Fintype.card (Fin r)) s) := by simpa using hr
    obtain ⟨hv,hr'⟩ := ExactLP.minimize_spec all box hb H hrr us
    have bk : fitBank (⟨k.1,u.1⟩::rs) := by
      intro p hp; rcases List.mem_cons.mp hp with rfl|e
      · exact ⟨ko,U⟩
      exact bok p e
    have next : (⟨k.1,u.1⟩::rs).map entered =
        (u.1.point,ExactLP.minimize P (ps.map Prod.fst) s (rs.map entered) u.1.point)::rs.map entered := by
      simp only [List.map_cons,entered,k,kread]
    have face : ExactLP.Face P ((⟨k.1,u.1⟩::rs).map entered) := next ▸ H.cons box hv
    have hB : ExactLP.FitBits ((⟨k.1,u.1⟩::rs).map entered) (ExactLP.queryBits m r s) := by
      rw [next]; simpa using hr'
    have cc : z.2≤1+l.length*sweepBill m r ps.length s K :=
      ih _ bk face hB (by simp only [List.length_cons] at len ⊢; omega)
    have uc : u.2≤1+m*(2*m+8)+(m+1)*(m+2)+3 := unitWord_fee i
    have single:u.2+k.2+5≤sweepBill m r ps.length s K:=Nat.add_le_add_right (Nat.add_le_add uc mc') 5
    rw [sweepWords,List.length_cons,Nat.succ_mul]
    change u.2+k.2+z.2+5≤_;omega

def selectBill (m r p s K : ℕ) :=
  (lockSize m r p s)^K+(1+m*sweepBill m r p s K)+
    (1+m*((1+m*(2*m+5))+3)+(m+1)*(m+2)+3)+(m+1)*(m+2)+5

theorem selectWords_charge (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (c : TapeRow m) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (co : c.ok)
    (all : ∀j,j∈ps.map Prod.fst) (box : P.box) (hb : P.bits s) (feas : ∃x,P.feasible x)
    (cs : ∀j,Short s (c.point j)) (K : ℕ) (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K) :
    (selectWords ps s c).2≤selectBill m r ps.length s K := by
  let v:=minWord ps [] c s; let a:=sweepWords ps s (List.finRange m) [⟨v.1,c⟩]
  have e : fitBank ([] : List (Inequality m)) := by simp [fitBank]
  have fit (b : ℕ) : ExactLP.FitBits ([] : ExactLP.Locks m) b := by simp [ExactLP.FitBits]
  have hv:=minWord_work P ps [] c s base ok e co hb (fit _) cs
  have vc : v.2≤(lockSize m r ps.length s)^K := (hv.trans (power ..)).trans
    (Nat.pow_le_pow_left (by unfold lockSize; simp) _)
  obtain ⟨vo,vr⟩:=minWord_read P ps [] c s base ok e co
  have single : fitBank [⟨v.1,c⟩] := by simp only [fitBank,List.mem_singleton]; rintro x rfl; exact ⟨vo,co⟩
  obtain ⟨x,hx⟩:=feas
  have H:=ExactLP.start_face hx
  obtain ⟨least,lock⟩:=ExactLP.minimize_spec all box hb H (fit _) cs
  have next : ([⟨v.1,c⟩] : List (Inequality m)).map entered =
    [(c.point,ExactLP.minimize P (ps.map Prod.fst) s [] c.point)] := by
    simp only [List.map_cons,List.map_nil,entered,v,vr]
  have hh : ExactLP.Face P (([⟨v.1,c⟩] : List (Inequality m)).map entered) := next ▸ H.cons box least
  have hf : ExactLP.FitBits (([⟨v.1,c⟩] : List (Inequality m)).map entered) (ExactLP.queryBits m r s) := by
    rw [next]; simpa using lock
  have az:=sweepWords_charge P ps _ s base ok single all box hb hh hf (List.finRange m) (by simp) K power
  have ac : a.2≤1+m*sweepBill m r ps.length s K := by simpa only [List.length_finRange] using az
  have al : a.1.length=m := (sweepWords_state P ps _ s base ok single (List.finRange m)).1.trans (List.length_finRange)
  have f:=tabulate_work (fun i : Fin m=>pickWord i a.1) (1+m*(2*m+5))
    (fun i=>by simpa only [al] using pickWord_cost i a.1)
  change v.2+a.2+(tabulate (fun i:Fin m=>pickWord i a.1)).2+(m+1)*(m+2)+5≤selectBill m r ps.length s K
  unfold selectBill; omega

theorem selectCost_growth {α : Type} {n m r p s : α→ℕ} (K : ℕ)
    (M : Growth n m) (R : Growth n r) (P : Growth n p) (S : Growth n s) :
    Growth n (fun x=>selectBill (m x) (r x) (p x) (s x) K) := by
  unfold selectBill lockSize sweepBill
  repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms sweepWords_charge
#print axioms selectWords_charge
end KiwiLean.R412.BitWork
