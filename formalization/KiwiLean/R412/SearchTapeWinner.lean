import KiwiLean.R412.SearchTapeAffine
import KiwiLean.R412.SearchRawFairWords
import KiwiLean.R412.RationalWinner

/-! A random centre's score never enumerates its 2^(M+5) possible
values. A single high-bit scan obtains its logarithm, even on a rejected
all-zero trial; winner ties respect the original vertex list order. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts.Exact
variable {X : Type} {M : ℕ}

theorem top_log (a : Word) : Nat.log 2 (value a)=(trim a).1.length-1 := by
  by_cases z : (trim a).1=[]
  · have vz : value a=0 := by rw [←(trim_val a).1,z]; rfl
    simp [z,vz]
  have pos : 0<(trim a).1.length := List.length_pos_iff.mpr z
  have E : (trim a).1.length-1+1=(trim a).1.length := by omega
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact trim_high a z
  rw [E,←(trim_val a).1]; exact value_small _

def levelWord (M : ℕ) (u : Word) :=
  let t:=trim u; let k:=M+4-(t.1.length-1); let v:=emitSmall k
  (v.1,t.2+v.2+2*t.1.length+2*M+7)

theorem levelWord_read (M : ℕ) (u : Word) : value (levelWord M u).1=M+4-Nat.log 2 (value u) := by
  change value (emitSmall _).1=_
  rw [emitSmall_number,top_log]

theorem levelWord_fee (M : ℕ) (u : Word) (hu : u.length≤M+5) :
    (levelWord M u).1.length≤M+5 ∧ (levelWord M u).2≤32*(M+6)^2+9*(M+6)+10 := by
  let t:=trim u; let k:=M+4-(t.1.length-1); have kM : k≤M+4 := Nat.sub_le ..
  have H:=emitSmall_work k; have tw:=trim_length u; have tt:=(trim_val u).2
  have vc : (emitSmall k).2≤32*(M+6)^2 := H.2.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _))
  change (emitSmall k).1.length≤_ ∧ t.2+(emitSmall k).2+2*t.1.length+2*M+7≤_
  change t.1.length≤_ at tw; change t.2=1+5*u.length at tt; constructor <;> omega

def storedScore (M : ℕ) (u : Word) (p d : Fraction) :=
  let k:=levelWord M u; let t:=mulQ p (integral k.1); let r:=minusQ t.1 d
  (r.1,k.2+t.2+r.2+4)

theorem storedScore_read (M : ℕ) (u : Word) {p d : Fraction} (dv : d.valid) :
    CertifiedTape (storedScore M u p d).1 ∧
      (storedScore M u p d).1.read=p.read*((M+4-Nat.log 2 (value u):ℕ):ℚ)-d.read := by
  refine ⟨certified_plus ..,?_⟩
  change (minusQ _ _).1.read=_
  rw [minusQ_read (mulQ_valid ..) dv,mulQ_read,integral_read,levelWord_read]

def scoreBill (M w : ℕ) :=
  let v:=w+M+6
  32*(M+6)^2+9*(M+6)+10+qUnit v+qUnit (3*v+1)+4

theorem storedScore_fee (M w : ℕ) (u : Word) (p d : Fraction) (hu : u.length≤M+5)
    (pc : p.width≤w) (dc : d.width≤w) : (storedScore M u p d).2≤scoreBill M w := by
  let v:=w+M+6; let k:=levelWord M u; let t:=mulQ p (integral k.1)
  have ⟨kl,kc⟩:=levelWord_fee M u hu
  have pu : p.width≤v := pc.trans (by dsimp only [v]; omega)
  have ku : (integral k.1).width≤v := by
    rw [integral_width]; change (levelWord M u).1.length≤M+5 at kl
    exact max_le (kl.trans (by dsimp only [v]; omega)) (by dsimp only [v]; omega)
  have tc:=mulQ_work p (integral k.1) pu ku
  have tw : t.1.width≤3*v+1 := raw_prod_width pu ku
  have C:=addQ_work t.1 (flipQ d) tw (show (flipQ d).width≤3*v+1 from dc.trans (by dsimp only [v]; omega))
  change k.2+t.2+(addQ _ _).2+4≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add kc tc) C) 4

def bestWord (score : X→Fraction×ℕ) (x : X) : List X→(X×Fraction)×ℕ
  | []=>let b:=score x; ((x,b.1),b.2+2)
  | y::l=>let b:=bestWord score x l; let z:=score y; let c:=leQ b.1.2 z.1
          (if c.1 then (y,z.1) else b.1,b.2+z.2+c.2+4)

theorem bestWord_read (score : X→Fraction×ℕ) (f : X→ℚ)
    (H : ∀j,CertifiedTape (score j).1 ∧ (score j).1.read=f j) (x : X) (l : List X) :
    let b:=(bestWord score x l).1
    b.1=peak f x l ∧ CertifiedTape b.2 ∧ b.2.read=f b.1 := by
  induction l with
  | nil=>exact ⟨rfl,H x⟩
  | cons y l ih=>
    obtain ⟨B,C,V⟩:=ih
    have T:=leQ_read C.1 (H y).1.1
    rw [V,B,(H y).2] at T
    change (leQ (bestWord score x l).1.2 (score y).1).1=true ↔ f (peak f x l)≤f y at T
    rw [bestWord,peak]; dsimp only
    by_cases h : (leQ (bestWord score x l).1.2 (score y).1).1=true
    · rw [ite_eq_left h,ite_eq_left (T.mp h)]; exact ⟨rfl,H y⟩
    rw [ite_eq_right h,ite_eq_right (mt T.mpr h)]; exact ⟨B,C,V⟩

theorem bestWord_work (score : X→Fraction×ℕ) (w K : ℕ)
    (H : ∀j,(score j).1.width≤w ∧ (score j).2≤K) (x : X) (l : List X) :
    (bestWord score x l).1.2.width≤w ∧
      (bestWord score x l).2≤K+2+l.length*(K+(qUnit w+5*(3*w+2)+7)+4) := by
  induction l with
  | nil=>simpa [bestWord] using And.intro (H x).1 (Nat.add_le_add_right (H x).2 2)
  | cons y l ih=>
    let b:=bestWord score x l; let z:=score y
    have W:=leQ_work b.1.2 z.1 ih.1 (H y).1
    have S:=(H y).2
    rw [bestWord,List.length_cons,Nat.succ_mul]; dsimp only
    constructor
    · split <;> first | exact (H y).1 | exact ih.1
    change (leQ (bestWord score x l).1.2 (score y).1).2≤_ at W
    have I:=ih.2
    change (bestWord score x l).2+(score y).2+(leQ (bestWord score x l).1.2 (score y).1).2+4≤_; omega

#print axioms storedScore_fee
#print axioms bestWord_read
#print axioms bestWord_work
end KiwiLean.R412.BitWork
