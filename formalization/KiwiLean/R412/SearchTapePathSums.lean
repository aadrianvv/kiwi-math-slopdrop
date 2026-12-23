import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.SearchLPTapeDot
import KiwiLean.R412.BellmanComplexity

/-! Bounded real tape arithmetic for the variable-length path costs in
the adaptive clock's Bellman comparisons. The proof covers arbitrary
bounded rational arrays and repeated coordinates; it does not need
a supplied or computed common denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

def pathTotal (x : TapeRow m) : List (Fin m)→Fraction×ℕ
  | [] => (zeroTape,2)
  | j::r => let v:=x.fetch j; let p:=pathTotal x r; let q:=addQ v.1 p.1
            (q.1,v.2+p.2+q.2+4)

theorem pathTotal_spec (x : TapeRow m) (ok : x.ok) (l : List (Fin m)) :
    CertifiedTape (pathTotal x l).1 ∧ (pathTotal x l).1.read=cost x.point l := by
  induction l with
  | nil => exact ⟨show CertifiedTape (bitsOf 0) from certified_bits 0,zeroTape_ok.1⟩
  | cons j l ih =>
    refine ⟨certified_plus ..,?_⟩
    change (addQ _ _).1.read=x.point j+cost x.point l
    rw [addQ_read (ok j).1 ih.1.1,ih.2]; rfl

theorem path_fraction {s : ℕ} (x : Point m) (h : ∀j,Short s (x j)) (l : List (Fin m)) :
    (cost x l).den≤2^(l.length*s) ∧ |cost x l|≤(l.length:ℚ)*2^s := by
  induction l with
  | nil => simp [cost]
  | cons j l ih =>
    change (x j+cost x l).den≤2^((l.length+1)*s) ∧ |x j+cost x l|≤((l.length+1:ℕ):ℚ)*2^s
    constructor
    · rw [Nat.succ_mul,pow_add,Nat.mul_comm (2^(l.length*s)) (2^s)]
      exact (Nat.le_of_dvd (Nat.mul_pos (x j).den_pos (cost x l).den_pos) (Rat.add_den_dvd ..)).trans
        (Nat.mul_le_mul (h j).1 ih.1)
    push_cast; rw [add_mul,one_mul]
    have H:=(abs_add_le (x j) (cost x l)).trans (add_le_add (h j).bound ih.2)
    linarith

def pathWidth (s L : ℕ) := L*s+(L+s)+1

theorem path_window {s L : ℕ} (x : Point m) (h : ∀j,Short s (x j)) (l : List (Fin m)) (len : l.length≤L) :
    Within (pathWidth s L) (cost x l) := by
  have P:=path_fraction x h l
  have a : l.length≤2^L := len.trans Nat.lt_two_pow_self.le
  apply Short.within
  apply Short.combine
  · exact P.1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ len))
  rw [pow_add]; exact P.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity))

theorem pathTotal_work {s L} (x : TapeRow m) (ok : x.ok) (h : ∀j,Short s (x.point j))
    (l : List (Fin m)) (len : l.length≤L) :
    (pathTotal x l).2≤2+l.length*(2*m+qUnit (pathWidth s L)+6) := by
  induction l with
  | nil => simp [pathTotal]
  | cons j l ih =>
    have len' : l.length≤L := by simp at len; omega
    let w:=pathWidth s L
    have sw : s+s+1≤w := by
      change s+s+1≤L*s+(L+s)+1
      have p : 1≤L := by simp at len; omega
      have t:=Nat.mul_le_mul_right s p; simp only [one_mul] at t; omega
    have sw' : s+1≤w := by omega
    have X : (x.fetch j).1.width≤w := (ok j).2 _ ⟨(h j).within.1.trans_le (Nat.pow_le_pow_right (by decide) sw'),(h j).within.2.trans_le (Nat.pow_le_pow_right (by decide) sw')⟩
    have P := pathTotal_spec x ok l
    have Y : (pathTotal x l).1.width≤w := P.1.2 _ (P.2 ▸ path_window x.point h l len')
    have A:=addQ_work _ _ X Y
    have C:=fetch_work x j; have T:=ih len'
    change (x.fetch j).2+(pathTotal x l).2+(addQ _ _).2+4≤2+(l.length+1)*(2*m+qUnit w+6)
    change (pathTotal x l).2≤2+l.length*(2*m+qUnit w+6) at T
    rw [Nat.succ_mul]; omega

#print axioms path_window
#print axioms pathTotal_work
end KiwiLean.R412.BitWork
