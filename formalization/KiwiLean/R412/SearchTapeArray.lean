import KiwiLean.R412.SearchDotTape
import KiwiLean.R412.SearchFractionView

/-! Addressed, materialized rational rows. Fetches use a real linear list
walk. The construction pass evaluates each generating function once, before
the returned table is reused on subsequent perceptron or score scans. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def walkAt {α : Type} (fallback : α) : List α → ℕ → α×ℕ
  | [],_ => (fallback,1)
  | a::_,0 => (a,2)
  | _::s,i+1 => let t := walkAt fallback s i; (t.1,t.2+2)

theorem walkAt_read {α : Type} (d : α) (l : List α) (j : ℕ) (h : j<l.length) :
    (walkAt d l j).1=l[j] := by
  induction l generalizing j with
  | nil => simp at h
  | cons a r ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ h)

theorem walkAt_cost {α : Type} (d : α) (l : List α) (j : ℕ) :
    (walkAt d l j).2≤2*l.length+2 := by
  induction l generalizing j with
  | nil => simp [walkAt]
  | cons a r ih =>
    cases j with
    | zero => simp [walkAt]
    | succ j =>
      change (walkAt d r j).2+2≤2*(r.length+1)+2
      have := ih j; omega

def gather {α β : Type} (c : α→β×ℕ) : List α→List β×ℕ
  | [] => ([],1)
  | x::r => let v := c x; let z := gather c r; (v.1::z.1,v.2+z.2+3)

theorem gather_rows {α β : Type} (c : α→β×ℕ) (l : List α) :
    (gather c l).1=l.map (fun x => (c x).1) := by
  induction l with | nil => rfl | cons x r h => simp [gather,h]

theorem gather_cost {α β : Type} (c : α→β×ℕ) (l : List α) (K : ℕ) (h : ∀j∈l,(c j).2≤K) :
    (gather c l).2≤1+l.length*(K+3) := by
  induction l with
  | nil => simp [gather]
  | cons j r ih =>
    have H := h j (by simp)
    have T := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (c j).2+(gather c r).2+3≤1+(r.length+1)*(K+3)
    rw [Nat.succ_mul]; omega

structure TapeRow (m : ℕ) where
  rows : List Fraction
  length : rows.length=m

def TapeRow.fetch {m : ℕ} (x : TapeRow m) (i : Fin m) := walkAt zeroTape x.rows i
def TapeRow.point {m : ℕ} (x : TapeRow m) (i : Fin m) := (x.fetch i).1.read

def tabulate {m : ℕ} (f : Fin m→Fraction×ℕ) : TapeRow m×ℕ :=
  let v := gather f (List.finRange m)
  (⟨v.1,by rw [show v.1=(List.finRange m).map _ from gather_rows ..,List.length_map,List.length_finRange]⟩,
    v.2+(m+1)*(m+2)+3)

theorem fetch_tabulate {m : ℕ} (f : Fin m→Fraction×ℕ) (i : Fin m) :
    ((tabulate f).1.fetch i).1=(f i).1 := by
  let l := (gather f (List.finRange m)).1
  have B : l.length=m := (tabulate f).1.length
  change (walkAt zeroTape l i).1=_
  rw [walkAt_read _ _ _ (B.symm ▸ i.isLt)]
  dsimp only [l]; simp [gather_rows]

theorem fetch_work {m : ℕ} (v : TapeRow m) (i : Fin m) : (v.fetch i).2≤2*m+2 :=
  (walkAt_cost zeroTape v.rows i).trans_eq (by rw [v.length])

theorem tabulate_work {m : ℕ} (f : Fin m→Fraction×ℕ) (K : ℕ) (h : ∀i,(f i).2≤K) :
    (tabulate f).2≤1+m*(K+3)+(m+1)*(m+2)+3 := by
  have H := gather_cost f (List.finRange m) K (fun i _ => h i)
  rw [List.length_finRange] at H
  exact Nat.add_le_add_right (Nat.add_le_add_right H _) _

def paired {m : ℕ} (x y : TapeRow m) (i : Fin m) :=
  let a := x.fetch i; let b := y.fetch i
  ((a.1,b.1),a.2+b.2+2)

def scanDot {m : ℕ} (x y : TapeRow m) : Fraction×ℕ :=
  let v := gather (paired x y) (List.finRange m)
  let t := evalPairs v.1
  (t.1,v.2+t.2+(m+1)*(m+2)+4)

open Finset
theorem scanDot_reads {m : ℕ} (x y : TapeRow m) :
    (scanDot x y).1.read=∑i,x.point i*y.point i := by
  change (evalPairs _).1.read=_
  rw [(pairs_read _).2,gather_rows,sumPairs_map _ _ (List.nodup_finRange _)]
  simp [paired,TapeRow.point]

theorem scanDot_valid {m : ℕ} (x y : TapeRow m) : (scanDot x y).1.valid := (pairs_read _).1

def dotCharge (m w : ℕ) := (1+m*(4*m+9))+(2+m*(2*qUnit w+6))+(m+1)*(m+2)+4

theorem scanDot_cost {m w : ℕ} (x y : TapeRow m) (hp : 1≤w)
    (dims : ∀i,(x.fetch i).1.width≤w ∧ (y.fetch i).1.width≤w)
    (part : ∀S : Finset (Fin m),Within w (∑i∈S,x.point i*y.point i)) :
    (scanDot x y).2≤dotCharge m w := by
  let f := paired x y; let l := List.finRange m
  have F (i : Fin m) : (f i).2≤4*m+6 := by
    change (x.fetch i).2+(y.fetch i).2+2≤_; have := fetch_work x i; have := fetch_work y i; omega
  have H := gather_cost f l (4*m+6) (fun i _ => F i)
  have C : PrefixCaps w ((gather f l).1) := by
    rw [gather_rows]
    apply subset_gives_caps _ _ (List.nodup_finRange _) w
    · exact fun i _ => dims i
    exact fun S _ => part S
  have A := (pairs_cost hp _ C).2
  rw [gather_rows,List.length_map,show l.length=m from List.length_finRange] at A
  rw [show l.length=m from List.length_finRange] at H
  change (gather f l).2+(evalPairs (gather f l).1).2+(m+1)*(m+2)+4≤_
  unfold dotCharge
  change (evalPairs (l.map (fun j => (f j).1))).2≤2+m*(2*qUnit w+6) at A
  rw [show 4*m+6+3=4*m+9 by omega] at H
  rw [gather_rows]; omega

def CertifiedTape (x : Fraction) := x.valid ∧ ∀w,Within w x.read → x.width≤w

theorem certified_pack (x : Fraction) : CertifiedTape (pack x).1 := by
  refine ⟨pack_valid x,?_⟩
  intro w h
  rw [pack_read] at h
  exact pack_fits x h.1 h.2

theorem certified_bits (q : ℚ) : CertifiedTape (bitsOf q) := by
  refine ⟨bitsOf_valid q,?_⟩
  intro w h; rw [bitsOf_read] at h; exact bitsOf_width h

theorem certified_plus (a b : Fraction) : CertifiedTape (addQ a b).1 := certified_pack _
theorem certified_product (a b : Fraction) : CertifiedTape (mulQ a b).1 := certified_pack _

#print axioms fetch_tabulate
#print axioms scanDot_reads
#print axioms scanDot_cost
end KiwiLean.R412.BitWork
