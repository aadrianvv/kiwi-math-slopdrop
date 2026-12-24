import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.LPQuantize

/-! Rounding a stored pivot direction to the fixed rank-one grid using
only tape multiplication, restoring division with sign-aware flooring,
and full gcd normalization. The small (polynomial) grid denominator
is emitted once by a separately metered counter; it is not an LP oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale

def emitSmall : ℕ → Word×ℕ
  | 0 => ([],1)
  | j+1 => let t := emitSmall j; let z := plus t.1 [true]
           (z.1,t.2+z.2+3)

theorem emitSmall_number (j : ℕ) : value (emitSmall j).1=j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [emitSmall,plus_value,ih]; rfl

theorem emitSmall_work (j : ℕ) :
    (emitSmall j).1.length≤j+1 ∧ (emitSmall j).2≤32*(j+2)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    let p := emitSmall j
    have H := plus_size p.1 [true]
    change (plus p.1 [true]).1.length=max p.1.length 1+1 ∧ (plus p.1 [true]).2≤25*(p.1.length+1+1) at H
    change p.1.length≤j+1 ∧ p.2≤32*(j+2)^2 at ih
    change (plus p.1 [true]).1.length≤j+1+1 ∧ p.2+(plus p.1 [true]).2+3≤_
    constructor
    · rw [H.1]; omega
    nlinarith [H.2,ih.1,ih.2]

def roundOne (r : Word) (x : Fraction) :=
  let t := mulQ (integral r) x
  let z := floorQ t.1
  let p := pack ⟨z.1,r⟩
  (p.1,t.2+z.2+p.2+4)

theorem roundOne_read (r : Word) (x : Fraction) :
    (roundOne r x).1.read=(⌊(value r:ℚ)*x.read⌋:ℚ)/(value r:ℚ) := by
  change (pack _).1.read=_
  rw [pack_read]
  change mkRat (floorQ (mulQ (integral r) x).1).1.read (value r)=_
  rw [floorQ_read (mulQ_valid ..),mulQ_read,integral_read,Rat.mkRat_eq_div]

def roundBudget (w : ℕ) := qUnit w+200*(3*w+3)^2+(500*(3*w+5)^3+3)+4

theorem roundOne_work {w : ℕ} (hw : 1≤w) (r : Word) (x : Fraction)
    (rr : r.length≤w) (xx : x.width≤w) : (roundOne r x).2≤roundBudget w := by
  let t := mulQ (integral r) x
  let z := floorQ t.1
  let h : Fraction := ⟨z.1,r⟩
  have rw' : (integral r).width≤w := max_le rr hw
  have T : t.2≤qUnit w := mulQ_work _ _ rw' xx
  have TL : t.1.width≤3*w+1 := raw_prod_width rw' xx
  have Z := floorQ_limits t.1 TL
  have H : h.width≤3*w+3 := max_le Z.1 (by change r.length≤_; omega)
  have P := (pack_work h).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show h.width+2≤3*w+5 by omega) _)) 3)
  change t.2+z.2+(pack h).2+4≤_
  unfold roundBudget
  have zc : z.2≤200*(3*w+3)^2 := Z.2
  omega

variable {m : ℕ}

def roundStored (r : Word) (x : TapeRow m) := tabulate fun i =>
  let t := x.fetch i; let z := roundOne r t.1; (z.1,t.2+z.2+2)

theorem roundStored_read (K : ℕ) (r : Word) (hr : value r=grid m K) (x : TapeRow m) :
    (roundStored r x).1.point=rounded K x.point := by
  funext i; unfold TapeRow.point roundStored; rw [fetch_tabulate,roundOne_read,hr]; rfl

theorem roundStored_ok (r : Word) (x : TapeRow m) : (roundStored r x).1.ok := by
  intro i; unfold roundStored; rw [fetch_tabulate]; exact certified_pack _

theorem roundStored_work (r : Word) (x : TapeRow m) (w : ℕ) (hw : 1≤w)
    (rr : r.length≤w) (xx : ∀j,(x.fetch j).1.width≤w) :
    (roundStored r x).2≤1+m*(2*m+roundBudget w+7)+(m+1)*(m+2)+3 := by
  apply tabulate_work _ (2*m+roundBudget w+4)
  intro j
  change (x.fetch j).2+(roundOne r _).2+2≤_
  have X := fetch_work x j
  have Q := roundOne_work hw r _ rr (xx j)
  omega

#print axioms emitSmall_work
#print axioms roundStored_read
#print axioms roundStored_work
end KiwiLean.R412.BitWork
