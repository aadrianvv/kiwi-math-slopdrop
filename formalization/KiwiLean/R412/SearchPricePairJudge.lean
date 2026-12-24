import KiwiLean.R412.SearchPriceGridCost
import KiwiLean.R412.SearchBFSTableWork

/-! All ordered source pairs, on the actual graph table and candidate
target tolls. Maximal slopes are selected by two integer products without
performing a single rational division. The zero denominator convention
agrees with Lean's total division. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Frame.Stored

structure Ratio where
  top : ℕ
  bot : ℕ

def ratio (a b : ℕ) : Ratio := if b=0 then ⟨0,1⟩ else ⟨a,b⟩
def Ratio.val (p : Ratio) : ℚ := (p.top:ℚ)/p.bot

theorem denom_pos (a b : ℕ) : 0<(ratio a b).bot := by unfold ratio; split <;> dsimp only <;> omega
theorem ratio_val (a b : ℕ) : (ratio a b).val=(a:ℚ)/b := by by_cases h : b=0 <;> simp [ratio,Ratio.val,h]

def maximum (a b : Ratio) := if a.top*b.bot≤b.top*a.bot then b else a

theorem maximum_branch (a b : Ratio) : maximum a b=a ∨ maximum a b=b := by unfold maximum; split <;> simp

theorem maximum_val {a b : Ratio} (ha : 0<a.bot) (hb : 0<b.bot) :
    (maximum a b).val=max a.val b.val := by
  have E : a.val≤b.val ↔ a.top*b.bot≤b.top*a.bot := by
    rw [Ratio.val,Ratio.val,div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
    norm_cast
  unfold maximum; split
  next h => exact (max_eq_right (E.mpr h)).symm
  next h => exact (max_eq_left (le_of_not_ge (h ∘ E.mp))).symm

structure Rated where
  pass : Bool
  high : Ratio

variable {V X F : Type} [DecidableEq V] [DecidableEq X]

def rate (src : V→V→ℕ×ℕ) (dst : X→X→ℕ×ℕ) (f : V→X) : List (V×V) → Rated×ℕ
  | [] => (⟨true,⟨0,1⟩⟩,2)
  | (x,y)::l =>
    let t := rate src dst f l
    let a := src y x
    let b := dst (f x) (f y)
    let p := ratio b.1 a.1
    let test := decide ((f x=f y → x=y) ∧ a.1≤b.1)
    (⟨test && t.1.pass,maximum p t.1.high⟩,t.2+a.2+b.2+20)

theorem rate_positive (src : V→V→ℕ×ℕ) (dst : X→X→ℕ×ℕ) (f : V→X) (l : List (V×V)) :
    0<(rate src dst f l).1.high.bot := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons u l ih =>
    rcases u with ⟨x,y⟩
    change 0<(maximum _ _).bot
    rcases maximum_branch (ratio _ _) (rate src dst f l).1.high with h|h <;> rw [h]
    · exact denom_pos _ _
    exact ih

theorem rate_pass (src : V→V→ℕ×ℕ) (dst : X→X→ℕ×ℕ) (f : V→X) (l : List (V×V)) :
    (rate src dst f l).1.pass=true ↔
      ∀ p∈l,(f p.1=f p.2 → p.1=p.2) ∧ (src p.2 p.1).1≤(dst (f p.1) (f p.2)).1 := by
  induction l with
  | nil => simp [rate]
  | cons p l ih => rcases p with ⟨x,y⟩; simpa only [rate,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons] using and_congr_right (fun _ => ih)

theorem rate_le (src : V→V→ℕ×ℕ) (dst : X→X→ℕ×ℕ) (f : V→X) (l : List (V×V)) (q : ℚ) :
    (rate src dst f l).1.high.val≤q ↔
      0≤q ∧ ∀p∈l, ((dst (f p.1) (f p.2)).1:ℚ)/(src p.2 p.1).1≤q := by
  induction l with
  | nil => simp [rate,Ratio.val]
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    change (maximum _ _).val≤q ↔ _
    rw [maximum_val (denom_pos ..) (rate_positive ..),max_le_iff,ratio_val,ih,List.forall_mem_cons]
    tauto

theorem rate_cost (src : V→V→ℕ×ℕ) (dst : X→X→ℕ×ℕ) (f : V→X) (l : List (V×V)) (A B : ℕ)
    (ha : ∀u v,(src u v).2≤A) (hb : ∀u v,(dst u v).2≤B) :
    (rate src dst f l).2≤2+l.length*(A+B+20) := by
  induction l with
  | nil => simp [rate]
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    change (rate src dst f l).2+(src y x).2+(dst (f x) (f y)).2+20≤2+(l.length+1)*(A+B+20)
    rw [Nat.succ_mul]; have := ha y x; have := hb (f x) (f y); omega

variable [Fintype F] [Fintype X] [Fintype V] (Z : Frame X F)
open Stretch.Cone.Run Diagram.Search

def judgePairs (g : Adj V) (f : V→X) (sf : List F) (vx : List X) (vv : List V) (N : ℕ) :=
  rate (BFSWork.distance g vv) (priceCell (arcs Z sf) vx N (Fintype.card X)) f (vv ×ˢ vv)

theorem judge_exact (g : Adj V) (f : V→X) (sf : List F) (vx : List X) (vv : List V) (N : ℕ)
    (hf : ∀e,e∈sf) (hx : ∀u,u∈vx) (hv : ∀u,u∈vv) (fees : Z.Fees N) :
    let t := (judgePairs Z g f sf vx vv N).1
    (t.pass=Z.dominates g f) ∧ t.high.val=Z.measure g f := by
  let ab := BFSWork.distance g vv
  let tar := priceCell (arcs Z sf) vx N (Fintype.card X)
  have DA (x y) : (ab x y).1=rank g x y := BFSWork.distance_value g vv hv x y
  have DB (x y) : (tar x y).1=Z.price x y := price_reads Z _ vx hx (arcs_iff Z sf hf) N fees x y
  let l := vv ×ˢ vv
  have all (p : V×V) : p∈l := List.mem_product.mpr ⟨hv _,hv _⟩
  let t := (rate ab tar f l).1
  change t.pass=Z.dominates g f ∧ t.high.val=Z.measure g f
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [rate_pass,Frame.dominates,decide_eq_true_eq]
    constructor
    · intro H; exact ⟨fun x y => (H (x,y) (all _)).1,fun x y => DA y x ▸ DB (f x) (f y) ▸ (H (x,y) (all _)).2⟩
    rintro ⟨hi,hl⟩ ⟨x,y⟩ _; exact ⟨hi _ _,by rw [DA,DB]; exact hl x y⟩
  · have M (q : ℚ) : Z.measure g f≤q ↔ 0≤q ∧ ∀p : V×V,(Z.price (f p.1) (f p.2):ℚ)/rank g p.2 p.1≤q := by
      rw [Frame.measure,Finset.max'_le_iff]
      simp [Frame.slopes]
      intro _
      exact ⟨fun h x y=>h _ x y rfl,fun h a x y e=>e ▸ h x y⟩
    have T (q : ℚ) : t.high.val≤q ↔ Z.measure g f≤q := by
      rw [M,rate_le]
      simp only [all,forall_const,DA,DB]
    exact le_antisymm ((T _).mpr le_rfl) ((T _).mp le_rfl)

#print axioms judge_exact
#print axioms rate_cost
end KiwiLean.R412.Routing.Frame.Stored
