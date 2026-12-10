import KiwiLean.Wave5_6
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! The two windows of the general Wave 5.6 construction have length p+h,
with 3 ≤ h ≤ p. Two explicit increasing rank maps realize their shared order
on a period of length 2p+h−1. The last theorem counts permutations with the
fixed list of overlapping marks, allowing additional unmarked occurrences. -/

namespace KiwiLean.Wave5_6.Family
def value (p h i : ℕ) :=
  if i = 0 then 2 else if i < p then p+h-i else if i=p then 1 else if i=p+1 then p+h else p+h+2-i

def leftRank (p x : ℕ) := if x ≤ 2 then x+1 else x+p-2
def rightRank (p h x : ℕ) := if x < p+h-1 then x else x+p-1

def period (p h : ℕ) := 2*p+h-1

def symbol (p h t : ℕ) :=
  let r := t % period p h
  if r < p+h then leftRank p (value p h r) else rightRank p h (value p h (r-p))

def occurs (p h : ℕ) (f : ℕ → ℕ) (s : ℕ) :=
  ∀ i j : Fin (p+h), f (s+i.val) < f (s+j.val) ↔ value p h i < value p h j

def compatible (p h d : ℕ) := ∀ i j : Fin (p+h-d),
  value p h (d+i.val) < value p h (d+j.val) ↔ value p h i < value p h j

private theorem left_strict {p : ℕ} (hp : 3 ≤ p) : StrictMono (leftRank p) := by
  intro i j hij; unfold leftRank; split <;> split <;> omega
private theorem right_strict {p h : ℕ} (hp : 3 ≤ p) : StrictMono (rightRank p h) := by
  intro i j hij; unfold rightRank; split <;> split <;> omega

theorem sigma_perm {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) :
    ∃ σ : Equiv.Perm (Fin (p+h)), ∀ i, (σ i).val+1 = value p h i := by
  have bounds (i : Fin (p+h)) : 0 < value p h i ∧ value p h i ≤ p+h := by
    have := i.isLt; unfold value; split_ifs <;> omega
  let f (i : Fin (p+h)) : Fin (p+h) := ⟨value p h i - 1,by have := bounds i; omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have := congrArg Fin.val he
    change value p h i - 1 = value p h j - 1 at this
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    unfold value at this; split_ifs at this <;> omega
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj),fun i => by
    change value p h i - 1 + 1 = value p h i; have := bounds i; omega⟩

private theorem shared {p h i : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hi : i < h) :
    leftRank p (value p h (p+i)) = rightRank p h (value p h i) := by
  unfold value; split_ifs <;> unfold leftRank rightRank <;> split_ifs <;> omega

theorem shifts {p h d : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hd : 0 < d) (hd' : d < p+h) :
    compatible p h d ↔ d=p ∨ d=p+h-1 := by
  constructor
  · intro hc
    by_cases last : d=p+h-1
    · exact Or.inr last
    have comp := hc ⟨0,by omega⟩ ⟨1,by omega⟩
    change (value p h (d+0) < value p h (d+1)) ↔ value p h 0 < value p h 1 at comp
    have start : value p h 0 < value p h 1 := by simp [value,show 1 < p by omega]; omega
    have ascent := comp.mpr start
    left; unfold value at ascent; split_ifs at ascent <;> omega
  · rintro (hdp|hdp) i j <;> subst d
    · have a := shared hh hp (i := i.val) (by have := i.isLt; omega)
      have b := shared hh hp (i := j.val) (by have := j.isLt; omega)
      rw [← (left_strict (by omega : 3 ≤ p)).lt_iff_lt (a := value p h (p+i.val)),a,b,
        (right_strict (h := h) (by omega : 3 ≤ p)).lt_iff_lt]
    · have he : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      simp [he]

private theorem symbols0 {p h : ℕ} (_hh : 3 ≤ h) (hp : h ≤ p) (i : Fin (p+h)) :
    symbol p h i = leftRank p (value p h i) := by
  have hi := i.isLt
  simp [symbol,Nat.mod_eq_of_lt (by unfold period; omega : i.val < period p h),hi]
private theorem symbolsP {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (i : Fin (p+h)) :
    symbol p h (p+i.val) = rightRank p h (value p h i) := by
  have hi := i.isLt
  by_cases last : i.val=p+h-1
  · have eq : p+i.val = period p h := by unfold period; omega
    rw [eq]; simp only [symbol,Nat.mod_self]
    rw [ite_eq_left (by omega)]
    unfold value; split_ifs <;> unfold leftRank rightRank <;> split_ifs <;> omega
  · rw [symbol,Nat.mod_eq_of_lt (by unfold period; omega)]
    by_cases small : i.val < h
    · rw [ite_eq_left (by omega)]; exact shared hh hp small
    · rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem windows {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (j : ℕ) :
    occurs p h (symbol p h) (period p h*j) ∧ occurs p h (symbol p h) (period p h*j+p) := by
  have rep (r) : symbol p h (period p h*j+r) = symbol p h r := by
    simp [symbol,Nat.add_mod]
  constructor <;> intro i k
  · rw [rep,rep,symbols0 hh hp,symbols0 hh hp]; exact (left_strict (by omega)).lt_iff_lt
  · rw [Nat.add_assoc,Nat.add_assoc,rep,rep,symbolsP hh hp,symbolsP hh hp]
    exact (right_strict (by omega)).lt_iff_lt

/-- Along a cluster, the endpoint determines the parity of the number of gaps. -/
theorem gap_parity {p h d : ℕ} (dp : p % (2*d) = d) (dq : (p+h-1) % (2*d) = d)
    (gaps : List ℕ) (hg : ∀ g ∈ gaps, g=p ∨ g=p+h-1) :
    ∃ t, gaps.sum = d*t ∧ t%2 = gaps.length%2 := by
  induction gaps with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons g gs ih =>
    obtain ⟨t,he,ht⟩ := ih (fun x hx => hg x (by simp [hx]))
    have modg : g%(2*d)=d := by rcases hg g (by simp) with rfl|rfl <;> assumption
    let a := g/(2*d)
    have decomp : g = d*(2*a+1) := by
      have hh := Nat.mod_add_div g (2*d)
      rw [modg] at hh
      simpa [a,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using hh.symm
    refine ⟨2*a+1+t,?_,?_⟩
    · simp [he,decomp,Nat.mul_add]
    · simp only [List.length_cons]; omega

theorem permitted_shift {p h s d : ℕ} (hh : 3 ≤ h) (hp : h ≤ p)
    (hd : 0 < d) (hd' : d < p+h) (f : ℕ → ℕ)
    (a : occurs p h f s) (b : occurs p h f (s+d)) : d=p ∨ d=p+h-1 := by
  apply (shifts hh hp hd hd').mp
  intro i j
  have hi := i.isLt; have hj := j.isLt
  have first := a ⟨d+i.val,by omega⟩ ⟨d+j.val,by omega⟩
  have second := b ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  simpa only [Nat.add_assoc] using first.symm.trans (by simpa only [Nat.add_assoc] using second)

theorem symbol_bounds {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (t : ℕ) :
    1 ≤ symbol p h t ∧ symbol p h t ≤ period p h := by
  have pos : 0 < period p h := by unfold period; omega
  have bound := Nat.mod_lt t pos
  generalize he : t % period p h = r at bound
  unfold symbol
  rw [he]
  unfold period at bound ⊢
  dsimp only
  split_ifs <;> unfold value <;> split_ifs <;> first
    | unfold leftRank; split_ifs <;> omega
    | unfold rightRank; split_ifs <;> omega

theorem length_parameters (d b : ℕ) (hd : 0 < d) :
    let p := d*(2*b+3)
    let h := 2*d+1
    3 ≤ h ∧ h ≤ p ∧ p+h = d*(2*b+5)+1 ∧
      p%(2*d)=d ∧ (p+h-1)%(2*d)=d := by
  dsimp only
  have h₁ : d*(2*b+3) = d + (2*d)*(b+1) := by ring
  have h₂ : d*(2*b+3)+(2*d+1)-1 = d + (2*d)*(b+2) := by rw [← Nat.add_assoc,Nat.add_sub_cancel]; ring
  refine ⟨by omega,by rw [Nat.mul_add]; omega,by rw [Nat.mul_add,Nat.mul_add]; omega,?_,?_⟩
  · rw [h₁,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  · rw [h₂,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

#print axioms permitted_shift
#print axioms symbol_bounds
#print axioms length_parameters
#print axioms sigma_perm
#print axioms shifts
#print axioms windows
#print axioms gap_parity

def mark (p h i : ℕ) := period p h * (i/2) + if i%2=0 then 0 else p

def markList (p h l : ℕ) := (List.range (2*l)).map (mark p h)

private theorem nextMark {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (i : ℕ) :
    mark p h i < mark p h (i+1) ∧ mark p h (i+1) < mark p h i + (p+h) := by
  by_cases even : i%2=0
  · have hj : (i+1)/2 = i/2 := by omega
    have hj' : (i+1)%2 ≠ 0 := by omega
    simp [mark,hj,hj',even]; omega
  · have hj : (i+1)/2 = i/2+1 := by omega
    have hj' : (i+1)%2=0 := by omega
    simp only [mark,hj,hj',even,ite_true,ite_false,Nat.mul_add,Nat.mul_one,Nat.add_zero]
    unfold period; omega

private theorem lastMark {p h l : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hl : 0 < l) :
    mark p h (2*l-1)+(p+h) = period p h*l+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hj : (2*(r+1)-1)/2 = r := by omega
  have hj' : (2*(r+1)-1)%2 ≠ 0 := by omega
  simp only [mark,hj,hj',ite_false]
  rw [Nat.mul_succ]
  unfold period; omega

/-- The fixed list is strictly ordered, begins at zero, ends at the last
possible start, and successive windows overlap. -/
theorem markList_shape {p h l : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hl : 0 < l) :
    let s := markList p h l
    s.length = 2*l ∧ s.head? = some 0 ∧ s.getLast? = some (period p h*l+1-(p+h)) ∧
    s.Pairwise (· < ·) ∧ s.IsChain (fun i j => j < i+(p+h)) := by
  intro s
  have mono := strictMono_nat_of_lt_succ fun i => (nextMark hh hp i).1
  refine ⟨by simp [s,markList],?_,?_,List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => mono h)),?_⟩
  · have e : 2*l=(2*l-1)+1 := by omega
    unfold s markList
    nth_rw 1 [e]
    rw [List.range_succ_eq_map]
    simp [mark]
  · have e : 2*l=(2*l-1)+1 := by omega
    unfold s markList
    nth_rw 1 [e]
    simp [List.range_succ,List.map_append,show mark p h (2*l-1) = period p h*l+1-(p+h) by have := lastMark hh hp hl; omega]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simpa [s,markList] using (nextMark hh hp i).2

private def color {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (i : ℕ) : Fin (period p h) :=
  ⟨symbol p h i - 1,by have := symbol_bounds hh hp i; omega⟩

private theorem lift_window {p h n s : ℕ} (hh : 3 ≤ h) (hp : h ≤ p)
    (w : Perm n) (hw : respects (fun i => color hh hp i.val) w)
    (hs : s+(p+h) ≤ n) (hit : occurs p h (symbol p h) s) :
    occurs p h (permSeq w) s := by
  have step (i j : Fin (p+h)) (hij : value p h i < value p h j) :
      permSeq w (s+i.val) < permSeq w (s+j.val) := by
    have a : s+i.val < n := by omega
    have b : s+j.val < n := by omega
    have lt := (hit i j).mpr hij
    have c : color hh hp (s+i.val) < color hh hp (s+j.val) := by
      change symbol p h (s+i.val)-1 < symbol p h (s+j.val)-1
      have := symbol_bounds hh hp (s+i.val); omega
    exact (by simpa [permSeq,a,b] using hw ⟨_,a⟩ ⟨_,b⟩ c)
  obtain ⟨σ,hσ⟩ := sigma_perm hh hp
  intro i j
  refine ⟨fun lt => ?_,step i j⟩
  rcases lt_trichotomy (value p h i) (value p h j) with a|a|a
  · exact a
  · have eq : σ i = σ j := Fin.ext (by have := hσ i; have := hσ j; omega)
    exact (lt.ne (congrArg (fun u : Fin (p+h) => permSeq w (s+u.val)) (σ.injective eq))).elim
  · exact (lt.asymm (step j i a)).elim

/-- Fixed, bounded windows; further unmarked occurrences are allowed. -/
def realizesMarks {p h l : ℕ} (w : Perm (period p h*l+1)) : Prop :=
  ∀ s ∈ markList p h l, s+(p+h) ≤ period p h*l+1 ∧ occurs p h (permSeq w) s

theorem respecting_realizes {p h l : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hl : 0 < l)
    (w : Perm (period p h*l+1)) (hw : respects (fun i => color hh hp i.val) w) :
    realizesMarks w := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  have bound := List.mem_range.mp hi
  have mono := strictMono_nat_of_lt_succ fun j => (nextMark hh hp j).1
  have limit := mono.monotone (show i ≤ 2*l-1 by omega)
  have last := lastMark hh hp hl
  have valid : mark p h i + (p+h) ≤ period p h*l+1 := by omega
  refine ⟨valid,lift_window hh hp w hw valid ?_⟩
  obtain ⟨a,b⟩ := windows hh hp (i/2)
  by_cases parity : i%2=0
  · simpa [mark,parity] using a
  · simpa [mark,parity] using b

/-- Lower bound for permutations with this particular full list of marks,
at every length period*l+1. -/
theorem fixed_marks_lower {p h l : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) (hl : 0 < l) :
    let n := period p h*l+1
    n.factorial ≤ (period p h)^n * Nat.card {w : Perm n // realizesMarks (p := p) (h := h) (l := l) w} := by
  classical
  intro n
  let c (i : Fin n) := color hh hp i.val
  refine (count_respecting c).trans (Nat.mul_le_mul_left _ ?_)
  let f (x : {w : Perm n // respects c w}) : {w : Perm n // realizesMarks (p := p) (h := h) (l := l) w} :=
    ⟨x.val,respecting_realizes hh hp hl x.val x.property⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f fun x y he => Subtype.ext (congrArg (fun u : {w : Perm n // realizesMarks (p := p) (h := h) (l := l) w} => u.val) he)

#print axioms markList_shape
#print axioms respecting_realizes
#print axioms fixed_marks_lower

/-- The order on the specified windows agrees with the actual permutation σ.
This interface uses only the pattern permutation, starts and ambient length. -/
def markedWindows {m n : ℕ} (σ : Perm m) (starts : List ℕ) (w : Perm n) : Prop :=
  ∀ s ∈ starts, s+m ≤ n ∧ ∀ i j : Fin m,
    permSeq w (s+i.val) < permSeq w (s+j.val) ↔ σ i < σ j

/-- One pattern permutation works for all positive numbers of periods. -/
theorem family_marked_cluster_lower {p h : ℕ} (hh : 3 ≤ h) (hp : h ≤ p) :
    ∃ σ : Perm (p+h), (∀ i, (σ i).val+1 = value p h i) ∧ ∀ l, 0 < l →
      let n := period p h*l+1
      n.factorial ≤ (period p h)^n * Nat.card {w : Perm n // markedWindows σ (markList p h l) w} := by
  obtain ⟨σ,hσ⟩ := sigma_perm hh hp
  refine ⟨σ,hσ,fun l hl => ?_⟩
  intro n
  have same (w : Perm n) : realizesMarks (p := p) (h := h) (l := l) w ↔
      markedWindows σ (markList p h l) w := by
    have comp (i j : Fin (p+h)) : value p h i < value p h j ↔ σ i < σ j := by
      rw [← hσ i,← hσ j]; exact Nat.succ_lt_succ_iff
    simp only [realizesMarks,markedWindows,occurs,comp,n]
  have equiv := Equiv.subtypeEquivRight same
  rw [← Nat.card_congr equiv]
  exact fixed_marks_lower hh hp hl

#print axioms family_marked_cluster_lower
end KiwiLean.Wave5_6.Family
