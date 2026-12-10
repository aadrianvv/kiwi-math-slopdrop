module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Wave 55.6: realization of every permitted integer sumset-intersection spectrum. -/
namespace KiwiLean.Wave55_6

def SumWith (A : ℕ → Prop) (k x : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = k ∧ l.sum = x ∧ ∀ y ∈ l, A y

def baseline (h : ℕ) (x : ℕ) : Prop := x ≤ 1 ∨ (h+2 ≤ x ∧ x ≤ 3*h+3)

theorem one_sum {A : ℕ → Prop} {x : ℕ} (h : A x) : SumWith A 1 x :=
  ⟨[x],rfl,by simp,by simpa using h⟩

theorem repeated_sum {A : ℕ → Prop} (t : ℕ) {x : ℕ} (hx : A x) : SumWith A t (t*x) :=
  ⟨List.replicate t x,by simp,by simp,by intro y hy; rwa [(List.eq_of_mem_replicate hy)]⟩

theorem add_sum {A : ℕ → Prop} {k l x y : ℕ}
    (hx : SumWith A k x) (hy : SumWith A l y) : SumWith A (k+l) (x+y) := by
  obtain ⟨p,hp₁,hp₂,hp₃⟩ := hx
  obtain ⟨q,hq₁,hq₂,hq₃⟩ := hy
  exact ⟨p++q,by simp [hp₁,hq₁],by simp [hp₂,hq₂],
    fun y hm => (List.mem_append.mp hm).elim (hp₃ y) (hq₃ y)⟩

theorem pad {A : ℕ → Prop} {k l x : ℕ} (h₀ : A 0)
    (h : SumWith A k x) (hkl : k ≤ l) : SumWith A l x := by
  simpa only [Nat.mul_zero,add_zero,Nat.add_sub_of_le hkl] using
    add_sum h (repeated_sum (l-k) h₀)

theorem sum_le_length {l : List ℕ} (h : ∀ x ∈ l, x ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem le_sum_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have h := ih hx
      simp only [List.sum_cons]
      omega

/-- The order-h hole in the baseline. -/
theorem baseline_hole (h : ℕ) : ¬ SumWith (baseline h) h (h+1) := by
  rintro ⟨l,hl,hs,hb⟩
  have hsmall (x : ℕ) (hx : x ∈ l) : x ≤ 1 := by
    rcases hb x hx with h₁ | ⟨h₂,_⟩
    · exact h₁
    · have hle := le_sum_of_mem hx
      omega
  have hle := sum_le_length hsmall
  omega

/-- One complete packet plus any baseline entry can be absorbed at order h+1. -/
theorem baseline_absorb_one {h x : ℕ} (hh : 2 ≤ h) (hx : baseline h x) :
    SumWith (baseline h) (h+1) (h+1+x) := by
  have h₀ : baseline h 0 := Or.inl (by omega)
  rcases hx with hx | ⟨hl,hu⟩
  · have cases : x=0 ∨ x=1 := by omega
    rcases cases with rfl | rfl
    · simpa using repeated_sum (h+1) (show baseline h 1 from Or.inl le_rfl)
    · apply pad h₀ _ (by omega : 1 ≤ h+1)
      exact one_sum (Or.inr ⟨by omega,by omega⟩)
  · by_cases hi : h+1+x ≤ 3*h+3
    · apply pad h₀ _ (by omega : 1 ≤ h+1)
      exact one_sum (Or.inr ⟨by omega,hi⟩)
    · have h₁ : baseline h (h+2) := Or.inr ⟨le_rfl,by omega⟩
      have h₂ : baseline h (x-1) := Or.inr ⟨by omega,by omega⟩
      have eq : h+2+(x-1) = h+1+x := by omega
      exact pad h₀ (eq ▸ add_sum (one_sum h₁) (one_sum h₂)) (by omega)

theorem baseline_absorb_repeated {h t : ℕ} (hh : 2 ≤ h) (ht : 2 ≤ t) :
    SumWith (baseline h) t (t*(h+1)) := by
  have h₀ : baseline h 0 := Or.inl (by omega)
  have mk2 : SumWith (baseline h) 2 (2*(h+1)) :=
    pad h₀ (one_sum (Or.inr ⟨by omega,by omega⟩)) (by omega)
  have mk3 : SumWith (baseline h) 3 (3*(h+1)) :=
    pad h₀ (one_sum (Or.inr ⟨by omega,by omega⟩)) (by omega)
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases eq_or_ne t 2 with rfl | h₂
    · exact mk2
    rcases eq_or_ne t 3 with rfl | h₃
    · exact mk3
    have hu := ih (t-2) (by omega) (by omega)
    have sum := add_sum hu mk2
    simpa [← Nat.add_mul, Nat.sub_add_cancel ht] using sum

open Finset

/-- Rapidly growing place values. Index zero corresponds to index one of
the written packet, so domination grows with the index plus one. -/
noncomputable def place (C : ℕ → ℕ) (i : ℕ) : ℕ :=
  1 + 2*(i+1) * (∑ j : Fin i, C j.val * place C j.val)
termination_by i
decreasing_by exact j.isLt

theorem place_positive (C : ℕ → ℕ) (i : ℕ) : 0 < place C i := by
  rw [place.eq_1]
  omega

theorem place_ge_index (C : ℕ → ℕ) (hc : ∀ i, 1 ≤ C i) (i : ℕ) :
    i+1 ≤ place C i := by
  cases i with
  | zero => exact place_positive C 0
  | succ i =>
    have hp : 1 ≤ C i * place C i := Nat.mul_pos (hc i) (place_positive C i)
    have hsum : 1 ≤ ∑ j : Fin (i+1), C j.val * place C j.val :=
      hp.trans (Finset.single_le_sum (f := fun j : Fin (i+1) => C j.val * place C j.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i,by omega⟩))
    rw [place.eq_1]
    have hm := Nat.mul_le_mul_left (2*(i+1+1)) hsum
    omega

/-- Domination by the last digit, uniformly in the sign of that digit. -/
theorem late_digit_dominates (C : ℕ → ℕ) {m k : ℕ} (hm : k ≤ m+1)
    (v : ℕ → ℤ) (hv : ∀ i < m, |v i| ≤ (2*k : ℕ)*(C i : ℤ))
    (hnz : v m ≠ 0) :
    |∑ i : Fin m, v i.val * (place C i.val : ℤ)| <
      |v m * (place C m : ℤ)| := by
  have hC (i : Fin m) : 0 ≤ (place C i.val : ℤ) := Int.natCast_nonneg _
  have hp : 1 ≤ |v m| := by
    have hu := abs_pos.mpr hnz
    omega
  have hl : |∑ i : Fin m, v i.val * (place C i.val : ℤ)| ≤
      (2*k : ℕ) * ∑ i : Fin m, (C i.val : ℤ) * (place C i.val : ℤ) := by
    calc
      _ ≤ ∑ i : Fin m, |v i.val * (place C i.val : ℤ)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, (2*k : ℕ) * ((C i.val : ℤ) * (place C i.val : ℤ)) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hC i), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hv i.val i.isLt) (hC i)
      _ = _ := by rw [mul_sum]
  have hr : (place C m : ℤ) ≤ |v m * (place C m : ℤ)| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    simpa using mul_le_mul_of_nonneg_right hp (Int.natCast_nonneg (place C m))
  have hs : (2*k : ℕ) * ∑ i : Fin m, (C i.val : ℤ)*(place C i.val : ℤ) < (place C m : ℤ) := by
    rw [place.eq_1]
    exact_mod_cast (show (2*k) * (∑ i : Fin m, C i.val * place C i.val) <
        1 + 2*(m+1)*(∑ i : Fin m, C i.val * place C i.val) by
      have hh := Nat.mul_le_mul_right (∑ i : Fin m, C i.val * place C i.val)
        (Nat.mul_le_mul_left 2 hm)
      omega)
  exact (hl.trans_lt hs).trans_le hr

noncomputable def encode (C : ℕ → ℕ) : (ℕ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun x => x * (place C i : ℤ)
      map_zero' := by simp
      map_add' := by intro x y; ring }

theorem encode_split (C : ℕ → ℕ) (v : ℕ →₀ ℤ) (m : ℕ)
    (h : v.support ⊆ Finset.range (m+1)) :
    encode C v = (∑ i : Fin m, v i.val * (place C i.val : ℤ)) +
      v m * (place C m : ℤ) := by
  rw [encode, Finsupp.liftAddHom_apply]
  change v.sum (fun i a => a * (place C i : ℤ)) = _
  rw [Finsupp.sum_of_support_subset v h (fun i (a : ℤ) => a * (place C i : ℤ)) (fun _ _ => zero_mul _),
    Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun i => v i * (place C i : ℤ)) m]

/-- At fixed order k, equal codes can only disagree in early coordinates. -/
theorem encode_late_agreement (C : ℕ → ℕ) (k : ℕ) {u v : ℕ →₀ ℤ}
    (hu : ∀ i, |u i| ≤ (k : ℤ)*(C i : ℤ))
    (hv : ∀ i, |v i| ≤ (k : ℤ)*(C i : ℤ))
    (he : encode C u = encode C v) :
    ∀ i, k ≤ i+1 → u i = v i := by
  intro i hi
  by_contra hn
  let w := u-v
  have hnz : w i ≠ 0 := by
    change u i - v i ≠ 0
    exact sub_ne_zero.mpr hn
  have hm : w.support.Nonempty := ⟨i,Finsupp.mem_support_iff.mpr hnz⟩
  let m := w.support.max' hm
  have htop : w m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hsupport : w.support ⊆ Finset.range (m+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hj))
  have hki : k ≤ m+1 := hi.trans (Nat.succ_le_succ (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hnz)))
  have hb (j : ℕ) (_ : j < m) : |w j| ≤ (2*k : ℕ)*(C j : ℤ) := by
    change |u j-v j| ≤ _
    have ht := (abs_sub (u j) (v j)).trans (add_le_add (hu j) (hv j))
    push_cast
    linarith
  have hd := late_digit_dominates C hki w hb htop
  have zero : encode C w = 0 := by simp [w,he]
  have eq := encode_split C w m hsupport
  rw [zero] at eq
  have opp : (∑ j : Fin m, w j.val * (place C j.val : ℤ)) =
      -(w m * (place C m : ℤ)) := by linarith
  rw [opp, abs_neg] at hd
  exact (lt_irrefl _ hd)

/-- The order bound and encoded integer give a uniform cutoff for the support,
even when the vector itself is not fixed. -/
theorem encode_support_cutoff (C : ℕ → ℕ) (hC : ∀ i, 1 ≤ C i) (k : ℕ) (y : ℤ)
    (v : ℕ →₀ ℤ) (hv : ∀ i, |v i| ≤ (k : ℤ)*(C i : ℤ)) (he : encode C v = y) :
    ∀ i, max k (2*y.natAbs) ≤ i → v i = 0 := by
  intro i hi
  by_contra hn
  have hm : v.support.Nonempty := ⟨i,Finsupp.mem_support_iff.mpr hn⟩
  let m := v.support.max' hm
  have htop : v m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hsupport : v.support ⊆ Finset.range (m+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hj))
  have hi' : i ≤ m := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn)
  have hkm : k ≤ m+1 := by omega
  let lo : ℤ := ∑ j : Fin m, v j.val * (place C j.val : ℤ)
  let rest : ℕ := ∑ j : Fin m, C j.val * place C j.val
  have hlo : |lo| ≤ (k : ℤ)*(rest : ℤ) := by
    dsimp [lo,rest]
    push_cast
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hv j.val) (Int.natCast_nonneg _)
  have pl : place C m = 1+2*(m+1)*rest := place.eq_1 C m
  have hpl : 2*|lo| < (place C m : ℤ) := by
    have hh := Nat.mul_le_mul_right rest (Nat.mul_le_mul_left 2 hkm)
    have hh' : 2*(k : ℤ)*(rest : ℤ) ≤ 2*((m : ℤ)+1)*(rest : ℤ) := by exact_mod_cast hh
    rw [pl]
    push_cast
    linarith
  have hlarge : 2*|y| < (place C m : ℤ) := by
    have hml : 2*y.natAbs < place C m := by
      have hh := place_ge_index C hC m
      omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hml
  have ht : (place C m : ℤ) ≤ |v m * (place C m : ℤ)| := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have hh : 1 ≤ |v m| := by
      have hp := abs_pos.mpr htop
      omega
    simpa using mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg (place C m))
  have hsplit := encode_split C v m hsupport
  rw [he] at hsplit
  change y = lo + v m * (place C m : ℤ) at hsplit
  have hlast : v m * (place C m : ℤ) = y-lo := by linarith
  rw [hlast] at ht
  have hh := ht.trans (abs_sub y lo)
  omega

/-- The escape packet needs only a single coordinate: h−1 repetitions of
the positive token cancel one negative token of size h−1. -/
inductive Token
  | base (value : ℕ)
  | pos (label : ℕ)
  | neg (label : ℕ)

noncomputable def Token.escape (h : ℕ) : Token → (ℕ →₀ ℤ)
  | .base _ => 0
  | .pos j => Finsupp.single j 1
  | .neg j => Finsupp.single j (1-(h : ℤ))

def Token.value (h : ℕ) : Token → ℕ
  | .base x => x
  | .pos _ => 0
  | .neg _ => h+1

def baselines : List Token → List ℕ
  | [] => []
  | .base x :: l => x :: baselines l
  | .pos _ :: l | .neg _ :: l => baselines l

def positives : List Token → ℕ
  | [] => 0
  | .pos _ :: l => positives l + 1
  | .base _ :: l | .neg _ :: l => positives l

def negatives : List Token → ℕ
  | [] => 0
  | .neg _ :: l => negatives l + 1
  | .base _ :: l | .pos _ :: l => negatives l

noncomputable def aggregate : (ℕ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem token_length (l : List Token) :
    l.length = (baselines l).length + positives l + negatives l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases v <;> simp only [baselines,positives,negatives,List.length_cons] <;> omega

theorem token_baseline_total (h : ℕ) (l : List Token) :
    (l.map (Token.value h)).sum = (baselines l).sum + negatives l * (h+1) := by
  induction l with
  | nil => simp [baselines,negatives]
  | cons v l ih =>
    cases v <;> simp only [Token.value,baselines,negatives,List.map_cons,List.sum_cons,ih]
      <;> ring

theorem aggregate_single (j : ℕ) (x : ℤ) :
    aggregate (Finsupp.single j x) = x := by
  simp [aggregate]

theorem token_escape_total (h : ℕ) (l : List Token) :
    aggregate ((l.map (Token.escape h)).sum) = (positives l : ℤ) - ((h : ℤ)-1)*negatives l := by
  induction l with
  | nil => simp [positives,negatives]
  | cons v l ih =>
    cases v <;> simp only [Token.escape,positives,negatives,List.map_cons,List.sum_cons,
      map_add,map_zero,ih,aggregate_single,
      Nat.cast_add,Nat.cast_one] <;> ring

/-- All baseline totals of a canceled local token list are realizable without
escape tokens outside its unique excluded order. -/
theorem canceled_token_absorption {h : ℕ} (hh : 2 ≤ h) (l : List Token)
    (hbase : ∀ b ∈ baselines l, baseline h b)
    (hc : (l.map (Token.escape h)).sum = 0)
    (hne : l.length ≠ h) :
    SumWith (baseline h) l.length (l.map (Token.value h)).sum := by
  have hc' := token_escape_total h l
  rw [hc,map_zero] at hc'
  let t := negatives l
  let B := baselines l
  have hl := token_length l
  have key : positives l = (h-1)*t := by
    have hh' : 1 ≤ h := by omega
    have eq : (positives l : ℤ) = ((h : ℤ)-1)*(t : ℤ) := by
      change 0 = (positives l : ℤ) - ((h : ℤ)-1)*(t : ℤ) at hc'
      linarith
    have hsub : (↑(h-1) : ℤ) = (h : ℤ)-1 := by exact_mod_cast (Nat.cast_sub hh' : (↑(h-1) : ℤ) = (h : ℤ) - ↑(1:ℕ))
    rw [← hsub] at eq
    exact_mod_cast eq
  have hlen : l.length = B.length+h*t := by
    change l.length = B.length+positives l+t at hl
    rw [hl,key,Nat.sub_mul]
    have hpt : t ≤ h*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ h by omega)
    simp only [one_mul]
    omega
  rw [token_baseline_total]
  change SumWith (baseline h) l.length (B.sum + t*(h+1))
  have hzero : baseline h 0 := Or.inl (by omega)
  rcases eq_or_ne t 0 with ht | ht
  · have eq : l.length = B.length := by simpa [ht] using hlen
    exact ⟨B,eq.symm,by simp [ht],hbase⟩
  rcases eq_or_ne t 1 with ht' | ht'
  · cases hB : B with
    | nil =>
      have eq : l.length = h := by simpa [hB,ht'] using hlen
      exact (hne eq).elim
    | cons b tail =>
      have hb : baseline h b := hbase b (by change b ∈ B; rw [hB]; simp)
      have htail : SumWith (baseline h) tail.length tail.sum :=
        ⟨tail,rfl,rfl,fun x hx => hbase x (by change x ∈ B; rw [hB]; simp [hx])⟩
      have total := add_sum (baseline_absorb_one hh hb) htail
      have count : h+1+tail.length = l.length := by simp [hB,ht'] at hlen; omega
      rw [count] at total
      simp only [List.sum_cons,ht',one_mul]
      convert total using 1
      omega
  · have hsmall : t ≤ h*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ h by omega)
    have hlen' : B.length+t ≤ l.length := by omega
    have Bsum : SumWith (baseline h) B.length B.sum := ⟨B,rfl,rfl,hbase⟩
    exact pad hzero (add_sum Bsum (baseline_absorb_repeated hh (by omega))) hlen'

/-- Use separate congruence classes for baseline, escape and neutral coordinates. -/
def baseIndex (h : ℕ) := 3*h
def escapeIndex (h j : ℕ) := 3*Nat.pair h j+1
def neutralIndex (j : ℕ) := 3*j+2

theorem baseIndex_injective : Function.Injective baseIndex := by
  intro h k he
  unfold baseIndex at he
  omega

theorem escapeIndex_eq_iff {h j k i : ℕ} : escapeIndex h j = escapeIndex k i ↔ h=k ∧ j=i := by
  unfold escapeIndex
  constructor
  · intro he
    exact Nat.pair_eq_pair.mp (by omega)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem neutralIndex_injective : Function.Injective neutralIndex := by
  intro h k he
  unfold neutralIndex at he
  omega

theorem base_ne_escape (h k j : ℕ) : baseIndex h ≠ escapeIndex k j := by
  unfold baseIndex escapeIndex
  omega

theorem base_ne_neutral (h j : ℕ) : baseIndex h ≠ neutralIndex j := by
  unfold baseIndex neutralIndex
  omega

theorem escape_ne_neutral (h j k : ℕ) : escapeIndex h j ≠ neutralIndex k := by
  unfold escapeIndex neutralIndex
  omega

theorem label_le_escape (h j : ℕ) : j ≤ escapeIndex h j := by
  have hh : j ≤ Nat.pair h j := by
    simpa using Nat.unpair_right_le (Nat.pair h j)
  unfold escapeIndex
  omega

theorem order_le_escape (h j : ℕ) : h ≤ escapeIndex h j := by
  have hh := Nat.left_le_pair h j
  unfold escapeIndex
  omega

/-- All indices and both signs in all stages fit this one digit cap. -/
def digitBound (i : ℕ) : ℕ := i+3

instance : Zero Token := ⟨.base 0⟩

noncomputable def piece (h : ℕ) (v : Token) : ℕ →₀ ℤ :=
  Finsupp.single (baseIndex h) (v.value h : ℤ) +
    match v with
    | .base _ => 0
    | .pos j => Finsupp.single (escapeIndex h j) 1
    | .neg j => Finsupp.single (escapeIndex h j) (1-(h : ℤ))

theorem piece_zero (h : ℕ) : piece h 0 = 0 := by
  change piece h (.base 0) = 0
  simp [piece,Token.value]

theorem piece_base (h k : ℕ) (v : Token) :
    piece h v (baseIndex k) = if k=h then (v.value h : ℤ) else 0 := by
  by_cases he : k=h
  · subst k
    cases v <;> simp [piece,Token.value,Ne.symm (base_ne_escape _ _ _)]
  · cases v <;> simp [piece,Token.value,he,baseIndex_injective.eq_iff,
      Ne.symm (base_ne_escape _ _ _)]

theorem piece_escape (h k j : ℕ) (v : Token) :
    piece h v (escapeIndex k j) = if k=h then v.escape h j else 0 := by
  by_cases he : k=h
  · subst k
    cases v <;> simp [piece,Token.escape,Finsupp.single_apply,base_ne_escape,escapeIndex_eq_iff]
  · cases v <;> simp [piece,base_ne_escape,escapeIndex_eq_iff,he]

theorem piece_neutral (h j : ℕ) (v : Token) : piece h v (neutralIndex j) = 0 := by
  cases v <;> simp [piece,base_ne_neutral,escape_ne_neutral]

noncomputable def neutralPiece : Option ℕ → ℕ →₀ ℤ
  | none => 0
  | some j => Finsupp.single (neutralIndex j) 1

/-- A state consists of finitely many local choices, plus a possible neutral
positive unit. The nonzero support is finite because every piece is finite. -/
noncomputable def digits (t : ℕ →₀ Token) (neutral : Option ℕ) : ℕ →₀ ℤ :=
  t.sum piece + neutralPiece neutral

theorem coord_cases (i : ℕ) :
    (∃ h, i = baseIndex h) ∨ (∃ h j, i = escapeIndex h j) ∨
      (∃ j, i = neutralIndex j) := by
  have he := Nat.mod_add_div i 3
  have hlt : i%3 < 3 := Nat.mod_lt _ (by decide)
  have hc : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases hc with h | h | h
  · exact Or.inl ⟨i/3, by unfold baseIndex; omega⟩
  · refine Or.inr (Or.inl ⟨(Nat.unpair (i/3)).1,(Nat.unpair (i/3)).2,?_⟩)
    rw [escapeIndex,Nat.pair_unpair]
    omega
  · exact Or.inr (Or.inr ⟨i/3,by unfold neutralIndex; omega⟩)

theorem digits_base (ts : ℕ →₀ Token) (n : Option ℕ) (k : ℕ) :
    digits ts n (baseIndex k) = ((ts k).value k : ℤ) := by
  have hz : neutralPiece n (baseIndex k) = 0 := by
    cases n <;> simp [neutralPiece,Ne.symm (base_ne_neutral _ _)]
  rw [digits,Finsupp.add_apply,Finsupp.sum_apply,hz,add_zero]
  unfold Finsupp.sum
  simp_rw [piece_base]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have eq : ts k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [eq]
    simp only
    rfl

theorem digits_escape (ts : ℕ →₀ Token) (n : Option ℕ) (k j : ℕ) :
    digits ts n (escapeIndex k j) = (ts k).escape k j := by
  have hz : neutralPiece n (escapeIndex k j) = 0 := by
    cases n <;> simp [neutralPiece,Ne.symm (escape_ne_neutral _ _ _)]
  rw [digits,Finsupp.add_apply,Finsupp.sum_apply,hz,add_zero]
  unfold Finsupp.sum
  simp_rw [piece_escape]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hk
    have eq : ts k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [eq]
    simp only
    rfl

theorem digits_neutral (ts : ℕ →₀ Token) (n : Option ℕ) (j : ℕ) :
    digits ts n (neutralIndex j) = if n = some j then 1 else 0 := by
  rw [digits,Finsupp.add_apply,Finsupp.sum_apply]
  unfold Finsupp.sum
  simp_rw [piece_neutral]
  simp only [sum_const_zero,zero_add]
  cases n
  · simp [neutralPiece]
  · simp [neutralPiece,Finsupp.single_apply,neutralIndex_injective.eq_iff]

def allowedToken (X : Set ℕ) (q h : ℕ) : Token → Prop
  | .base b => baseline h b ∧ (b ≠ 0 → 2 ≤ h ∧ h ∉ X)
  | .pos j | .neg j => 2 ≤ h ∧ h ∉ X ∧ q ≤ j

def allowedNeutral (q : ℕ) : Option ℕ → Prop
  | none => True
  | some j => q ≤ j

def stage (X : Set ℕ) (q : ℕ) : Set (ℕ →₀ ℤ) :=
  {v | ∃ (ts : ℕ →₀ Token) (n : Option ℕ), (∀ h, allowedToken X q h (ts h)) ∧
        allowedNeutral q n ∧ digits ts n = v}

def baselineChoice (X : Set ℕ) (ts : ℕ →₀ Token) : Prop :=
  ∀ h, ∃ b, ts h = .base b ∧ allowedToken X 0 h (.base b)

def baselineStage (X : Set ℕ) : Set (ℕ →₀ ℤ) :=
  {v | ∃ ts : ℕ →₀ Token, baselineChoice X ts ∧ digits ts none = v}

theorem stage_digitBound {X : Set ℕ} {q : ℕ} {v : ℕ →₀ ℤ} (hv : v ∈ stage X q) :
    ∀ i, |v i| ≤ (digitBound i : ℤ) := by
  obtain ⟨ts,n,hStage,_,rfl⟩ := hv
  intro i
  rcases coord_cases i with ⟨h,rfl⟩ | ⟨h,j,rfl⟩ | ⟨j,rfl⟩
  · rw [digits_base]
    have ht := hStage h
    cases t : ts h with
    | base b =>
      rw [t] at ht
      have hb : b ≤ 3*h+3 := by
        rcases ht.1 with h₁ | ⟨_,h₂⟩ <;> omega
      simp only [Token.value,digitBound,baseIndex,Int.abs_natCast]
      exact_mod_cast hb
    | pos l => simp [Token.value,digitBound]; omega
    | neg l =>
      simp only [Token.value,digitBound,baseIndex,Int.abs_natCast]
      exact_mod_cast (show h+1 ≤ 3*h+3 by omega)
  · rw [digits_escape]
    cases t : ts h with
    | base b => simp [Token.escape]
    | pos l =>
      by_cases hl : l=j <;> simp [Token.escape,hl,digitBound] <;> omega
    | neg l =>
      by_cases hl : l=j
      · subst l
        simp only [Token.escape,Finsupp.single_eq_same,digitBound,abs_le]
        have hle : (h : ℤ) ≤ escapeIndex h j := by exact_mod_cast order_le_escape h j
        push_cast
        omega
      · simp [Token.escape,hl,digitBound]; omega
  · rw [digits_neutral]
    split_ifs <;> simp [digitBound] <;> omega

theorem stage_antitone (X : Set ℕ) {q r : ℕ} (h : q ≤ r) : stage X r ⊆ stage X q := by
  rintro v ⟨ts,n,hTs,hN,rfl⟩
  refine ⟨ts,n,?_,?_,rfl⟩
  · intro j
    have hj := hTs j
    cases ht : ts j <;> rw [ht] at hj
    · exact hj
    · exact ⟨hj.1,hj.2.1,h.trans hj.2.2⟩
    · exact ⟨hj.1,hj.2.1,h.trans hj.2.2⟩
  · cases n
    · trivial
    · exact h.trans hN

theorem baseline_in_stage (X : Set ℕ) (q : ℕ) : baselineStage X ⊆ stage X q := by
  rintro v ⟨ts,hts,rfl⟩
  refine ⟨ts,none,?_,trivial,rfl⟩
  intro h
  obtain ⟨b,hb,hb'⟩ := hts h
  rw [hb]
  exact hb'

theorem stage_no_late_escape {X : Set ℕ} {q : ℕ} {v : ℕ →₀ ℤ}
    (hv : v ∈ stage X q) {h j : ℕ} (hj : j < q) :
    v (escapeIndex h j) = 0 := by
  obtain ⟨ts,n,ht,_,rfl⟩ := hv
  rw [digits_escape]
  have hs := ht h
  cases t : ts h with
  | base b => simp [Token.escape]
  | pos l =>
    rw [t] at hs
    have hne : l ≠ j := by have := hs.2.2; omega
    simp [Token.escape,hne]
  | neg l =>
    rw [t] at hs
    have hne : l ≠ j := by have := hs.2.2; omega
    simp [Token.escape,hne]

theorem stage_no_old_neutral {X : Set ℕ} {q : ℕ} {v : ℕ →₀ ℤ}
    (hv : v ∈ stage X q) {j : ℕ} (hj : j < q) :
    v (neutralIndex j) = 0 := by
  obtain ⟨ts,n,_,hn,rfl⟩ := hv
  rw [digits_neutral]
  cases n with
  | none => simp
  | some l =>
    have hne : l ≠ j := by change q ≤ l at hn; omega
    simp [hne]

noncomputable def encodedStage (X : Set ℕ) (q : ℕ) : Set ℤ := encode digitBound '' stage X q
noncomputable def encodedBaseline (X : Set ℕ) : Set ℤ := encode digitBound '' baselineStage X

theorem eq_digits_of_eq_code {X Y : Set ℕ} {p q : ℕ} {u v : ℕ →₀ ℤ}
    (hu : u ∈ stage X p) (hv : v ∈ stage Y q)
    (he : encode digitBound u = encode digitBound v) : u=v := by
  ext i
  exact encode_late_agreement digitBound 1
    (by simpa using stage_digitBound hu) (by simpa using stage_digitBound hv) he i (by omega)

theorem encodedStage_strict (X : Set ℕ) : StrictAnti (encodedStage X) := by
  intro p q hpq
  have hsubset : encodedStage X q ⊆ encodedStage X p :=
    Set.image_mono (stage_antitone X hpq.le)
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsubset,?_⟩
  let v := digits 0 (some p)
  have hv : v ∈ stage X p := by
    refine ⟨0,some p,?_,le_rfl,rfl⟩
    intro h
    change allowedToken X p h (.base 0)
    exact ⟨Or.inl (by omega),fun hz => (hz rfl).elim⟩
  intro eq
  have mem : encode digitBound v ∈ encodedStage X q := eq ▸ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,he⟩ := mem
  have hu' := stage_no_old_neutral hu hpq
  rw [eq_digits_of_eq_code hu hv he] at hu'
  change digits 0 (some p) (neutralIndex p) = 0 at hu'
  simp [digits_neutral] at hu'

theorem stages_intersect_at_baseline (X : Set ℕ) :
    (⋂ q : ℕ, encodedStage X q) = encodedBaseline X := by
  ext y
  constructor
  · intro hy
    obtain ⟨v,hv,he⟩ := Set.mem_iInter.mp hy 0
    have everywhere (q : ℕ) : v ∈ stage X q := by
      obtain ⟨w,hw,he'⟩ := Set.mem_iInter.mp hy q
      rwa [eq_digits_of_eq_code hw hv (he'.trans he.symm)] at hw
    obtain ⟨ts,n,hStage,_,rfl⟩ := hv
    have hn : n = none := by
      cases n with
      | none => rfl
      | some j =>
        have hz := stage_no_old_neutral (everywhere (j+1)) (Nat.lt_succ_self j)
        simp [digits_neutral] at hz
    subst n
    refine ⟨digits ts none,⟨ts,?_,rfl⟩,he⟩
    intro h
    have ha := hStage h
    cases t : ts h with
    | base b =>
      rw [t] at ha
      exact ⟨b,rfl,ha⟩
    | pos j =>
      have hz := stage_no_late_escape (everywhere (j+1)) (h := h) (Nat.lt_succ_self j)
      simp [digits_escape,t,Token.escape] at hz
    | neg j =>
      rw [t] at ha
      have hh := ha.1
      have hz := stage_no_late_escape (everywhere (j+1)) (h := h) (Nat.lt_succ_self j)
      simp [digits_escape,t,Token.escape] at hz
      omega
  · rintro ⟨v,hv,rfl⟩
    exact Set.mem_iInter.mpr fun q => ⟨v,baseline_in_stage X q hv,rfl⟩

/-- The order-k iterated sumset, including repeated summands. -/
def sumset (k : ℕ) (A : Set ℤ) : Set ℤ :=
  {y | ∃ f : Fin k → ℤ, (∀ i, f i ∈ A) ∧ (∑ i, f i) = y}

theorem vector_sum_bound {X : Set ℕ} {q k : ℕ} (f : Fin k → (ℕ →₀ ℤ))
    (hf : ∀ i, f i ∈ stage X q) :
    ∀ j, |(∑ i, f i) j| ≤ (k : ℤ)*(digitBound j : ℤ) := by
  intro j
  rw [Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ i, |f i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (digitBound j : ℤ) := sum_le_sum (fun i _ => stage_digitBound (hf i) j)
    _ = _ := by simp

theorem encoded_sumset_preimage {X : Set ℕ} {q k : ℕ} {y : ℤ}
    (hy : y ∈ sumset k (encodedStage X q)) :
    ∃ (ts : Fin k → (ℕ →₀ Token)) (neut : Fin k → Option ℕ),
      (∀ i h, allowedToken X q h (ts i h)) ∧ (∀ i, allowedNeutral q (neut i)) ∧
      encode digitBound (∑ i, digits (ts i) (neut i)) = y := by
  classical
  obtain ⟨f,hf,hs⟩ := hy
  have hw (i : Fin k) : ∃ t n, (∀ h, allowedToken X q h (t h)) ∧
      allowedNeutral q n ∧ encode digitBound (digits t n) = f i := by
    obtain ⟨v,⟨t,n,ht,hn,rfl⟩,he⟩ := hf i
    exact ⟨t,n,ht,hn,he⟩
  choose t n ht hn he using hw
  refine ⟨t,n,ht,hn,?_⟩
  simpa only [map_sum,he] using hs

theorem token_zero_of_inactive {X : Set ℕ} {q h : ℕ} {t : Token}
    (ht : allowedToken X q h t) (ha : ¬ (2 ≤ h ∧ h ∉ X)) : t = .base 0 := by
  cases t with
  | base b =>
    by_contra hb
    have hn : b ≠ 0 := fun h => hb (congrArg Token.base h)
    exact ha (ht.2 hn)
  | pos j => exact (ha ⟨ht.1,ht.2.1⟩).elim
  | neg j => exact (ha ⟨ht.1,ht.2.1⟩).elim

theorem mem_baselines {l : List Token} {b : ℕ} (h : b ∈ baselines l) : Token.base b ∈ l := by
  induction l with
  | nil => simp [baselines] at h
  | cons x l ih =>
    cases x with
    | base c =>
      rcases List.mem_cons.mp h with rfl | hr
      · simp
      · exact List.mem_cons_of_mem _ (ih hr)
    | pos j => exact List.mem_cons_of_mem _ (ih h)
    | neg j => exact List.mem_cons_of_mem _ (ih h)

theorem local_absorb_of_good_order {X : Set ℕ} {q h k : ℕ} (hk : k ∈ X)
    (t : Fin k → Token) (ht : ∀ i, allowedToken X q h (t i))
    (hc : ∀ j, (∑ i, (t i).escape h j) = 0) :
    ∃ f : Fin k → ℕ, (∀ i, allowedToken X 0 h (.base (f i))) ∧
      (∑ i, f i) = ∑ i, (t i).value h := by
  by_cases ha : 2 ≤ h ∧ h ∉ X
  · let ls := List.ofFn t
    have hlen : ls.length = k := List.length_ofFn
    have hb (b) (hb : b ∈ baselines ls) : baseline h b := by
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (mem_baselines hb)
      have hd := ht i
      rw [hi] at hd
      exact hd.1
    have zero : (ls.map (Token.escape h)).sum = 0 := by
      rw [show ls.map (Token.escape h) = List.ofFn (fun i => (t i).escape h) by
           simp [ls,List.map_ofFn,Function.comp_def], List.sum_ofFn]
      ext j
      rw [Finsupp.finsetSum_apply,Finsupp.zero_apply]
      exact hc j
    have hne : ls.length ≠ h := by rw [hlen]; rintro rfl; exact ha.2 hk
    obtain ⟨l,hl,hs,hB⟩ := canceled_token_absorption ha.1 ls hb zero hne
    have hlk : l.length = k := hl.trans hlen
    let f (i : Fin k) := l.get (i.cast hlk.symm)
    refine ⟨f,fun i => ⟨hB _ (List.get_mem l _),fun _ => ha⟩,?_⟩
    have ofF : List.ofFn f = l := by
      apply List.ext_get (List.length_ofFn.trans hlk.symm)
      intro n hn hm
      rw [List.get_ofFn]
      rfl
    rw [← List.sum_ofFn,ofF,hs]
    simp [ls,List.map_ofFn,List.sum_ofFn]
  · have hs : ∀ i, t i = 0 := fun i => token_zero_of_inactive (ht i) ha
    refine ⟨fun _ => 0,fun _ => ⟨Or.inl (show (0 : ℕ) ≤ 1 by decide),fun hz => (hz rfl).elim⟩,?_⟩
    simp [hs,show Token.value h 0 = 0 from rfl]

/-- The order-k equality, in the included-order direction. -/
theorem included_order {X : Set ℕ} {k : ℕ} (hk : k ∈ X) :
    (⋂ q : ℕ, sumset k (encodedStage X q)) ⊆ sumset k (encodedBaseline X) := by
  classical
  intro y hy
  let q := max k (2*y.natAbs)
  obtain ⟨ts,neut,hTs,hN,he⟩ := encoded_sumset_preimage (Set.mem_iInter.mp hy q)
  let d : ℕ →₀ ℤ := ∑ i, digits (ts i) (neut i)
  have st (i : Fin k) : digits (ts i) (neut i) ∈ stage X q :=
    ⟨ts i,neut i,hTs i,hN i,rfl⟩
  have cap := vector_sum_bound (fun i => digits (ts i) (neut i)) st
  have cutoff (j : ℕ) (hj : q ≤ j) : d j = 0 :=
    encode_support_cutoff digitBound (fun _ => by unfold digitBound; omega) k y d cap he j hj
  have esc (h j : ℕ) : d (escapeIndex h j) = 0 := by
    by_cases hj : q ≤ j
    · exact cutoff _ (hj.trans (label_le_escape h j))
    · dsimp [d]
      rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun i _ => stage_no_late_escape (st i) (by omega)
  have neu (j : ℕ) : d (neutralIndex j) = 0 := by
    by_cases hj : q ≤ j
    · exact cutoff _ (hj.trans (show j ≤ neutralIndex j by unfold neutralIndex; omega))
    · dsimp [d]
      rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun i _ => stage_no_old_neutral (st i) (by omega)
  have ets (h j : ℕ) : (∑ i, (ts i h).escape h j) = 0 := by
    have hh := esc h j
    dsimp [d] at hh
    simpa only [Finsupp.finsetSum_apply,digits_escape] using hh
  have fits (h : ℕ) : ∃ f : Fin k → ℕ, (∀ i, allowedToken X 0 h (.base (f i))) ∧
      (∑ i, f i) = ∑ i, (ts i h).value h :=
    local_absorb_of_good_order hk (fun i => ts i h) (fun i => hTs i h) (ets h)
  choose f hf hsum using fits
  let S : Finset ℕ := d.support.image fun i => i/3
  have contains_base (h : ℕ) (hh : baseIndex h ∈ d.support) : h ∈ S := by
    refine mem_image.mpr ⟨baseIndex h,hh,?_⟩
    unfold baseIndex
    omega
  let canonical (i : Fin k) (h : ℕ) : Token :=
    if baseIndex h ∈ d.support then .base (f h i) else .base 0
  have finite (i : Fin k) (h : ℕ) (hnz : canonical i h ≠ 0) : h ∈ S := by
    have hh : baseIndex h ∈ d.support := by
      by_contra ht
      exact hnz (by simp only [canonical,ite_eq_right ht]; rfl)
    exact contains_base h hh
  let tt (i : Fin k) := Finsupp.onFinset S (canonical i) (finite i)
  have at_base (i : Fin k) : baselineChoice X (tt i) := by
    intro h
    change ∃ b, canonical i h = .base b ∧ _
    by_cases hh : baseIndex h ∈ d.support
    · exact ⟨f h i,by simp only [canonical,ite_eq_left hh],hf h i⟩
    · exact ⟨0,by simp only [canonical,ite_eq_right hh],Or.inl (by decide),fun hz => (hz rfl).elim⟩
  let g (i : Fin k) := digits (tt i) none
  have result : (∑ i, g i) = d := by
    ext j
    rw [Finsupp.finsetSum_apply]
    rcases coord_cases j with ⟨h,rfl⟩ | ⟨h,j,rfl⟩ | ⟨j,rfl⟩
    · simp only [g,digits_base,tt,Finsupp.onFinset_apply]
      by_cases hh : baseIndex h ∈ d.support
      · simp only [canonical,hh,ite_true,Token.value]
        conv_rhs => rw [show d = ∑ i, digits (ts i) (neut i) from rfl, Finsupp.finsetSum_apply]
        simp only [digits_base]
        exact_mod_cast hsum h
      · rw [Finsupp.notMem_support_iff.mp hh]
        simp only [canonical,ite_eq_right hh,Token.value,Nat.cast_zero,sum_const_zero]
    · rw [esc]
      exact sum_eq_zero fun i _ => by
        obtain ⟨b,hb,_⟩ := at_base i h
        simp [g,digits_escape,hb,Token.escape]
    · rw [neu]
      simp [g,digits_neutral]
  refine ⟨fun i => encode digitBound (g i),fun i => ⟨g i,⟨tt i,at_base i,rfl⟩,rfl⟩,?_⟩
  rw [← map_sum,result]
  exact he

theorem digits_single (h : ℕ) (t : Token) :
    digits (Finsupp.single h t) none = piece h t := by
  simp [digits,neutralPiece,Finsupp.sum_single_index,piece_zero]

theorem single_token_stage {X : Set ℕ} {h q : ℕ} {t : Token}
    (ht : allowedToken X q h t) : digits (Finsupp.single h t) none ∈ stage X q := by
  refine ⟨Finsupp.single h t,none,?_,trivial,rfl⟩
  intro j
  by_cases hj : h=j
  · subst j
    simpa using ht
  · simp only [Finsupp.single_apply,ite_eq_right hj]
    change allowedToken X q j (.base 0)
    exact ⟨Or.inl (by decide),fun hz => (hz rfl).elim⟩

noncomputable def obstruction (h : ℕ) : ℤ :=
  encode digitBound (Finsupp.single (baseIndex h) ((h : ℤ)+1))

theorem excluded_order_all_stages {X : Set ℕ} {h : ℕ} (hh : 2 ≤ h) (hx : h ∉ X) :
    ∀ q, obstruction h ∈ sumset h (encodedStage X q) := by
  intro q
  let i₀ : Fin h := ⟨0,by omega⟩
  let tok (i : Fin h) := if i=i₀ then Token.neg q else Token.pos q
  let v (i : Fin h) := digits (Finsupp.single h (tok i)) none
  have ht (i : Fin h) : allowedToken X q h (tok i) := by
    unfold tok
    split_ifs <;> exact ⟨hh,hx,le_rfl⟩
  refine ⟨fun i => encode digitBound (v i),
    fun i => ⟨v i,single_token_stage (ht i),rfl⟩,?_⟩
  rw [← map_sum]
  congr 1
  let A := (univ : Finset (Fin h)).erase i₀
  have ha (i : Fin h) (hi : i ∈ A) : v i = piece h (.pos q) := by
    simp only [v,digits_single,tok,ite_eq_right (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ i₀)]
  change (∑ i ∈ A, v i) + v i₀ = _
  rw [sum_congr rfl ha, sum_const]
  have hcard : A.card = h-1 := by simp [A]
  rw [hcard]
  simp only [v,digits_single,tok,ite_true]
  ext j
  simp only [piece,Token.value,Finsupp.add_apply,
    Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.single_apply]
  by_cases hb : baseIndex h = j <;> by_cases he : escapeIndex h q = j
  all_goals simp only [hb,he,ite_true,ite_false,mul_one,mul_zero,zero_add,add_zero]
  all_goals push_cast [Nat.cast_sub (show 1 ≤ h by omega)]; omega

theorem excluded_order_not_baseline {X : Set ℕ} {h : ℕ} (hh : 2 ≤ h) :
    obstruction h ∉ sumset h (encodedBaseline X) := by
  classical
  rintro ⟨f,hf,hs⟩
  have choice (i : Fin h) : ∃ t : ℕ →₀ Token, baselineChoice X t ∧
      encode digitBound (digits t none) = f i := by
    obtain ⟨v,⟨t,ht,rfl⟩,he⟩ := hf i
    exact ⟨t,ht,he⟩
  choose t ht he using choice
  let d : ℕ →₀ ℤ := ∑ i, digits (t i) none
  let w : ℕ →₀ ℤ := Finsupp.single (baseIndex h) ((h : ℤ)+1)
  have heq : encode digitBound d = encode digitBound w := by
    dsimp [d,w]
    simpa only [map_sum,he,obstruction] using hs
  have capd : ∀ i, |d i| ≤ (h : ℤ)*(digitBound i : ℤ) := by
    exact vector_sum_bound (fun i => digits (t i) none)
      (fun i => baseline_in_stage X 0 ⟨t i,ht i,rfl⟩)
  have capw (i : ℕ) : |w i| ≤ (h : ℤ)*(digitBound i : ℤ) := by
    by_cases hi : baseIndex h = i
    · subst i
      have mul : (digitBound (baseIndex h) : ℤ) ≤ h*(digitBound (baseIndex h) : ℤ) := by
        have h₁ : (1 : ℤ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
        simpa using mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg (digitBound (baseIndex h)))
      simp only [w,Finsupp.single_eq_same]
      rw [abs_of_nonneg (by positivity)]
      exact (show (h : ℤ)+1 ≤ digitBound (baseIndex h) by
        unfold digitBound baseIndex; push_cast; omega).trans mul
    · simp [w,hi]
      positivity
  have same := encode_late_agreement digitBound h capd capw heq (baseIndex h)
    (by unfold baseIndex; omega)
  have cb (i : Fin h) := ht i h
  choose b hb hb' using cb
  have target : (∑ i, (b i : ℤ)) = (h : ℤ)+1 := by
    change (∑ i, digits (t i) none) (baseIndex h) = _ at same
    simpa [Finsupp.finsetSum_apply,digits_base,hb,Token.value,w] using same
  have target' : (∑ i, b i) = h+1 := by exact_mod_cast target
  apply baseline_hole h
  refine ⟨List.ofFn b,List.length_ofFn,by simpa only [List.sum_ofFn] using target',?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (hb' i).1

/-- Nathanson’s fixed-integer sumset-intersection problem: every set of positive
orders containing 1 is realized by a strictly decreasing sequence of subsets
of the integers with nonempty intersection. No external computation is used. -/
theorem integer_sumset_spectrum (X : Set ℕ) (h1 : 1 ∈ X) :
    ∃ A : ℕ → Set ℤ, StrictAnti A ∧ (⋂ q : ℕ, A q).Nonempty ∧
      ∀ k : ℕ, 1 ≤ k → ((sumset k (⋂ q : ℕ, A q) = ⋂ q : ℕ, sumset k (A q)) ↔ k ∈ X) := by
  refine ⟨encodedStage X,encodedStage_strict X,?_,?_⟩
  · rw [stages_intersect_at_baseline]
    refine ⟨_,digits 0 none,⟨0,?_,rfl⟩,rfl⟩
    intro h
    exact ⟨0,rfl,Or.inl (by decide),fun hz => (hz rfl).elim⟩
  · intro k hk
    rw [stages_intersect_at_baseline]
    constructor
    · intro heq
      by_contra hn
      have hh : 2 ≤ k := by
        by_contra! hle
        have eq : k=1 := by omega
        exact hn (eq.symm ▸ h1)
      have hin : obstruction k ∈ ⋂ q : ℕ, sumset k (encodedStage X q) :=
        Set.mem_iInter.mpr (excluded_order_all_stages hh hn)
      exact excluded_order_not_baseline (X := X) hh (heq.symm ▸ hin)
    · intro hX
      apply Set.Subset.antisymm _ (included_order hX)
      rintro y ⟨f,hf,hs⟩
      exact Set.mem_iInter.mpr fun q => ⟨f,fun i => (Set.image_mono (baseline_in_stage X q)) (hf i),hs⟩

#print axioms baseline_absorb_one
#print axioms baseline_absorb_repeated
#print axioms late_digit_dominates
#print axioms encode_late_agreement
#print axioms encode_support_cutoff
#print axioms canceled_token_absorption
#print axioms integer_sumset_spectrum

end KiwiLean.Wave55_6
