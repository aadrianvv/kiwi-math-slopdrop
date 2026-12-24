import KiwiLean.R412.BellmanTable
import KiwiLean.R412.SearchBits
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

/-! # Exact comparison counts and precision for the shortest-path table

We count the ordered cost comparisons in the actual Bellman recurrence.
This does not count LP feasibility/optimization or claim an end-to-end runtime.
-/

set_option autoImplicit false
open scoped BigOperators

namespace KiwiLean.R412.Adaptive.Bellman

variable {V : Type*} {m : ℕ}

def countedPick (y : Point m) (q : List (Fin m)) :
    List (List (Fin m)) → List (Fin m) × ℕ
  | [] => (q,0)
  | p :: l =>
    let r := countedPick y q l
    ((if cost y p ≤ cost y r.1 then p else r.1), r.2+1)

theorem countedPick_eq (y : Point m) (q : List (Fin m)) (l : List (List (Fin m))) :
    countedPick y q l = (pick y q l, l.length) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [countedPick, pick, ih, List.length_cons]

variable (links : V → V → List (Fin m)) (direct : V → V → Fin m)
  (y : Point m) (vertices : List V)

theorem options_length_le (u : V) (t : Table V m) {L : ℕ}
    (hlink : ∀ a b, (links a b).length ≤ L) :
    (options links u t).length ≤ t.length*L := by
  induction t with
  | nil => simp [options]
  | cons p t ih =>
    change ((links u p.1).map (fun i => i::p.2) ++ options links u t).length ≤ _
    rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul, add_comm _ L]
    exact Nat.add_le_add (hlink _ _) ih

variable [DecidableEq V]

def countedLine (u v : V) (t : Table V m) :=
  countedPick y (if u = v then [] else [direct u v]) (options links u t)

theorem countedLine_eq (u v : V) (t : Table V m) :
    countedLine links direct y u v t = (line links direct y u v t,(options links u t).length) :=
  countedPick_eq _ _ _

def countedTable (v : V) : ℕ → Table V m × ℕ
  | 0 => ([(v,[])],0)
  | k+1 =>
    let t := countedTable v k
    let rows := vertices.map (fun u => (u,countedLine links direct y u v t.1))
    (rows.map (fun z => (z.1,z.2.1)), t.2 + (rows.map (fun z => z.2.2)).sum)

theorem countedTable_fst (v : V) (k : ℕ) :
    (countedTable links direct y vertices v k).1 = table links direct y vertices v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [countedTable,table,List.map_map,Function.comp_def,countedLine_eq,ih]

theorem table_length_le (v : V) (k : ℕ) :
    (table links direct y vertices v k).length ≤ max 1 vertices.length := by
  cases k
  · exact le_max_left _ _
  · rw [table,List.length_map]
    exact le_max_right _ _

theorem countedTable_snd_le (v : V) (k : ℕ) {L : ℕ}
    (hlink : ∀ a b, (links a b).length ≤ L) :
    (countedTable links direct y vertices v k).2 ≤ k*vertices.length*(max 1 vertices.length)*L := by
  induction k with
  | zero => simp [countedTable]
  | succ k ih =>
    have H (u : V) : (countedLine links direct y u v
        (countedTable links direct y vertices v k).1).2 ≤ max 1 vertices.length * L := by
      rw [countedLine_eq, countedTable_fst]
      exact (options_length_le links u _ hlink).trans
        (Nat.mul_le_mul_right _ (table_length_le links direct y vertices v k))
    have HS : (vertices.map (fun u => (countedLine links direct y u v
        (countedTable links direct y vertices v k).1).2)).sum ≤
        vertices.length*(max 1 vertices.length*L) := by
      generalize hF : (fun u => (countedLine links direct y u v
        (countedTable links direct y vertices v k).1).2) = F at H ⊢
      have aux (xs : List V) : (xs.map F).sum ≤ xs.length * (max 1 vertices.length*L) := by
        induction xs with
        | nil => simp
        | cons u us ih' =>
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          rw [add_comm _ (max 1 vertices.length*L)]
          exact Nat.add_le_add (by rw [← hF]; exact H u) ih'
      exact aux vertices
    change (countedTable links direct y vertices v k).2 +
      ((vertices.map (fun u => (u,countedLine links direct y u v
        (countedTable links direct y vertices v k).1))).map (fun z => z.2.2)).sum ≤ _
    rw [List.map_map]
    exact (Nat.add_le_add ih HS).trans_eq (by ring)

variable [Fintype V]

def countedShortest (u v : V) : List (Fin m) × ℕ :=
  let t := countedTable links direct y vertices v (Fintype.card V - 1)
  let r := countedLine links direct y u v t.1
  (r.1,t.2+r.2)

theorem countedShortest_fst (u v : V) :
    (countedShortest links direct y vertices u v).1 = shortest links direct y vertices u v := by
  simp only [countedShortest,countedLine_eq,shortest,countedTable_fst]

theorem countedShortest_snd_le (u v : V) {L : ℕ}
    (hlink : ∀ a b, (links a b).length ≤ L) :
    (countedShortest links direct y vertices u v).2 ≤
      Fintype.card V*(max 1 vertices.length)^2*L := by
  let N := Fintype.card V
  let H := max 1 vertices.length
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨u⟩
  have hH : 1 ≤ H := le_max_left _ _
  have htab := countedTable_snd_le links direct y vertices v (N-1) hlink
  have hline : (countedLine links direct y u v
      (countedTable links direct y vertices v (N-1)).1).2 ≤ H*L := by
    rw [countedLine_eq, countedTable_fst]
    exact (options_length_le links u _ hlink).trans
      (Nat.mul_le_mul_right _ (table_length_le links direct y vertices v (N-1)))
  have ht : (N-1)*vertices.length*H*L ≤ (N-1)*H^2*L := by
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (le_max_right 1 _)))
  have hl : H*L ≤ H^2*L := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right H hH)
  have he : N-1+1 = N := Nat.sub_add_cancel hN
  change _ ≤ N*H^2*L
  refine (Nat.add_le_add (htab.trans ht) (hline.trans hl)).trans_eq ?_
  calc
    _ = (N-1+1)*H^2*L := by ring
    _ = _ := by rw [he]

theorem cost_integer_scale (d : ℕ) {z : Fin m → ℤ}
    (hz : ∀ i, y i*(d:ℚ) = (z i : ℚ)) (p : List (Fin m)) :
    cost y p*(d:ℚ) = (↑(cost z p) : ℚ) := by
  induction p with
  | nil => simp [cost]
  | cons i p ih =>
    simp only [cost,List.map_cons,List.sum_cons,add_mul,Int.cast_add] at *
    rw [hz i,ih]

theorem cost_integer_abs_le {z : Fin m → ℤ} {B : ℤ}
    (hz : ∀ i, |z i| ≤ B) (p : List (Fin m)) :
    |cost z p| ≤ (p.length:ℤ)*B := by
  induction p with
  | nil => simp [cost]
  | cons i p ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul] at *
    exact (abs_add_le ..).trans ((add_le_add (hz i) ih).trans_eq (add_comm _ _))

theorem precision_common_integer_comparisons {b N : ℕ} (h : Precision y b) :
    ∃ (d : ℕ) (z : Fin m → ℤ), 0 < d ∧ d ≤ 2^b ∧
      (∀ i, y i*(d:ℚ) = (z i : ℚ)) ∧
      (∀ p q, cost y p ≤ cost y q ↔ cost z p ≤ cost z q) ∧
      (∀ p, p.length ≤ N → |cost z p| ≤ (2:ℤ)^(b+2+Nat.log 2 N)) := by
  classical
  obtain ⟨d,hd,hdb,hz⟩ := h
  choose z hzB hzEq using hz
  refine ⟨d,z,hd,hdb,hzEq,?_,?_⟩
  · intro p q
    rw [← Int.cast_le (R := ℚ), ← cost_integer_scale y d hzEq p,
      ← cost_integer_scale y d hzEq q, mul_le_mul_iff_left₀ (by exact_mod_cast hd : (0:ℚ) < d)]
  · intro p hp
    have HN : N ≤ 2^(Nat.log 2 N+1) := (Nat.lt_pow_succ_log_self (by decide) N).le
    have hlen : (p.length:ℤ) ≤ (2:ℤ)^(Nat.log 2 N+1) := by exact_mod_cast hp.trans HN
    exact (cost_integer_abs_le hzB p).trans ((mul_le_mul_of_nonneg_right hlen
      (pow_nonneg (by decide) _)).trans_eq (by rw [← pow_add]; congr 1; omega))

/-- The selected witness can be computed without rational comparisons once the
common positive denominator has been removed. -/
def pickInteger (z : Fin m → ℤ) (q : List (Fin m)) : List (List (Fin m)) → List (Fin m)
  | [] => q
  | p :: l =>
    let r := pickInteger z q l
    if cost z p ≤ cost z r then p else r

theorem pickInteger_eq (z : Fin m → ℤ)
    (h : ∀ l r, cost y l ≤ cost y r ↔ cost z l ≤ cost z r)
    (q : List (Fin m)) (l : List (List (Fin m))) :
    pickInteger z q l = pick y q l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [pickInteger,pick,ih]
    by_cases hp : cost y p ≤ cost y (pick y q l)
    · simp [hp, (h _ _).mp hp]
    · have hq : ¬ cost z p ≤ cost z (pick y q l) := fun hq => hp ((h _ _).mpr hq)
      simp [hp,hq]

def lineInteger (z : Fin m → ℤ) (u v : V) (t : Table V m) :=
  pickInteger z (if u = v then [] else [direct u v]) (options links u t)

def tableInteger (z : Fin m → ℤ) (v : V) : ℕ → Table V m
  | 0 => [(v,[])]
  | k+1 =>
    let t := tableInteger z v k
    vertices.map (fun u => (u,lineInteger links direct z u v t))

def shortestInteger (z : Fin m → ℤ) (u v : V) : List (Fin m) :=
  lineInteger links direct z u v (tableInteger links direct vertices z v (Fintype.card V-1))

omit [Fintype V] in
theorem tableInteger_eq (z : Fin m → ℤ)
    (h : ∀ l r, cost y l ≤ cost y r ↔ cost z l ≤ cost z r) (v : V) (k : ℕ) :
    tableInteger links direct vertices z v k = table links direct y vertices v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tableInteger,table,lineInteger,line,ih,pickInteger_eq y z h]

theorem shortestInteger_eq (z : Fin m → ℤ)
    (h : ∀ l r, cost y l ≤ cost y r ↔ cost z l ≤ cost z r) (u v : V) :
    shortestInteger links direct vertices z u v = shortest links direct y vertices u v := by
  simp only [shortestInteger,shortest,lineInteger,line,tableInteger_eq links direct y vertices z h,
    pickInteger_eq y z h]

theorem shortestInteger_of_precision {b : ℕ} (hy : Precision y b) :
    ∃ (d : ℕ) (z : Fin m → ℤ), 0 < d ∧ d ≤ 2^b ∧
      (∀ i, y i*(d:ℚ) = (z i : ℚ)) ∧
      (∀ u v, shortestInteger links direct vertices z u v = shortest links direct y vertices u v) ∧
      (∀ p, p.length ≤ Fintype.card V →
        |cost z p| ≤ (2:ℤ)^(b+2+Nat.log 2 (Fintype.card V))) := by
  obtain ⟨d,z,hd,hu,he,hcmp,hcost⟩ :=
    precision_common_integer_comparisons y (N := Fintype.card V) hy
  exact ⟨d,z,hd,hu,he,shortestInteger_eq links direct y vertices z hcmp,hcost⟩

#print axioms countedShortest_fst
#print axioms countedShortest_snd_le
#print axioms precision_common_integer_comparisons
#print axioms pickInteger_eq
#print axioms shortestInteger_of_precision

end KiwiLean.R412.Adaptive.Bellman
