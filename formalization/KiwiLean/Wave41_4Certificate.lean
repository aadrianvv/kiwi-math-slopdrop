module

public import KiwiLean.Wave41_4
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace KiwiLean.Wave41_4

open Relation

def allFunctions (values : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => values.flatMap fun a => (allFunctions values n).map (Fin.cons a)

theorem mem_allFunctions {values : List α} (all : ∀ a, a ∈ values)
    {n : ℕ} (f : Fin n → α) : f ∈ allFunctions values n := by
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [allFunctions,hf]
  | succ n ih =>
    rw [allFunctions,List.mem_flatMap]
    refine ⟨f 0,all _,List.mem_map.mpr ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

def next {n : ℕ} (f p : Fin n → Fin n) : List (Fin n → Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).filterMap fun k =>
        if i < j ∧ j < k ∧ p j < p i ∧ p i < p k ∧ f k ≤ p j
        then some (swap p i j) else none

theorem mem_next {n : ℕ} (f p q : Fin n → Fin n) :
    q ∈ next f p ↔ Move (WithFloors f) p q := by
  simp only [next, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i,j,k,h⟩
    split at h
    · rename_i hh
      exact ⟨i,j,k,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,(Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨i,j,k,hij,hjk,hji,hik,ha,rfl⟩
    have hh : i < j ∧ j < k ∧ p j < p i ∧ p i < p k ∧ f k ≤ p j := ⟨hij,hjk,hji,hik,ha⟩
    exact ⟨i,j,k, by rw [ite_eq_left hh]⟩

def same {n : ℕ} (p q : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => p i == q i

theorem true_same {n : ℕ} {p q : Fin n → Fin n} (h : same p q = true) : p = q := by
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))

def reach₂ {n : ℕ} (f p : Fin n → Fin n) : List (Fin n → Fin n) :=
  p :: ((next f p) ++ (next f p).flatMap (next f))

theorem mem_reach₂ {n : ℕ} {f p q : Fin n → Fin n} (h : q ∈ reach₂ f p) :
    ReflTransGen (Move (WithFloors f)) p q := by
  simp only [reach₂,List.mem_cons,List.mem_append,List.mem_flatMap,mem_next] at h
  rcases h with rfl | h | ⟨r,hp,hr⟩
  · exact .refl
  · exact .single h
  · exact (ReflTransGen.single hp).tail hr

def joins {n : ℕ} (f p q : Fin n → Fin n) : Bool :=
  (reach₂ f p).any fun r => (reach₂ f q).any (same r)

theorem joins_sound {n : ℕ} {f p q : Fin n → Fin n} (h : joins f p q = true) :
    Join (ReflTransGen (Move (WithFloors f))) p q := by
  obtain ⟨r,hr,hq⟩ := List.any_eq_true.mp h
  obtain ⟨s,hs,hrs⟩ := List.any_eq_true.mp hq
  have eq := true_same hrs
  exact ⟨r,mem_reach₂ hr,eq ▸ mem_reach₂ hs⟩

def monotoneCheck {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (i ≤ j → f i ≤ f j)

def permutationCheck {n : ℕ} (p : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (p i = p j → i = j)

def admissibleCheck {n : ℕ} (f p : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => decide (f i ≤ p i)

def allPerms (n : ℕ) : List (Fin n → Fin n) :=
  (allFunctions (List.finRange n) n).filter permutationCheck

def monotoneStates (n : ℕ) : List (Fin n → Fin n) :=
  (allFunctions (List.finRange n) n).filter monotoneCheck

def rowCheckWith {n : ℕ} (perms : List (Fin n → Fin n)) (f : Fin n → Fin n) : Bool :=
  (perms.filter (admissibleCheck f)).all fun p =>
    let moves := next f p
    moves.all fun q => moves.all (joins f q)

def rowCheck (n : ℕ) (f : Fin n → Fin n) : Bool :=
  rowCheckWith (allPerms n) f

def boardCheck (n : ℕ) : Bool :=
  (monotoneStates n).all (rowCheck n)

theorem boardCheck_sound {n : ℕ} (h : boardCheck n = true)
    (f : Fin n → Fin n) (hf : Monotone f) (p q r : Fin n → Fin n)
    (hp : Function.Injective p) (hpa : OnBoard (WithFloors f) p)
    (hq : Move (WithFloors f) p q) (hr : Move (WithFloors f) p r) :
    Join (ReflTransGen (Move (WithFloors f))) q r := by
  let perms := allPerms n
  have all := fun a : Fin n => List.mem_finRange a
  have hf' : f ∈ monotoneStates n := by
    refine List.mem_filter.mpr ⟨mem_allFunctions all f,?_⟩
    exact List.all_eq_true.mpr fun i _ =>
      List.all_eq_true.mpr fun j _ => decide_eq_true (fun hi => hf hi)
  have hp' : p ∈ perms.filter (admissibleCheck f) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFunctions all p,?_⟩,?_⟩
    · exact List.all_eq_true.mpr fun i _ =>
        List.all_eq_true.mpr fun j _ => decide_eq_true (fun he => hp he)
    · exact List.all_eq_true.mpr fun i _ => decide_eq_true (hpa i)
  have hb := List.all_eq_true.mp h f hf'
  have hc := List.all_eq_true.mp hb p hp'
  have hd := List.all_eq_true.mp hc q ((mem_next f p q).mpr hq)
  exact joins_sound (List.all_eq_true.mp hd r ((mem_next f p r).mpr hr))

private theorem check0 : boardCheck 0 = true := by decide
private theorem check1 : boardCheck 1 = true := by decide
private theorem check2 : boardCheck 2 = true := by decide
private theorem check3 : boardCheck 3 = true := by decide
private theorem check4 : boardCheck 4 = true := by decide

private def perms5List : List (Fin 5 → Fin 5) :=
  [![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4], ![0,1,3,4,2], ![0,1,4,2,3], ![0,1,4,3,2], ![0,2,1,3,4], ![0,2,1,4,3], ![0,2,3,1,4], ![0,2,3,4,1], ![0,2,4,1,3], ![0,2,4,3,1], ![0,3,1,2,4], ![0,3,1,4,2], ![0,3,2,1,4], ![0,3,2,4,1], ![0,3,4,1,2], ![0,3,4,2,1], ![0,4,1,2,3], ![0,4,1,3,2], ![0,4,2,1,3], ![0,4,2,3,1], ![0,4,3,1,2], ![0,4,3,2,1], ![1,0,2,3,4], ![1,0,2,4,3], ![1,0,3,2,4], ![1,0,3,4,2], ![1,0,4,2,3], ![1,0,4,3,2], ![1,2,0,3,4], ![1,2,0,4,3], ![1,2,3,0,4], ![1,2,3,4,0], ![1,2,4,0,3], ![1,2,4,3,0], ![1,3,0,2,4], ![1,3,0,4,2], ![1,3,2,0,4], ![1,3,2,4,0], ![1,3,4,0,2], ![1,3,4,2,0], ![1,4,0,2,3], ![1,4,0,3,2], ![1,4,2,0,3], ![1,4,2,3,0], ![1,4,3,0,2], ![1,4,3,2,0], ![2,0,1,3,4], ![2,0,1,4,3], ![2,0,3,1,4], ![2,0,3,4,1], ![2,0,4,1,3], ![2,0,4,3,1], ![2,1,0,3,4], ![2,1,0,4,3], ![2,1,3,0,4], ![2,1,3,4,0], ![2,1,4,0,3], ![2,1,4,3,0], ![2,3,0,1,4], ![2,3,0,4,1], ![2,3,1,0,4], ![2,3,1,4,0], ![2,3,4,0,1], ![2,3,4,1,0], ![2,4,0,1,3], ![2,4,0,3,1], ![2,4,1,0,3], ![2,4,1,3,0], ![2,4,3,0,1], ![2,4,3,1,0], ![3,0,1,2,4], ![3,0,1,4,2], ![3,0,2,1,4], ![3,0,2,4,1], ![3,0,4,1,2], ![3,0,4,2,1], ![3,1,0,2,4], ![3,1,0,4,2], ![3,1,2,0,4], ![3,1,2,4,0], ![3,1,4,0,2], ![3,1,4,2,0], ![3,2,0,1,4], ![3,2,0,4,1], ![3,2,1,0,4], ![3,2,1,4,0], ![3,2,4,0,1], ![3,2,4,1,0], ![3,4,0,1,2], ![3,4,0,2,1], ![3,4,1,0,2], ![3,4,1,2,0], ![3,4,2,0,1], ![3,4,2,1,0], ![4,0,1,2,3], ![4,0,1,3,2], ![4,0,2,1,3], ![4,0,2,3,1], ![4,0,3,1,2], ![4,0,3,2,1], ![4,1,0,2,3], ![4,1,0,3,2], ![4,1,2,0,3], ![4,1,2,3,0], ![4,1,3,0,2], ![4,1,3,2,0], ![4,2,0,1,3], ![4,2,0,3,1], ![4,2,1,0,3], ![4,2,1,3,0], ![4,2,3,0,1], ![4,2,3,1,0], ![4,3,0,1,2], ![4,3,0,2,1], ![4,3,1,0,2], ![4,3,1,2,0], ![4,3,2,0,1], ![4,3,2,1,0]]

private def monotone5List : List (Fin 5 → Fin 5) :=
  [![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,0,2], ![0,0,0,0,3], ![0,0,0,0,4], ![0,0,0,1,1], ![0,0,0,1,2], ![0,0,0,1,3], ![0,0,0,1,4], ![0,0,0,2,2], ![0,0,0,2,3], ![0,0,0,2,4], ![0,0,0,3,3], ![0,0,0,3,4], ![0,0,0,4,4], ![0,0,1,1,1], ![0,0,1,1,2], ![0,0,1,1,3], ![0,0,1,1,4], ![0,0,1,2,2], ![0,0,1,2,3], ![0,0,1,2,4], ![0,0,1,3,3], ![0,0,1,3,4], ![0,0,1,4,4], ![0,0,2,2,2], ![0,0,2,2,3], ![0,0,2,2,4], ![0,0,2,3,3], ![0,0,2,3,4], ![0,0,2,4,4], ![0,0,3,3,3], ![0,0,3,3,4], ![0,0,3,4,4], ![0,0,4,4,4], ![0,1,1,1,1], ![0,1,1,1,2], ![0,1,1,1,3], ![0,1,1,1,4], ![0,1,1,2,2], ![0,1,1,2,3], ![0,1,1,2,4], ![0,1,1,3,3], ![0,1,1,3,4], ![0,1,1,4,4], ![0,1,2,2,2], ![0,1,2,2,3], ![0,1,2,2,4], ![0,1,2,3,3], ![0,1,2,3,4], ![0,1,2,4,4], ![0,1,3,3,3], ![0,1,3,3,4], ![0,1,3,4,4], ![0,1,4,4,4], ![0,2,2,2,2], ![0,2,2,2,3], ![0,2,2,2,4], ![0,2,2,3,3], ![0,2,2,3,4], ![0,2,2,4,4], ![0,2,3,3,3], ![0,2,3,3,4], ![0,2,3,4,4], ![0,2,4,4,4], ![0,3,3,3,3], ![0,3,3,3,4], ![0,3,3,4,4], ![0,3,4,4,4], ![0,4,4,4,4], ![1,1,1,1,1], ![1,1,1,1,2], ![1,1,1,1,3], ![1,1,1,1,4], ![1,1,1,2,2], ![1,1,1,2,3], ![1,1,1,2,4], ![1,1,1,3,3], ![1,1,1,3,4], ![1,1,1,4,4], ![1,1,2,2,2], ![1,1,2,2,3], ![1,1,2,2,4], ![1,1,2,3,3], ![1,1,2,3,4], ![1,1,2,4,4], ![1,1,3,3,3], ![1,1,3,3,4], ![1,1,3,4,4], ![1,1,4,4,4], ![1,2,2,2,2], ![1,2,2,2,3], ![1,2,2,2,4], ![1,2,2,3,3], ![1,2,2,3,4], ![1,2,2,4,4], ![1,2,3,3,3], ![1,2,3,3,4], ![1,2,3,4,4], ![1,2,4,4,4], ![1,3,3,3,3], ![1,3,3,3,4], ![1,3,3,4,4], ![1,3,4,4,4], ![1,4,4,4,4], ![2,2,2,2,2], ![2,2,2,2,3], ![2,2,2,2,4], ![2,2,2,3,3], ![2,2,2,3,4], ![2,2,2,4,4], ![2,2,3,3,3], ![2,2,3,3,4], ![2,2,3,4,4], ![2,2,4,4,4], ![2,3,3,3,3], ![2,3,3,3,4], ![2,3,3,4,4], ![2,3,4,4,4], ![2,4,4,4,4], ![3,3,3,3,3], ![3,3,3,3,4], ![3,3,3,4,4], ![3,3,4,4,4], ![3,4,4,4,4], ![4,4,4,4,4]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem perms5_eq : allPerms 5 = perms5List := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem monotone5_eq : monotoneStates 5 = monotone5List := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_0 : rowCheckWith perms5List ![0,0,0,0,0] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_1 : rowCheckWith perms5List ![0,0,0,0,1] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_2 : rowCheckWith perms5List ![0,0,0,0,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_3 : rowCheckWith perms5List ![0,0,0,0,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_4 : rowCheckWith perms5List ![0,0,0,0,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_5 : rowCheckWith perms5List ![0,0,0,1,1] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_6 : rowCheckWith perms5List ![0,0,0,1,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_7 : rowCheckWith perms5List ![0,0,0,1,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_8 : rowCheckWith perms5List ![0,0,0,1,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_9 : rowCheckWith perms5List ![0,0,0,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_10 : rowCheckWith perms5List ![0,0,0,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_11 : rowCheckWith perms5List ![0,0,0,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_12 : rowCheckWith perms5List ![0,0,0,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_13 : rowCheckWith perms5List ![0,0,0,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_14 : rowCheckWith perms5List ![0,0,0,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_15 : rowCheckWith perms5List ![0,0,1,1,1] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_16 : rowCheckWith perms5List ![0,0,1,1,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_17 : rowCheckWith perms5List ![0,0,1,1,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_18 : rowCheckWith perms5List ![0,0,1,1,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_19 : rowCheckWith perms5List ![0,0,1,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_20 : rowCheckWith perms5List ![0,0,1,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_21 : rowCheckWith perms5List ![0,0,1,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_22 : rowCheckWith perms5List ![0,0,1,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_23 : rowCheckWith perms5List ![0,0,1,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_24 : rowCheckWith perms5List ![0,0,1,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_25 : rowCheckWith perms5List ![0,0,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_26 : rowCheckWith perms5List ![0,0,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_27 : rowCheckWith perms5List ![0,0,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_28 : rowCheckWith perms5List ![0,0,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_29 : rowCheckWith perms5List ![0,0,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_30 : rowCheckWith perms5List ![0,0,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_31 : rowCheckWith perms5List ![0,0,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_32 : rowCheckWith perms5List ![0,0,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_33 : rowCheckWith perms5List ![0,0,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_34 : rowCheckWith perms5List ![0,0,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_35 : rowCheckWith perms5List ![0,1,1,1,1] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_36 : rowCheckWith perms5List ![0,1,1,1,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_37 : rowCheckWith perms5List ![0,1,1,1,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_38 : rowCheckWith perms5List ![0,1,1,1,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_39 : rowCheckWith perms5List ![0,1,1,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_40 : rowCheckWith perms5List ![0,1,1,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_41 : rowCheckWith perms5List ![0,1,1,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_42 : rowCheckWith perms5List ![0,1,1,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_43 : rowCheckWith perms5List ![0,1,1,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_44 : rowCheckWith perms5List ![0,1,1,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_45 : rowCheckWith perms5List ![0,1,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_46 : rowCheckWith perms5List ![0,1,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_47 : rowCheckWith perms5List ![0,1,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_48 : rowCheckWith perms5List ![0,1,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_49 : rowCheckWith perms5List ![0,1,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_50 : rowCheckWith perms5List ![0,1,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_51 : rowCheckWith perms5List ![0,1,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_52 : rowCheckWith perms5List ![0,1,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_53 : rowCheckWith perms5List ![0,1,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_54 : rowCheckWith perms5List ![0,1,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_55 : rowCheckWith perms5List ![0,2,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_56 : rowCheckWith perms5List ![0,2,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_57 : rowCheckWith perms5List ![0,2,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_58 : rowCheckWith perms5List ![0,2,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_59 : rowCheckWith perms5List ![0,2,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_60 : rowCheckWith perms5List ![0,2,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_61 : rowCheckWith perms5List ![0,2,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_62 : rowCheckWith perms5List ![0,2,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_63 : rowCheckWith perms5List ![0,2,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_64 : rowCheckWith perms5List ![0,2,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_65 : rowCheckWith perms5List ![0,3,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_66 : rowCheckWith perms5List ![0,3,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_67 : rowCheckWith perms5List ![0,3,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_68 : rowCheckWith perms5List ![0,3,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_69 : rowCheckWith perms5List ![0,4,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_70 : rowCheckWith perms5List ![1,1,1,1,1] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_71 : rowCheckWith perms5List ![1,1,1,1,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_72 : rowCheckWith perms5List ![1,1,1,1,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_73 : rowCheckWith perms5List ![1,1,1,1,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_74 : rowCheckWith perms5List ![1,1,1,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_75 : rowCheckWith perms5List ![1,1,1,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_76 : rowCheckWith perms5List ![1,1,1,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_77 : rowCheckWith perms5List ![1,1,1,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_78 : rowCheckWith perms5List ![1,1,1,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_79 : rowCheckWith perms5List ![1,1,1,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_80 : rowCheckWith perms5List ![1,1,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_81 : rowCheckWith perms5List ![1,1,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_82 : rowCheckWith perms5List ![1,1,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_83 : rowCheckWith perms5List ![1,1,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_84 : rowCheckWith perms5List ![1,1,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_85 : rowCheckWith perms5List ![1,1,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_86 : rowCheckWith perms5List ![1,1,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_87 : rowCheckWith perms5List ![1,1,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_88 : rowCheckWith perms5List ![1,1,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_89 : rowCheckWith perms5List ![1,1,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_90 : rowCheckWith perms5List ![1,2,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_91 : rowCheckWith perms5List ![1,2,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_92 : rowCheckWith perms5List ![1,2,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_93 : rowCheckWith perms5List ![1,2,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_94 : rowCheckWith perms5List ![1,2,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_95 : rowCheckWith perms5List ![1,2,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_96 : rowCheckWith perms5List ![1,2,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_97 : rowCheckWith perms5List ![1,2,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_98 : rowCheckWith perms5List ![1,2,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_99 : rowCheckWith perms5List ![1,2,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_100 : rowCheckWith perms5List ![1,3,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_101 : rowCheckWith perms5List ![1,3,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_102 : rowCheckWith perms5List ![1,3,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_103 : rowCheckWith perms5List ![1,3,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_104 : rowCheckWith perms5List ![1,4,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_105 : rowCheckWith perms5List ![2,2,2,2,2] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_106 : rowCheckWith perms5List ![2,2,2,2,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_107 : rowCheckWith perms5List ![2,2,2,2,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_108 : rowCheckWith perms5List ![2,2,2,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_109 : rowCheckWith perms5List ![2,2,2,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_110 : rowCheckWith perms5List ![2,2,2,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_111 : rowCheckWith perms5List ![2,2,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_112 : rowCheckWith perms5List ![2,2,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_113 : rowCheckWith perms5List ![2,2,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_114 : rowCheckWith perms5List ![2,2,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_115 : rowCheckWith perms5List ![2,3,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_116 : rowCheckWith perms5List ![2,3,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_117 : rowCheckWith perms5List ![2,3,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_118 : rowCheckWith perms5List ![2,3,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_119 : rowCheckWith perms5List ![2,4,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_120 : rowCheckWith perms5List ![3,3,3,3,3] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_121 : rowCheckWith perms5List ![3,3,3,3,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_122 : rowCheckWith perms5List ![3,3,3,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_123 : rowCheckWith perms5List ![3,3,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_124 : rowCheckWith perms5List ![3,4,4,4,4] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_125 : rowCheckWith perms5List ![4,4,4,4,4] = true := by
  decide +kernel

private theorem check5 : boardCheck 5 = true := by
  unfold boardCheck
  rw [monotone5_eq]
  apply List.all_eq_true.mpr
  intro f hf
  unfold rowCheck
  rw [perms5_eq]
  simp only [monotone5List, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5_0
  · exact row5_1
  · exact row5_2
  · exact row5_3
  · exact row5_4
  · exact row5_5
  · exact row5_6
  · exact row5_7
  · exact row5_8
  · exact row5_9
  · exact row5_10
  · exact row5_11
  · exact row5_12
  · exact row5_13
  · exact row5_14
  · exact row5_15
  · exact row5_16
  · exact row5_17
  · exact row5_18
  · exact row5_19
  · exact row5_20
  · exact row5_21
  · exact row5_22
  · exact row5_23
  · exact row5_24
  · exact row5_25
  · exact row5_26
  · exact row5_27
  · exact row5_28
  · exact row5_29
  · exact row5_30
  · exact row5_31
  · exact row5_32
  · exact row5_33
  · exact row5_34
  · exact row5_35
  · exact row5_36
  · exact row5_37
  · exact row5_38
  · exact row5_39
  · exact row5_40
  · exact row5_41
  · exact row5_42
  · exact row5_43
  · exact row5_44
  · exact row5_45
  · exact row5_46
  · exact row5_47
  · exact row5_48
  · exact row5_49
  · exact row5_50
  · exact row5_51
  · exact row5_52
  · exact row5_53
  · exact row5_54
  · exact row5_55
  · exact row5_56
  · exact row5_57
  · exact row5_58
  · exact row5_59
  · exact row5_60
  · exact row5_61
  · exact row5_62
  · exact row5_63
  · exact row5_64
  · exact row5_65
  · exact row5_66
  · exact row5_67
  · exact row5_68
  · exact row5_69
  · exact row5_70
  · exact row5_71
  · exact row5_72
  · exact row5_73
  · exact row5_74
  · exact row5_75
  · exact row5_76
  · exact row5_77
  · exact row5_78
  · exact row5_79
  · exact row5_80
  · exact row5_81
  · exact row5_82
  · exact row5_83
  · exact row5_84
  · exact row5_85
  · exact row5_86
  · exact row5_87
  · exact row5_88
  · exact row5_89
  · exact row5_90
  · exact row5_91
  · exact row5_92
  · exact row5_93
  · exact row5_94
  · exact row5_95
  · exact row5_96
  · exact row5_97
  · exact row5_98
  · exact row5_99
  · exact row5_100
  · exact row5_101
  · exact row5_102
  · exact row5_103
  · exact row5_104
  · exact row5_105
  · exact row5_106
  · exact row5_107
  · exact row5_108
  · exact row5_109
  · exact row5_110
  · exact row5_111
  · exact row5_112
  · exact row5_113
  · exact row5_114
  · exact row5_115
  · exact row5_116
  · exact row5_117
  · exact row5_118
  · exact row5_119
  · exact row5_120
  · exact row5_121
  · exact row5_122
  · exact row5_123
  · exact row5_124
  · exact row5_125

theorem small_certificate : SmallCertificate := by
  intro n hn
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact boardCheck_sound check0
  · exact boardCheck_sound check1
  · exact boardCheck_sound check2
  · exact boardCheck_sound check3
  · exact boardCheck_sound check4
  · exact boardCheck_sound check5

/-- Stankova (2006), Conjecture 1: the Young-diagram 213-to-123 rewrite has a
unique terminal transversal. The finite checker is verified by kernel reduction. -/
theorem stankova_confluence {n : ℕ} {a : Fin n → ℕ → Prop} (hy : Young a)
    {p : Fin n → ℕ} (hp : Function.Injective p) (hpa : OnBoard a p) :
    ∃! z, ReflTransGen (Move a) p z ∧ Terminal a z :=
  terminal_unique_of_small_certificate small_certificate hy hp hpa

#print axioms small_certificate
#print axioms stankova_confluence

end KiwiLean.Wave41_4
