module

public import KiwiLean.Wave41_4
public import Mathlib.Data.Fin.Tuple.Basic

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

def boardCheck (n : ℕ) : Bool :=
  let states := allFunctions (List.finRange n) n
  let perms := states.filter permutationCheck
  (states.filter monotoneCheck).all fun f =>
    (perms.filter (admissibleCheck f)).all fun p =>
      let moves := next f p
      moves.all fun q => moves.all (joins f q)

theorem boardCheck_sound {n : ℕ} (h : boardCheck n = true)
    (f : Fin n → Fin n) (hf : Monotone f) (p q r : Fin n → Fin n)
    (hp : Function.Injective p) (hpa : OnBoard (WithFloors f) p)
    (hq : Move (WithFloors f) p q) (hr : Move (WithFloors f) p r) :
    Join (ReflTransGen (Move (WithFloors f))) q r := by
  let states := allFunctions (List.finRange n) n
  let perms := states.filter permutationCheck
  have all := fun a : Fin n => List.mem_finRange a
  have hf' : f ∈ states.filter monotoneCheck := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check5 : boardCheck 5 = true := by decide +kernel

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
