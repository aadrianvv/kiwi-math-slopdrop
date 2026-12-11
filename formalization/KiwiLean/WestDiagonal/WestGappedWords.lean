import KiwiLean.WestDiagonal.WestGapWordWeight
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators
local notation "R" => Polynomial ℝ

instance (c : Option Nat) (n : Nat) : Decidable (westGapAccept c n) := by
  cases c <;> unfold westGapAccept <;> infer_instance

abbrev GapChoice := (Sigma fun _ : Finset Nat => List Nat × List Nat)

def westGlue (m : Nat) (i : GapChoice) : List Nat := i.2.1++m::i.2.2

def westGapChoices (s : Finset Nat) (c : Option Nat)
    (tail : Finset Nat → Finset (List Nat)) : Finset GapChoice :=
  (s.powerset.filter fun u => westGapAccept c u.card).sigma
    (fun u => westWordsFinset u ×ˢ tail (s \ u))

/-- The actual words assembled from the given marker order and gap
constraints. The unmarked alphabet is split freely between the gaps. -/
def westGappedWords : List Nat → List (Option Nat) → Finset Nat → Finset (List Nat)
  | [], [c], s => if westGapAccept c s.card then westWordsFinset s else ∅
  | m::ms, c::cs, s => (westGapChoices s c (westGappedWords ms cs)).image (westGlue m)
  | _,_,_ => ∅

theorem west_first_marker_unique {a : Nat} {l l' r r' : List Nat}
    (hl : a ∉ l) (hl' : a ∉ l') (h : l++a::r=l'++a::r') : l=l' ∧ r=r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons b l' =>
      have E := (List.cons.inj h).1
      exact False.elim (hl' (by simp [E]))
  | cons b l ih =>
    cases l' with
    | nil =>
      have E := (List.cons.inj h).1
      exact False.elim (hl (by simp [E]))
    | cons b' l' =>
      obtain ⟨e,H⟩ := List.cons.inj h
      subst b'
      obtain ⟨rfl,rfl⟩ := ih (fun h => hl (List.mem_cons_of_mem _ h))
        (fun h => hl' (List.mem_cons_of_mem _ h)) H
      exact ⟨rfl,rfl⟩

theorem westGlue_injOn {m : Nat} {s : Finset Nat} {c : Option Nat}
    {tail : Finset Nat → Finset (List Nat)} (hM : m∉s) :
    Set.InjOn (westGlue m) (westGapChoices s c tail : Set GapChoice) := by
  rintro ⟨u,l,r⟩ hl ⟨v,a,b⟩ hr hw
  change _ ∈ westGapChoices s c tail at hl hr
  simp only [westGapChoices,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product,
    Finset.mem_powerset] at hl hr
  have FL := (mem_westWordsFinset.mp hl.2.1).2
  have FR := (mem_westWordsFinset.mp hr.2.1).2
  have hL : m∉l := fun h => hM (hl.1.1 (FL ▸ List.mem_toFinset.mpr h))
  have hR : m∉a := fun h => hM (hr.1.1 (FR ▸ List.mem_toFinset.mpr h))
  obtain ⟨rfl,rfl⟩ := west_first_marker_unique hL hR hw
  obtain rfl : u=v := FL.symm.trans FR
  rfl

theorem westGappedWords_sum_cons {M : Type*} [AddCommMonoid M]
    (F : List Nat → M) {s : Finset Nat} {m : Nat} {ms : List Nat}
    {c : Option Nat} {cs : List (Option Nat)} (hm : m∉s) :
    ∑ w ∈ westGappedWords (m::ms) (c::cs) s, F w =
      ∑ u ∈ s.powerset.filter (fun u => westGapAccept c u.card),
        ∑ l ∈ westWordsFinset u, ∑ r ∈ westGappedWords ms cs (s \ u), F (l++m::r) := by
  simp only [westGappedWords]
  rw [Finset.sum_image (westGlue_injOn hm)]
  simp only [westGapChoices,Finset.sum_sigma,westGlue,Finset.sum_product]

/-- Every gap model represents an actual permutation of exactly the
specified alphabet and the marker order. -/
theorem westGappedWords_support {s : Finset Nat} {ms : List Nat} {cs : List (Option Nat)}
    (hn : ms.Nodup) (hd : ∀ a ∈ ms, a ∉ s) {w : List Nat}
    (hw : w∈westGappedWords ms cs s) :
    w∈westWordsFinset (s ∪ ms.toFinset) ∧ (w.filter fun a => a ∈ ms) = ms := by
  classical
  induction ms generalizing s cs w with
  | nil =>
    cases cs with
    | nil => simp [westGappedWords] at hw
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [westGappedWords] at hw
        split at hw
        · simpa using hw
        · simp at hw
      | cons d cs => simp [westGappedWords] at hw
  | cons m ms ih =>
    cases cs with
    | nil => simp [westGappedWords] at hw
    | cons c cs =>
      simp only [westGappedWords,Finset.mem_image] at hw
      obtain ⟨⟨u,l,r⟩,hi,rfl⟩ := hw
      simp only [westGapChoices,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product,
        Finset.mem_powerset] at hi
      have Hd : ∀ a ∈ ms, a ∉ s \ u := fun a ha q => hd a (by simp [ha]) (Finset.mem_sdiff.mp q).1
      obtain ⟨hr,hrO⟩ := ih (List.nodup_cons.mp hn).2 Hd hi.2.2
      have hm : m∉s ∪ ms.toFinset := by
        simp [hd m (by simp),(List.nodup_cons.mp hn).1]
      have hU : u ⊆ s ∪ ms.toFinset := fun x hx => Finset.mem_union.mpr (Or.inl (hi.1.1 hx))
      have he : (s \ u) ∪ ms.toFinset = (s ∪ ms.toFinset) \ u := by
        ext a
        simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
        by_cases H : a ∈ ms
        · have hb : a∉u := fun h => hd _ (by simp [H]) (hi.1.1 h)
          simp [H,hb]
        · simp [H]
      rw [he] at hr
      have H := westSplit_mem hm hU hi.2.1 hr
      have E : insert m (s ∪ ms.toFinset) = s ∪ (m::ms).toFinset := by
        ext a
        simp
      rw [E] at H
      refine ⟨H,?_⟩
      change ((l++m::r).filter fun a => (decide (a ∈ m::ms))) = m::ms
      have hL : (l.filter fun a => (decide (a∈m::ms)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        have hU := (mem_westWordsFinset.mp hi.2.1).2 ▸ List.mem_toFinset.mpr ha
        exact fun h => hd _ (of_decide_eq_true h) (hi.1.1 hU)
      have hmR : m∉r := fun h =>
        hm (Finset.mem_sdiff.mp ((mem_westWordsFinset.mp hr).2 ▸ List.mem_toFinset.mpr h)).1
      have hR : (r.filter fun a => (decide (a∈m::ms))) =
          (r.filter fun a => (decide (a∈ms))) := by
        apply List.filter_congr
        intro a ha
        have hn : a≠m := fun e => hmR (e ▸ ha)
        simp [hn]
      have hMy : (decide (m∈m::ms))=true := decide_eq_true (by simp)
      rw [List.filter_append,hL,List.nil_append,List.filter_cons,hMy]
      change m :: (r.filter fun a => (decide (a ∈ m::ms))) = m::ms
      rw [hR,hrO]

#print axioms westGappedWords_sum_cons
#print axioms westGappedWords_support
end KiwiLean.Wave56_7
