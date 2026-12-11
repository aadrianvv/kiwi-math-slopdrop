import KiwiLean.Wave13_4.Algebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! The finite pop-stack automaton and countable nonnegative walk words. -/

namespace KiwiLean.Wave13_4

inductive PopLetter where
  | d0 | d1 | u0 | u1 | first | repeatMax
  deriving DecidableEq, BEq

instance : Fintype PopLetter where
  elems := {.d0, .d1, .u0, .u1, .first, .repeatMax}
  complete := by intro a; cases a <;> simp

/-- Four fixed states plus k down-run and k−1 debt states. -/
abbrev PopState (k : ℕ) := Fin 4 ⊕ Fin k ⊕ Fin (k-1)

namespace PopState
def initial {k : ℕ} : PopState k := .inl 0
def paidZero {k : ℕ} : PopState k := .inl 1
def paidPositive {k : ℕ} : PopState k := .inl 2
def foldRun {k : ℕ} : PopState k := .inl 3
def down {k : ℕ} (a : Fin k) : PopState k := .inr (.inl a)
/-- The debt state's stored value is one less than the outstanding amount. -/
def debt {k : ℕ} (a : Fin (k-1)) : PopState k := .inr (.inr a)
def accepts {k : ℕ} : PopState k → Bool
  | .inl _ => true
  | _ => false
end PopState

open PopState

def beginDown (k m : ℕ) : Option (PopState k) :=
  if h : m < k then some (down ⟨m,h⟩) else none

/-- A partial deterministic transition. Words ending outside the four
accepting states or taking an unavailable transition are rejected. -/
def popStep {k : ℕ} (s : PopState k) (l : PopLetter) : Option (PopState k) :=
  match s, l with
  | .inl _, .d0 => beginDown k 0
  | .inl _, .d1 => beginDown k 1
  | .inl t, .u0 => if t = 3 then none else some s
  | .inl t, .repeatMax => if t = 2 ∨ t = 3 then some foldRun else none
  | .inr (.inl a), .d0 => some (down a)
  | .inr (.inl a), .d1 => beginDown k (a.val+1)
  | .inr (.inl a), .first =>
    if h : a.val = 0 then some paidZero
    else some (debt ⟨a.val-1, by have := a.isLt; omega⟩)
  | .inr (.inr a), .u0 => some (debt a)
  | .inr (.inr a), .u1 =>
    if h : a.val = 0 then some paidPositive
    else some (debt ⟨a.val-1, by have := a.isLt; omega⟩)
  | _, _ => none

def popRun {k : ℕ} : PopState k → List PopLetter → Option (PopState k)
  | s, [] => some s
  | s, l :: w => (popStep s l).bind (fun t => popRun t w)

theorem popRun_append {k : ℕ} (s : PopState k) (u v : List PopLetter) :
    popRun s (u ++ v) = (popRun s u).bind (fun t => popRun t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons l u ih =>
    simp only [List.cons_append,popRun]
    cases popStep s l with
    | none => rfl
    | some t => exact ih t

theorem popState_card (k : ℕ) (hk : 0 < k) : Fintype.card (PopState k) = 2*k+3 := by
  simp [PopState]
  omega

def isUp : PopLetter → Bool
  | .d0 | .d1 => false
  | _ => true

/-- Walk validation with explicit natural height; down from zero fails. -/
def walkHeight : ℕ → List PopLetter → Option ℕ
  | h, [] => some h
  | h, l::w => if isUp l then walkHeight (h+1) w
      else match h with
        | 0 => none
        | h+1 => walkHeight h w

theorem walkHeight_append (h : ℕ) (u v : List PopLetter) :
    walkHeight h (u ++ v) = (walkHeight h u).bind (fun t => walkHeight t v) := by
  induction u generalizing h with
  | nil => rfl
  | cons l u ih =>
    simp only [List.cons_append, walkHeight]
    split
    · exact ih _
    · cases h with
      | zero => rfl
      | succ h => exact ih _

def AcceptedPopWalk (k : ℕ) (w : List PopLetter) : Prop :=
  (walkHeight 0 w).isSome ∧ ((popRun (initial : PopState k) w).any accepts)

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

theorem walkHeight_shift {h h' : ℕ} (a : ℕ) (w : List PopLetter)
    (hw : walkHeight h w = some h') : walkHeight (h+a) w = some (h'+a) := by
  induction w generalizing h h' with
  | nil =>
    simp only [walkHeight,Option.some.injEq] at hw ⊢
    rw [hw]
  | cons l w ih =>
    by_cases hl : isUp l = true
    · simp only [walkHeight,hl,ite_true] at hw ⊢
      rw [show h+a+1=h+1+a by omega]
      exact ih hw
    · have hfalse : isUp l = false := Bool.eq_false_iff.mpr hl
      simp only [walkHeight,hfalse,Bool.false_eq_true,ite_false] at hw ⊢
      cases h with
      | zero => simp at hw
      | succ h =>
        rw [show h.succ + a = (h+a).succ by omega]
        exact ih hw

/-- If a suffix starting strictly above ground touches ground, its first
ground contact is unique and is a down step. The preceding word is a
walk at one lower altitude that ends at zero. -/
theorem first_contact_exists (w : List PopLetter) (h : ℕ)
    (hw : walkHeight (h+1) w = some 0) :
    ∃ middle d rest, w = middle ++ d :: rest ∧ isUp d = false ∧
      walkHeight h middle = some 0 ∧ walkHeight 0 rest = some 0 := by
  induction w generalizing h with
  | nil => simp [walkHeight] at hw
  | cons l w ih =>
    by_cases hl : isUp l = true
    · have hh : walkHeight (h+1+1) w = some 0 := by simpa [walkHeight,hl] using hw
      obtain ⟨mid,d,rest,he,hdown,hm,hr⟩ := ih (h+1) hh
      refine ⟨l::mid,d,rest,?_ ,hdown,?_,hr⟩
      · simp [he]
      · simpa [walkHeight,hl] using hm
    · have hf : isUp l = false := Bool.eq_false_iff.mpr hl
      cases h with
      | zero =>
        exact ⟨[],l,w,rfl,hf,rfl,by simpa [walkHeight,hf] using hw⟩
      | succ h =>
        have hh : walkHeight (h+1) w = some 0 := by simpa [walkHeight,hf] using hw
        obtain ⟨mid,d,rest,he,hdown,hm,hr⟩ := ih h hh
        refine ⟨l::mid,d,rest,?_ ,hdown,?_,hr⟩
        · simp [he]
        · simpa [walkHeight,hf] using hm

theorem first_return_exists (w : List PopLetter) (hne : w ≠ [])
    (hw : walkHeight 0 w = some 0) :
    ∃ u middle d rest, w = u :: (middle ++ d :: rest) ∧ isUp u = true ∧ isUp d = false ∧
      walkHeight 0 middle = some 0 ∧ walkHeight 0 rest = some 0 := by
  cases w with
  | nil => contradiction
  | cons u w =>
    have hu : isUp u = true := by
      by_contra hf
      have hh : isUp u = false := Bool.eq_false_iff.mpr hf
      simp [walkHeight,hh] at hw
    obtain ⟨mid,d,rest,he,hdown,hm,hr⟩ := first_contact_exists w 0
      (by simpa [walkHeight,hu] using hw)
    exact ⟨u,mid,d,rest,congrArg (u :: ·) he,hu,hdown,hm,hr⟩

/-- The first down-step reaching height zero is determined by the word.
This statement deliberately does not require the suffix to end at zero. -/
theorem first_contact_unique (h : ℕ) {m₁ m₂ r₁ r₂ : List PopLetter} {d₁ d₂ : PopLetter}
    (hword : m₁ ++ d₁ :: r₁ = m₂ ++ d₂ :: r₂)
    (hd₁ : isUp d₁ = false) (hd₂ : isUp d₂ = false)
    (hm₁ : walkHeight h m₁ = some 0) (hm₂ : walkHeight h m₂ = some 0) :
    m₁ = m₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  induction m₁ generalizing h m₂ with
  | nil =>
    have hh : h = 0 := Option.some.inj hm₁
    subst h
    cases m₂ with
    | nil =>
      obtain ⟨hd,hr⟩ := List.cons.inj hword
      exact ⟨rfl,hd,hr⟩
    | cons l m₂ =>
      obtain ⟨rfl,_⟩ := List.cons.inj hword
      simp [walkHeight,hd₁] at hm₂
  | cons l m₁ ih =>
    cases m₂ with
    | nil =>
      have hh : h = 0 := Option.some.inj hm₂
      subst h
      obtain ⟨rfl,_⟩ := List.cons.inj hword
      simp [walkHeight,hd₂] at hm₁
    | cons l₂ m₂ =>
      obtain ⟨rfl,ht⟩ := List.cons.inj hword
      by_cases hl : isUp l = true
      · obtain ⟨rfl,rfl,rfl⟩ := ih (h+1) ht
          (by simpa [walkHeight,hl] using hm₁) (by simpa [walkHeight,hl] using hm₂)
        exact ⟨rfl,rfl,rfl⟩
      · have hf : isUp l = false := Bool.eq_false_iff.mpr hl
        cases h with
        | zero => simp [walkHeight,hf] at hm₁
        | succ h =>
          obtain ⟨rfl,rfl,rfl⟩ := ih h ht
            (by simpa [walkHeight,hf] using hm₁) (by simpa [walkHeight,hf] using hm₂)
          exact ⟨rfl,rfl,rfl⟩

/-- Concatenating the four first-return pieces gives an excursion. -/
theorem first_return_join {u d : PopLetter} {m r : List PopLetter}
    (hu : isUp u = true) (hd : isUp d = false)
    (hm : walkHeight 0 m = some 0) (hr : walkHeight 0 r = some 0) :
    walkHeight 0 (u :: (m ++ d :: r)) = some 0 := by
  have hh : walkHeight 1 m = some 1 := walkHeight_shift 1 m hm
  simp [walkHeight_append,walkHeight,hu,hd,hh,hr]

/-- A walk beginning above zero either stays above zero and can be
shifted down, or has a unique first contact followed by a ground walk. -/
theorem first_contact_or_shift (w : List PopLetter) (h e : ℕ)
    (hw : walkHeight (h+1) w = some e) :
    (∃ b, e = b+1 ∧ walkHeight h w = some b) ∨
    (∃ middle d rest, w = middle ++ d :: rest ∧ isUp d = false ∧
      walkHeight h middle = some 0 ∧ walkHeight 0 rest = some e) := by
  induction w generalizing h with
  | nil =>
    exact Or.inl ⟨h,(Option.some.inj hw).symm,rfl⟩
  | cons l w ih =>
    by_cases hl : isUp l = true
    · have hh : walkHeight (h+1+1) w = some e := by simpa [walkHeight,hl] using hw
      rcases ih (h+1) hh with ⟨b,hb,hb'⟩ | ⟨m,d,r,hr,hd,hm,he⟩
      · exact Or.inl ⟨b,hb,by simpa [walkHeight,hl] using hb'⟩
      · exact Or.inr ⟨l::m,d,r,by simp [hr],hd,by simpa [walkHeight,hl] using hm,he⟩
    · have hf : isUp l = false := Bool.eq_false_iff.mpr hl
      cases h with
      | zero => exact Or.inr ⟨[],l,w,rfl,hf,rfl,by simpa [walkHeight,hf] using hw⟩
      | succ h =>
        have hh : walkHeight (h+1) w = some e := by simpa [walkHeight,hf] using hw
        rcases ih h hh with ⟨b,hb,hb'⟩ | ⟨m,d,r,hr,hd,hm,he⟩
        · exact Or.inl ⟨b,hb,by simpa [walkHeight,hf] using hb'⟩
        · exact Or.inr ⟨l::m,d,r,by simp [hr],hd,by simpa [walkHeight,hf] using hm,he⟩

set_option maxHeartbeats 1000000 in
/-- Every unfinished prefix splits at its last departure: an excursion
followed by an up step and a shifted ground prefix. -/
theorem last_departure_exists (w : List PopLetter) {e : ℕ} (he : 0 < e)
    (hw : walkHeight 0 w = some e) :
    ∃ m u r, w = m ++ u :: r ∧ walkHeight 0 m = some 0 ∧
      isUp u = true ∧ walkHeight 0 r = some (e-1) := by
  cases w with
  | nil =>
    have hh : 0 = e := Option.some.inj hw
    omega
  | cons u w =>
    have hu : isUp u = true := by
      by_contra hf
      have hh : isUp u = false := Bool.eq_false_iff.mpr hf
      simp [walkHeight,hh] at hw
    have hh : walkHeight 1 w = some e := by simpa [walkHeight,hu] using hw
    rcases first_contact_or_shift w 0 e hh with ⟨b,hb,hb'⟩ | ⟨m,d,r,hr,hd,hm,her⟩
    · refine ⟨[],u,w,rfl,rfl,hu,?_⟩
      simpa [hb] using hb'
    · obtain ⟨m',u',r',hr',hm',hu',hu''⟩ := last_departure_exists r he her
      let x := u :: (m ++ [d])
      have hx : walkHeight 0 x = some 0 := by
        exact first_return_join hu hd hm (r := []) rfl
      refine ⟨x ++ m',u',r',?_,?_,hu',hu''⟩
      · have e₁ : u :: w = x ++ r := by
          simp [x, hr]
        rw [e₁,hr',List.append_assoc]
      · simp [walkHeight_append,hx,hm']
termination_by w.length
decreasing_by
  simp_all [List.length_append]
  omega

theorem successful_prefix {v w : List PopLetter} {h e : ℕ}
    (hp : v <+: w) (hw : walkHeight h w = some e) :
    ∃ b, walkHeight h v = some b := by
  obtain ⟨r,hr⟩ := hp
  rw [← hr,walkHeight_append] at hw
  cases hh : walkHeight h v with
  | none => simp [hh] at hw
  | some b => exact ⟨b,rfl⟩

theorem last_departure_maximal {m r p : List PopLetter} {u : PopLetter} {e : ℕ}
    (hm : walkHeight 0 m = some 0) (hu : isUp u = true)
    (hr : walkHeight 0 r = some e) (hp : p <+: m ++ u :: r)
    (hp0 : walkHeight 0 p = some 0) : p.length ≤ m.length := by
  by_contra! h
  have hh : m ++ [u] <+: m ++ u :: r := ⟨r,by simp⟩
  have hf : m ++ [u] <+: p := List.prefix_of_prefix_length_le hh hp (by simp; omega)
  obtain ⟨z,hz⟩ := hf
  have hzp : z <+: r := by
    rw [← hz,List.append_assoc,List.singleton_append,List.prefix_append_right_inj,
      List.cons_prefix_cons] at hp
    exact hp.2
  obtain ⟨b,hb⟩ := successful_prefix hzp hr
  have hs : walkHeight 1 z = some (b+1) := walkHeight_shift 1 z hb
  rw [← hz,List.append_assoc,List.singleton_append,walkHeight_append,hm] at hp0
  have HT : walkHeight 0 (u :: z) = some (b+1) := by simpa [walkHeight,hu] using hs
  change walkHeight 0 (u :: z) = some 0 at hp0
  rw [HT] at hp0
  have HE := Option.some.inj hp0
  omega

theorem last_departure_unique {m₁ m₂ r₁ r₂ : List PopLetter} {u₁ u₂ : PopLetter} {b₁ b₂ : ℕ}
    (he : m₁ ++ u₁ :: r₁ = m₂ ++ u₂ :: r₂)
    (hm₁ : walkHeight 0 m₁ = some 0) (hm₂ : walkHeight 0 m₂ = some 0)
    (hu₁ : isUp u₁ = true) (hu₂ : isUp u₂ = true)
    (hr₁ : walkHeight 0 r₁ = some b₁) (hr₂ : walkHeight 0 r₂ = some b₂) :
    m₁ = m₂ ∧ u₁ = u₂ ∧ r₁ = r₂ := by
  have hp₁ : m₁ <+: m₂ ++ u₂ :: r₂ := ⟨u₁ :: r₁,he⟩
  have hp₂ : m₂ <+: m₁ ++ u₁ :: r₁ := ⟨u₂ :: r₂,he.symm⟩
  have h₁ := last_departure_maximal hm₂ hu₂ hr₂ hp₁ hm₁
  have h₂ := last_departure_maximal hm₁ hu₁ hr₁ hp₂ hm₂
  have hlen := le_antisymm h₁ h₂
  obtain ⟨rfl,ht⟩ := List.append_inj he hlen
  obtain ⟨rfl,rfl⟩ := List.cons.inj ht
  exact ⟨rfl,rfl,rfl⟩

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries RatFunc LaurentSeries
namespace KiwiLean.Wave13_4
open PopState

def upCount (w : List PopLetter) : ℕ := w.countP isUp

theorem upCount_append (u v : List PopLetter) : upCount (u ++ v) = upCount u + upCount v :=
  List.countP_append ..

theorem walk_length_identity {h e : ℕ} (w : List PopLetter)
    (hw : walkHeight h w = some e) : w.length + e = 2 * upCount w + h := by
  induction w generalizing h with
  | nil =>
    have hh : h = e := Option.some.inj hw
    simp [upCount,hh]
  | cons l w ih =>
    by_cases hl : isUp l = true
    · have hp : walkHeight (h+1) w = some e := by simpa [walkHeight,hl] using hw
      have hh := ih hp
      unfold upCount at hh
      simp only [List.length_cons,upCount,List.countP_cons,hl,ite_true]
      omega
    · have hl' : isUp l = false := Bool.eq_false_iff.mpr hl
      cases h with
      | zero => simp [walkHeight,hl'] at hw
      | succ h =>
        have hp : walkHeight h w = some e := by simpa [walkHeight,hl'] using hw
        have hh := ih hp
        unfold upCount at hh
        simp only [List.length_cons,upCount,List.countP_cons,hl',Bool.false_eq_true,ite_false]
        omega

noncomputable def wordsAtLength (l : ℕ) : Finset (List PopLetter) :=
  Finset.univ.image (List.ofFn : (Fin l → PopLetter) → List PopLetter)

theorem mem_wordsAtLength (l : ℕ) (w : List PopLetter) :
    w ∈ wordsAtLength l ↔ w.length = l := by
  classical
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst l
    exact Finset.mem_image.mpr ⟨fun i => w.get i,Finset.mem_univ _, List.ofFn_get w⟩

noncomputable def groundWords (n : ℕ) : Finset (List PopLetter) :=
  (range (2*n+1)).biUnion wordsAtLength

theorem mem_groundWords (n : ℕ) (w : List PopLetter) :
    w ∈ groundWords n ↔ w.length ≤ 2*n := by
  classical
  rw [groundWords,Finset.mem_biUnion]
  constructor
  · rintro ⟨l,hl,hw⟩
    rw [mem_wordsAtLength] at hw
    exact hw.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  · intro h
    exact ⟨w.length,Finset.mem_range.mpr (Nat.lt_succ_of_le h),(mem_wordsAtLength _ _).mpr rfl⟩

/-- All words of the given up degree that run between the stated automaton
states and end at ground (excursions) or arbitrary height (prefixes). -/
noncomputable def countWords {k : ℕ} (excursion : Bool) (n : ℕ)
    (s t : PopState k) : Finset (List PopLetter) := by
  classical
  exact (groundWords n).filter (fun w => upCount w = n ∧ popRun s w = some t ∧
    if excursion then walkHeight 0 w = some 0 else (walkHeight 0 w).isSome)

theorem mem_countWords_iff {k : ℕ} (e : Bool) (n : ℕ) (s t : PopState k) (w : List PopLetter) :
    w ∈ countWords e n s t ↔ upCount w = n ∧ popRun s w = some t ∧
      (if e then walkHeight 0 w = some 0 else (walkHeight 0 w).isSome) := by
  classical
  rw [countWords,Finset.mem_filter, mem_groundWords, and_iff_right_of_imp]
  rintro ⟨hn,_,hw⟩
  have H : ∃ f, walkHeight 0 w = some f := by
    cases e
    · cases h : walkHeight 0 w with
      | none => simp [h] at hw
      | some f => exact ⟨f,rfl⟩
    · exact ⟨0,hw⟩
  obtain ⟨f,hf⟩ := H
  have hh := walk_length_identity w hf
  omega

theorem zero_up_word {w : List PopLetter} {h : ℕ}
    (hu : upCount w = 0) (hw : walkHeight 0 w = some h) : w = [] := by
  have hh := walk_length_identity w hw
  exact List.length_eq_zero_iff.mp (by omega)

theorem countWords_zero {k : ℕ} (e : Bool) (s t : PopState k) :
    (countWords e 0 s t).card = if s = t then 1 else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl]
    have H : countWords e 0 s s = {[]} := by
      ext w
      rw [mem_countWords_iff,Finset.mem_singleton]
      constructor
      · rintro ⟨hn,_,hh⟩
        cases e
        · cases ht : walkHeight 0 w with
          | none => simp [ht] at hh
          | some f => exact zero_up_word hn ht
        · exact zero_up_word hn hh
      · rintro rfl
        cases e <;> simp [upCount,popRun,walkHeight]
    simp [H]
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn,hr,hh⟩ := (mem_countWords_iff e 0 s t w).mp hw
    have H : w = [] := by
      cases e
      · cases ht : walkHeight 0 w with
        | none => simp [ht] at hh
        | some f => exact zero_up_word hn ht
      · exact zero_up_word hn hh
    subst w
    exact h (Option.some.inj hr)

noncomputable def actualTransfer {k : ℕ} (excursion : Bool) :
    Matrix (PopState k) (PopState k) ℚ⟦X⟧ :=
  fun i j => PowerSeries.mk (fun n => ((countWords excursion n i j).card : ℚ))

noncomputable def transitionMatrix (k : ℕ) (up : Bool) :
    Matrix (PopState k) (PopState k) ℚ := by
  classical
  exact fun i j => ((Finset.univ.filter
      (fun l : PopLetter => isUp l = up ∧ popStep i l = some j)).card : ℚ)

noncomputable def rankedTransferGF (k : ℕ) : ℚ⟦X⟧ := by
  classical
  let P := (transferPair (transitionMatrix k true) (transitionMatrix k false)).2
  exact ∑ j ∈ (Finset.univ : Finset (PopState k)).filter (fun j => accepts j = true), P initial j

set_option maxHeartbeats 1500000 in
/-- The finite-state transfer expression itself is algebraic at every
positive depth. Equating it to actual inversion-sequence counts is a
separate combinatorial theorem, not assumed in this statement. -/
theorem rankedTransferGF_algebraic (k : ℕ) :
    IsAlgebraic (RatFunc ℚ) (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (rankedTransferGF k)) := by
  classical
  obtain ⟨he,hp⟩ := transferPair_spec (transitionMatrix k true) (transitionMatrix k false)
  exact accepted_transfer_series_algebraic _ _ _ _ he hp _ _

end KiwiLean.Wave13_4
