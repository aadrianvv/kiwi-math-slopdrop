import KiwiLean.WestDiagonal.WestGappedWords

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators
local notation "R" => Polynomial ℝ

def westMarkApartSet (p : Option Nat) (s : Finset Nat) : Prop :=
  ∀ a ∈ s, ∀ b, p=some b → (3<b → a<b) ∧ (b≤3 → b<a)

theorem westMarkApartSet.mono {p : Option Nat} {s t : Finset Nat}
    (h : westMarkApartSet p s) (ht : t ⊆ s) : westMarkApartSet p t :=
  fun a ha b hb => h a (ht ha) b hb

theorem westMarkApartSet.word {p : Option Nat} {s : Finset Nat} {w : List Nat}
    (h : westMarkApartSet p s) (hw : w∈westWordsFinset s) : westMarkApart p w :=
  fun a ha b hb => h a ((mem_westWordsFinset.mp hw).2 ▸ List.mem_toFinset.mpr ha) b hb

private theorem westWord_empty_iff {s : Finset Nat} {w : List Nat}
    (h : w∈westWordsFinset s) : w=[] ↔ s.card=0 := by
  rw [← (mem_westWordsFinset.mp h).2,Finset.card_eq_zero]
  simp

noncomputable def westGapFunctions :
    Option Nat → List Nat → List (Option Nat) → List (Nat → R)
  | p, [], [c] => [westWeightGap p none c]
  | p, m::ms, c::cs => westWeightGap p (some m) c :: westGapFunctions (some m) ms cs
  | _,_,_ => []

theorem westGappedWords_count {p : Option Nat} {ms : List Nat} {cs : List (Option Nat)}
    {s : Finset Nat} (hL : cs.length=ms.length+1)
    (hp : westMarkApartSet p s) (hm : ∀ m ∈ ms, westMarkApartSet (some m) s) :
    (∑ w ∈ westGappedWords ms cs s, westWeightFrom p w) =
      westLabelledGaps (westGapFunctions p ms cs) s := by
  classical
  induction ms generalizing p cs s with
  | nil =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hL
    simp only [westGapFunctions,westLabelledGaps,westGappedWords]
    have H (u : Finset Nat) (hu : u∈s.powerset) :
        westWeightGap p none c u.card * (if s \ u = ∅ then 1 else 0) =
          if u=s then westWeightGap p none c s.card else 0 := by
      by_cases he : u=s
      · subst u; simp
      · have he' : s\u ≠ ∅ := by
          intro h
          apply he
          exact Finset.Subset.antisymm (Finset.mem_powerset.mp hu) (Finset.sdiff_eq_empty_iff_subset.mp h)
        simp [he,he']
    rw [Finset.sum_congr rfl H]
    have HH : (∑ x ∈ s.powerset, if x=s then westWeightGap p none c s.card else 0) =
        westWeightGap p none c s.card := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro x hx hn
        simp [hn]
      · simp
    rw [HH]
    by_cases hc : westGapAccept c s.card
    · simp only [hc,ite_true,westWeightGap]
      calc
        _ = ∑ w ∈ westWordsFinset s,
              (X:R)^(if s.card=0 then westEmptyBoundary p none else westNonemptyBoundary p none) *
                (X:R)^westDescents w := by
              apply Finset.sum_congr rfl
              intro w hw
              rw [west_gap_final_weight p w (hp.word hw)]
              simp only [westWord_empty_iff hw]
        _ = _ := by rw [← Finset.mul_sum,westWordsFinset_sum]
    · simp [hc,westWeightGap]
  | cons m ms ih =>
    cases cs with
    | nil => simp at hL
    | cons c cs =>
      have hLc : cs.length=ms.length+1 := by simpa using hL
      have hMs := hm m (by simp)
      have hmS : m∉s := by
        intro h
        obtain ⟨h₁,h₂⟩ := hMs m h m rfl
        by_cases H : 3<m
        · exact Nat.lt_irrefl _ (h₁ H)
        · exact Nat.lt_irrefl _ (h₂ (by omega))
      rw [westGappedWords_sum_cons _ hmS]
      simp only [westGapFunctions,westLabelledGaps]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hc : westGapAccept c u.card
      · rw [ite_eq_left hc]
        have hU := Finset.mem_powerset.mp hu
        have hSu : s\u ⊆ s := Finset.sdiff_subset
        have HI := ih hLc (hMs.mono hSu) (fun a ha => (hm a (by simp [ha])).mono hSu)
        calc
          _ = ∑ l ∈ westWordsFinset u,
              ((X:R)^(if u.card=0 then westEmptyBoundary p (some m) else westNonemptyBoundary p (some m)) *
                (X:R)^westDescents l) *
              (∑ r ∈ westGappedWords ms cs (s\u), westWeightFrom (some m) r) := by
                apply Finset.sum_congr rfl
                intro l hl
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r hr
                rw [west_gap_split_weight l r p m ((hp.mono hU).word hl) ((hMs.mono hU).word hl)]
                simp only [westWord_empty_iff hl]
          _ = _ := by
            rw [HI,← Finset.sum_mul,← Finset.mul_sum,westWordsFinset_sum]
            simp [westWeightGap,hc]
      · simp [westWeightGap,hc]

#print axioms westGappedWords_count
end KiwiLean.Wave56_7
