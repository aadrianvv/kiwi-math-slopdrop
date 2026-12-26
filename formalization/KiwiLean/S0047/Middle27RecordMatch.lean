import KiwiLean.S0047.Middle27SlimPredicate
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
/-- A certificate for a recorded *pair*, not just some witness on the same row. -/
theorem scan_at_record {p : List ℕ → Hint → Bool} {ls : List (List ℕ)} {hs : List Hint}
    (ok : scan p ls hs = true) {l : List ℕ} {q : Hint} (mem : (l,q) ∈ ls.zip hs) :
    p l q = true := by
  induction ls generalizing hs with
  | nil => simp at mem
  | cons a xs ih =>
    cases hs with
    | nil => simp at mem
    | cons h hs =>
      rw [scan,Bool.and_eq_true] at ok
      change (l,q) ∈ (a,h)::xs.zip hs at mem
      rcases List.mem_cons.mp mem with E|M
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
        exact ok.1
      · exact ih ok.2 M

theorem recorded_rank_gate {x y : ℕ} {hs : List Hint} {l : List ℕ} {q : Hint}
    (check : checked x y hs = true) (mem : (l,q) ∈ (suffixes 27 x y).zip hs)
    (tag : q.1 = 0) : rank3 x y l = true := by
  have H := scan_at_record (p:=pass x y) check mem
  simpa [pass,tag] using H

theorem zip_right_exact {α β : Type} (ls : List α) (hs : List β) (len : ls.length = hs.length) :
    (ls.zip hs).map Prod.snd = hs := by
  induction ls generalizing hs with
  | nil => cases hs <;> simp_all
  | cons l ls ih =>
    cases hs with
    | nil => simp at len
    | cons h hs =>
      change h :: ((ls.zip hs).map Prod.snd) = h::hs
      exact congrArg (List.cons h) (ih hs (by simpa using len))

#print axioms recorded_rank_gate
#print axioms zip_right_exact

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
