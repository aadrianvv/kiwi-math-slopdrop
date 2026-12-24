import KiwiLean.R412.RouteReduction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

/-!
# R412 §§4–5: finite enumeration and the common minimizing route

The enumerated list depends only on the directed link alphabet. A common
shortening works for every finite family of chart sums. In particular
one can minimize the maximum, not merely each term in isolation.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412

variable {L B X I : Type*}

namespace Route

variable [Fintype L] [DecidableEq L]

/-- Every word of length at most n, by finite recursion. -/
def words (L : Type*) [Fintype L] [DecidableEq L] : ℕ → Finset (List L)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun a : L => (words L n).image (List.cons a))

theorem mem_words (n : ℕ) (p : List L) : p ∈ words L n ↔ p.length ≤ n := by
  induction n generalizing p with
  | zero => simp [words]
  | succ n ih =>
    cases p with
    | nil => simp [words]
    | cons a p => simp [words,ih]

theorem card_words (L : Type*) [Fintype L] [DecidableEq L] (n : ℕ) :
    (words L n).card ≤ (Fintype.card L + 1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    let N := Fintype.card L
    rw [words]
    have h := card_biUnion_le_card_mul (univ : Finset L)
      (fun a => (words L n).image (List.cons a)) ((N+1)^n)
      (fun _ _ => card_image_le.trans ih)
    rw [card_univ] at h
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right h 1).trans ?_)
    change N*(N+1)^n + 1 ≤ (N+1)^(n+1)
    rw [pow_succ',Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos N)) _

/-- A host-only enumeration. Invalid routes are subsequently discarded. -/
def candidates (L : Type*) [Fintype L] [DecidableEq L] : Finset (Route L) :=
  insert stay ((univ.image single) ∪
    ((univ : Finset L) ×ˢ univ).biUnion fun ef =>
      (words L (Fintype.card L)).image fun p => many ef.1 p ef.2)

theorem mem_candidates (p : Route L) :
    p ∈ candidates L ↔ p.length ≤ Fintype.card L + 2 := by
  cases p with
  | stay | single => simp [candidates,length]
  | many e s f => simp [candidates,length,mem_words]

theorem shorten_mem (p : Route L) : p.shorten ∈ candidates L :=
  (mem_candidates _).mpr (shorten_length _)

theorem card_candidates (L : Type*) [Fintype L] [DecidableEq L] :
    (candidates L).card ≤ 1 + Fintype.card L +
      (Fintype.card L)^2 * (Fintype.card L + 1)^(Fintype.card L) := by
  let N := Fintype.card L
  let singles : Finset (Route L) := univ.image single
  let manyWith (ef : L × L) := (words L N).image fun p => many ef.1 p ef.2
  have h₁ : singles.card ≤ N := card_image_le.trans (card_univ.le)
  have h₂ := card_biUnion_le_card_mul ((univ : Finset L) ×ˢ univ)
    manyWith ((N+1)^N) (fun _ _ => card_image_le.trans (card_words L N))
  rw [card_product,card_univ,← sq] at h₂
  unfold candidates
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add h₁ h₂)) 1).trans ?_)
  unfold N
  omega

end Route

variable [Fintype I] [Nonempty I]

/-- All component costs on the *same* chart. -/
noncomputable def commonMax (C : I → ChartCost X L) (x y : X) (p : Route L) : ℝ :=
  univ.sup' univ_nonempty fun i => (C i).cost x y p

theorem cost_le_commonMax (C : I → ChartCost X L) (x y : X) (p : Route L) (i : I) :
    (C i).cost x y p ≤ commonMax C x y p :=
  le_sup' (fun j => (C j).cost x y p) (mem_univ i)

theorem commonMax_le {C : I → ChartCost X L} {x y : X} {p : Route L} {d : ℝ}
    (h : ∀ i, (C i).cost x y p ≤ d) : commonMax C x y p ≤ d :=
  sup'_le _ _ (fun i _ => h i)

theorem commonMax_shorten [DecidableEq L] (C : I → ChartCost X L) (x y : X) (p : Route L) :
    commonMax C x y p.shorten ≤ commonMax C x y p :=
  commonMax_le fun i => (Route.shorten_cost (C i) x y p).trans (cost_le_commonMax C x y p i)

/-- The finite list contains a minimizer over *all* reduced routes.
No compactness, unique minimizing chart or prior length bound is assumed. -/
theorem finite_common_min [Fintype L] [DecidableEq L] (G : Links B L)
    (C : I → ChartCost X L) (x y : X) {s t : B} (h : ∃ p, Route.valid G s t p) :
    ∃ p ∈ Route.candidates L, Route.valid G s t p ∧
      ∀ q, Route.valid G s t q → commonMax C x y p ≤ commonMax C x y q := by
  classical
  let options := (Route.candidates L).filter (Route.valid G s t)
  obtain ⟨p,hp⟩ := h
  have hn : options.Nonempty := ⟨p.shorten,mem_filter.mpr
    ⟨p.shorten_mem,Route.valid_shorten hp⟩⟩
  obtain ⟨best,hb,hm⟩ := exists_min_image options (commonMax C x y) hn
  obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
  refine ⟨best,hb₁,hb₂,?_⟩
  intro q hq
  exact (hm q.shorten (mem_filter.mpr ⟨q.shorten_mem,Route.valid_shorten hq⟩)).trans
    (commonMax_shorten C x y q)

end KiwiLean.R412
