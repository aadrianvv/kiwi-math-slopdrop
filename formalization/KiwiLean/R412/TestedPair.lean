import KiwiLean.R412.ReverseLegs
import KiwiLean.R412.LegSigns

/-!
# R412: the exact pair condition used in (8)

An auxiliary endpoint or a remote comparison in any leg suffices.
The side tests give a sign witness for every other leg. Both
endpoints are in the same level's actual mask if this comparison
costs at most λ, also for repeated interior base edge names.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} {N : ℕ} (S : Sheet X I B L E N)

def gap (P : Parts X E) :=
  ∃ k : Fin P.n, 10000*S.D ≤ |(S.ruler (P.edge k)).ρ (P.src k)-(S.ruler (P.edge k)).ρ (P.dst k)|

def tested (aux : X → Prop) (x z : X) (p : Route L) := aux x ∨ aux z ∨ S.gap (S.parts x z p)

variable [Fintype L] [DecidableEq L] {S} {V : StarPlan S.atlas E} {x z : X} {p : Route L}
  {aux : X → Prop} {b : ℝ}

theorem gap.back (h : S.parts = V.parts) (hp : S.atlas.path x z p)
    (hg : S.gap (S.parts x z p)) : S.gap (S.parts z x (S.atlas.backwards p)) := by
  rw [h] at hg ⊢
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,he,hu,hv⟩ := V.reverse_leg hp i
  exact ⟨j,by rw [he,hu,hv,abs_sub_comm]; exact hi⟩

theorem tested.legs (h : S.parts = V.parts) (H : S.Discipline aux b)
    (hp : p ∈ S.atlas.choices x z) (ht : S.tested aux x z p) :
    let P := S.parts x z p
    ∀ i : Fin P.n, (S.ruler (P.edge i)).legTest (P.src i) (P.dst i) := by
  intro P i
  rcases ht with hx|hz|⟨k,hk⟩
  · have hh := H.ends _ _ _ (S.atlas.backwards_choice hp) hx
    revert i
    dsimp only [P]
    rw [h] at hh ⊢
    intro i
    obtain ⟨j,he,_,hv⟩ := V.reverse_leg (mem_filter.mp hp).2 i
    have hu := hh j
    rw [he,hv] at hu
    exact .inl hu
  · exact .inr (.inl (H.ends _ _ _ hp hz i))
  · by_cases hi : i = k
    · subst k
      exact .inr (.inr hk)
    obtain ⟨s,hs,hs'⟩ := H.sides _ _ _ hp i k hi
    let R := S.ruler (P.edge k)
    have hh : 10*S.D < R.side s (P.src k) ∨ 10*S.D < R.side s (P.dst k) := by
      change 10000*S.D ≤ |R.ρ (P.src k)-R.ρ (P.dst k)| at hk
      have := R.hd
      cases s
      · simp only [Ruler.side,Bool.false_eq_true,ite_false]
        rcases le_abs.mp hk with h'|h'
        · right; linarith [(R.bounds (P.src k)).2]
        · left; linarith [(R.bounds (P.dst k)).2]
      · simp only [Ruler.side,ite_true]
        rcases le_abs.mp hk with h'|h'
        · left; linarith [(R.bounds (P.dst k)).1]
        · right; linarith [(R.bounds (P.src k)).1]
    exact hh.elim (fun h => .inl (hs h)) (fun h => .inr (.inl (hs' h)))

namespace Aligned

variable [Fintype X] {m M : ℕ} {J : S.Columns ↪ Fin m} {y : Point m}
  {C : Clock X I M N m} (O : S.Aligned J aux b y C) (j : Fin (N+1))

def rawCost (x z : X) (p : Route L) :=
  (S.parts x z p).cost (fun e => (O.chain j e).metric)

theorem cheap (hp : p ∈ S.atlas.choices x z)
    (hc : O.rawCost j x z p ≤ lam M b) (ht : aux z ∨ S.gap (S.parts x z p)) :
    x ∈ C.blocked j := by
  obtain ⟨V,_,he,hp',ha⟩ := O.exactChain j
  rw [he]
  refine mem_filter.mpr ⟨mem_univ _,z,p,hp,?_⟩
  rw [hp',ha]
  exact ⟨hc,ht⟩

include O in
theorem self_cheap (h : S.parts = V.parts) (hx : aux x) : x ∈ C.blocked j := by
  apply O.cheap j (local_choice (o := none) (x := x) (y := x) rfl) _ (.inl hx)
  rw [rawCost,h]
  simp only [localRoute]
  have hu := V.records (fun e => (O.chain j e).metric) zero_lt_one x x .stay rfl
  rw [div_one] at hu
  rw [← hu]
  exact (pdist_zero _ _).trans_le O.lam_pos.le

theorem both_cheap (h : S.parts = V.parts) (hp : p ∈ S.atlas.choices x z)
    (ht : S.tested aux x z p) (hc : O.rawCost j x z p ≤ lam M b) :
    x ∈ C.blocked j ∧ z ∈ C.blocked j := by
  have ha := (mem_filter.mp hp).2
  have hr : O.rawCost j z x (S.atlas.backwards p) ≤ lam M b := by
    rw [rawCost,h,V.reverse_cost ha,← h]
    exact hc
  constructor
  · exact ht.elim (O.self_cheap j h) (O.cheap j hp hc)
  rcases ht with hx|hz|hg
  · exact O.cheap j (S.atlas.backwards_choice hp) hr (.inl hx)
  · exact O.self_cheap j h hz
  · exact O.cheap j (S.atlas.backwards_choice hp) hr (.inr (gap.back h ha hg))

end Aligned
end KiwiLean.R412.Adaptive.Sheet
