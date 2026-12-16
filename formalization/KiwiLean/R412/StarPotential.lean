import KiwiLean.R412.Potential

/-!
# R412: the signed projection potential on a single cluster

For each host potential add its values on the short projections and
the outgoing long projections. Comparing these sums at two labels
is exactly the signed balance of the corresponding word. Removing
an outgoing link removes precisely that term.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Adaptive

variable {X E Y : Type*} [MetricSpace Y] {D : ℝ} (T : Host Y E)
  (C : E → ProjectionAxis X D) (φ : Y → ℝ)

namespace ChartWord

def changeAt (p : E × X × X) :=
  φ (Parts.position T C p.1 p.2.2)-φ (Parts.position T C p.1 p.2.1)

def flow (w : ChartWord X E) := (w.map (changeAt T C φ)).sum

theorem flow_append (w z : ChartWord X E) :
    (w ++ z).flow T C φ = w.flow T C φ + z.flow T C φ := by
  simp [flow]

theorem balances_iff (w : ChartWord X E) (u v : Y) :
    w.parts.Balances T C u v ↔ ∀ φ : Y → ℝ, w.flow T C φ = φ v-φ u := by
  unfold Parts.Balances
  apply forall_congr'
  intro ψ
  change (ψ v-ψ u = ∑ i, changeAt T C ψ (w.get i)) ↔ _
  rw [← List.sum_ofFn]
  change (ψ v-ψ u = (List.ofFn (changeAt T C ψ ∘ w.get)).sum) ↔ _
  rw [← List.map_ofFn,List.ofFn_get]
  exact eq_comm

end ChartWord

namespace StarPlan

variable {B L : Type*} {A : Atlas X B L} (P : StarPlan A E)

def place (e : E) (x : X) := Parts.position T C e (P.project e x)

def portion (c : B) (U : Finset L) (x : X) :=
  (∑ e ∈ P.short c, φ (P.place T C e x)) + ∑ l ∈ U, φ (P.place T C (P.long l) x)

theorem flow_leg (e : E) (x y : X) :
    ChartWord.flow T C φ [P.leg e x y] = φ (P.place T C e y)-φ (P.place T C e x) := by
  simp [ChartWord.flow,ChartWord.changeAt,leg,place]

theorem flow_block (c : B) (U : Finset L) (x y : X) :
    (P.block c U x y).flow T C φ = P.portion T C φ c U y - P.portion T C φ c U x := by
  simp only [block,shortWord,List.map_append,List.sum_append,ChartWord.flow,List.map_map,
    sum_map_toList,Function.comp_def,ChartWord.changeAt,leg,portion,place,sum_sub_distrib]
  ring

variable [Fintype L] [DecidableEq L]

def potential (c : B) (x : X) := P.portion T C φ c (StarData.outgoing A c) x

theorem potential_split (e : L) (x : X) :
    P.potential T C φ (A.graph.src e) x =
      P.portion T C φ (A.graph.src e) ((StarData.outgoing A (A.graph.src e)).erase e) x +
        φ (P.place T C (P.long e) x) := by
  unfold potential portion
  rw [add_assoc,sum_erase_add _ _ (by simp [StarData.outgoing])]

theorem flow_side (e : L) (x y : X) :
    (P.side e x y).flow T C φ =
      P.potential T C φ (A.graph.src e) y - P.potential T C φ (A.graph.src e) x -
      (φ (P.place T C (P.long e) y)-φ (P.place T C (P.long e) x)) := by
  rw [side,P.flow_block,P.potential_split,P.potential_split T C φ e x]
  ring

end StarPlan
end KiwiLean.R412
