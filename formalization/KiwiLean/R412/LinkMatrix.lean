import KiwiLean.R412.RulerPack
import KiwiLean.R412.SuppressionQuotient

/-!
# R412: the sparse coupling rows (5)

For each ordered pair test stay and each single oriented link.
The path reduction then proves the whole cutoff family. Tests
charge one occurrence of an edge variable per chart position,
so repetitions and endpoint substitutions are literal.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X B L E : Type*} {m b : ℕ}

def localRoute : Option L → Route L
  | none => .stay
  | some e => .single e

theorem local_choice [Fintype L] [DecidableEq L] {A : Atlas X B L} {x y : X}
    {o : Option L} (h : A.path x y (localRoute o)) :
    localRoute o ∈ A.choices x y := by
  refine mem_filter.mpr ⟨(Route.mem_candidates _).mpr ?_,h⟩
  cases o <;> simp [localRoute,Route.length]

def legList (g : E → X → X → Fin m) (P : Parts X E) :=
  (univ : Finset (Fin P.n)).toList.map (fun i => g (P.edge i) (P.src i) (P.dst i))

def legCost (f : E → X → X → ℝ) (P : Parts X E) :=
  ∑ i, f (P.edge i) (P.src i) (P.dst i)

theorem legList_cost (g : E → X → X → Fin m) (P : Parts X E) (w : Fin m → ℝ) :
    cost w (legList g P) = legCost (fun e x y => w (g e x y)) P := by
  simp [cost,legList,legCost,List.map_map,sum_map_toList,Function.comp_def]

def Coupled (A : Atlas X B L) (Q : X → X → Route L → Parts X E)
    (d : X → X → ℝ) (f : E → X → X → ℝ) :=
  ∀ x y o, A.path x y (localRoute o) → d x y ≤ legCost f (Q x y (localRoute o))

namespace Tests

variable (A : Atlas X B L) (Q : X → X → Route L → Parts X E)
  (d : X → X → Fin m) (g : E → X → X → Fin m)

def links : Tests (X × X × Option L) m :=
  fun p => guard (A.path p.1 p.2.1 (localRoute p.2.2))
    ⟨[d p.1 p.2.1],legList g (Q p.1 p.2.1 (localRoute p.2.2)),0⟩

theorem holds_links (w : Fin m → ℝ) :
    (links A Q d g).Holds w ↔
      Coupled A Q (fun x y => w (d x y)) (fun e x y => w (g e x y)) := by
  simp only [links,Holds,Prod.forall,valid_guard]
  simp only [SparseRow.valid,legList_cost,sub_nonpos,Rat.cast_zero,Coupled]
  simp [cost]

theorem short_links
    (hl : ∀ x y o, A.path x y (localRoute o) → (Q x y (localRoute o)).n+1 ≤ 2^b) :
    (links A Q d g).ShortRows b := by
  rintro ⟨x,y,o⟩
  by_cases h : A.path x y (localRoute o)
  · apply short_guard
    exact ⟨by simpa [legList,add_comm] using hl x y o h,Short.zero⟩
  · simp only [links,guard,ite_eq_right h]
    exact ⟨Nat.zero_le _,Short.zero⟩

end Tests

variable {A : Atlas X B L} {Q : X → X → Route L → Parts X E} {d : X → X → ℝ}

theorem Coupled.localRows [Fintype L] [DecidableEq L] {H : LocalMetric A}
    {M : E → PseudoMetricSpace X} (h : Coupled A Q d (fun e => pdist (M e)))
    (hr : ∀ x y p, p ∈ A.choices x y → H.chart.cost x y p = (Q x y p).cost M / 1) :
    H.LocalRows d := by
  have he (x y : X) (o : Option L) (hp : A.path x y (localRoute o)) :
      d x y ≤ H.chart.cost x y (localRoute o) := by
    rw [hr x y _ (local_choice hp),div_one]
    exact h x y o hp
  exact ⟨fun x y hp => he x y none hp,fun x y e hp => he x y (some e) hp⟩

theorem coupled_of_traces {Y : Type*} [MetricSpace Y] {D s : ℝ} {G : SimpleGraph X}
    {T : Host Y E} {C : E → ProjectionAxis X D} {F : Interpolation G Y}
    (hs : 0 < s) (h : ∀ x y o, A.path x y (localRoute o) →
      (Q x y (localRoute o)).Traces T C (F.send x) (F.send y)) :
    Coupled A Q (F.sigma s) (fun e => pdist ((C e).metric hs)) :=
  fun x y o hp => (h x y o hp).dominate hs

end KiwiLean.R412.Adaptive
