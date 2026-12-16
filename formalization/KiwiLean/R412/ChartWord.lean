import KiwiLean.R412.StarMetrics
import KiwiLean.R412.ChartParts

/-!
# R412: the literal list of projected legs in a chart

The entries retain orientations, repetitions, endpoints and their
substitutions. A short cluster and a set of outgoing links form
the basic block. In a hop compare the crossing link directly and
the other coordinates against the corresponding gate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

abbrev ChartWord (X E : Type*) := List (E × X × X)

namespace ChartWord

variable {X E : Type*} (w : ChartWord X E) (g : E → PseudoMetricSpace X)

def parts : Parts X E :=
  ⟨w.length,fun i => (w.get i).1,fun i => (w.get i).2.1,fun i => (w.get i).2.2⟩

def cost := (w.map (fun p => pdist (g p.1) p.2.1 p.2.2)).sum

theorem parts_cost : w.parts.cost g = w.cost g := by
  let f (p : E × X × X) := pdist (g p.1) p.2.1 p.2.2
  change (∑ i, f (w.get i)) = (w.map f).sum
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ w.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem append_cost (u : ChartWord X E) : (w ++ u).cost g = w.cost g + u.cost g := by
  simp [cost]

end ChartWord

structure StarPlan {X B L : Type*} (A : Atlas X B L) (E : Type*) where
  short : B → Finset E
  long : L → E
  project : E → X → X
  reverse : ∀ e, long (A.rev e) = long e
  flat : ∀ e f, A.graph.src e = A.graph.src f →
    project (long e) (A.gate e) = project (long e) (A.gate f)

namespace StarPlan

variable {X B L E : Type*} {A : Atlas X B L} (P : StarPlan A E)

def leg (e : E) (x y : X) := (e,P.project e x,P.project e y)

def shortWord (c : B) (x y : X) : ChartWord X E :=
  (P.short c).toList.map (fun t => P.leg t x y)

def block (c : B) (links : Finset L) (x y : X) : ChartWord X E :=
  P.shortWord c x y ++ links.toList.map (fun t => P.leg (P.long t) x y)

variable [Fintype L] [DecidableEq L]

def side (e : L) (x y : X) :=
  P.block (A.graph.src e) ((StarData.outgoing A (A.graph.src e)).erase e) x y

def staying (x y : X) :=
  P.block (A.tag x) (StarData.outgoing A (A.tag x)) x y

def hop (e : L) (x y : X) :=
  P.side e x (A.gate e) ++ [P.leg (P.long e) x y] ++ P.side (A.rev e) (A.head e) y

def start (e : L) (x : X) :=
  P.side e x (A.gate e) ++ [P.leg (P.long e) x (A.head e)]

def stop (e : L) (y : X) :=
  [P.leg (P.long e) (A.gate e) y] ++ P.side (A.rev e) (A.head e) y

def turn (e f : L) := P.shortWord (A.graph.dst e) (A.head e) (A.gate f)

def middle : L → List L → L → ChartWord X E
  | e,[],f => P.turn e f
  | e,t::p,f => P.turn e t ++ [P.leg (P.long t) (A.gate t) (A.head t)] ++ middle t p f

def word (x y : X) : Route L → ChartWord X E
  | .stay => P.staying x y
  | .single e => P.hop e x y
  | .many e p f => P.start e x ++ P.middle e p f ++ P.stop f y

def parts (x y : X) (p : Route L) := (P.word x y p).parts

end StarPlan
end KiwiLean.R412
