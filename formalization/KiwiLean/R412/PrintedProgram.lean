import KiwiLean.R412.PrintGaps
import KiwiLean.R412.GreedyLane

/-!
# R412: the complete postprocessing program

From the same finite tape and numerical tables as the grid test,
produce a list of labels for each base edge and then an actual
list of vertices and lengths on every socket. Existence witnesses
for anchors, tours and subdivisions are not program inputs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Perturbation.Exact
open Bump Bump.Exact Adaptive Adaptive.ExactLP Routing

structure Blueprint (X E A F Y : Type*) where
  port : E → X → Bool
  name : A → Name X E
  picks : List A
  left : E → X
  right : E → X
  closed : E → Bool
  edges : List E
  piece : E → F
  src : F → (X ⊕ Y)
  dst : F → (X ⊕ Y)
  d : X → X → ℕ
  size : ℕ

namespace Blueprint

variable {X I E A F Y Λ L ι : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype Λ] [Fintype ι] [DecidableEq ι] [DecidableEq F] {M N m l k T t : ℕ} {n : E → ℕ}
    (J : Blueprint X E A F Y) (Z : Menu X I E Λ) (B : Tables X I L E N m n)

def orders (a : Accepted X E M m l k) (e : E) :=
  let Z₀ := a.display J.port J.name J.picks
  let U := 10*B.b^2*a.report.S.amp*(ampScale Z.Δ M)
  (Lane.ofDisplay Z₀ B.vertices U e (J.left e) (J.right e) (J.closed e)).greedy J.d

def result (a : Accepted X E M m l k) :=
  Frame.render J.edges J.piece J.src J.dst J.closed J.d J.size (J.orders Z B a)

def solve (P : System ι m) (o : List ι) (b : ℕ) (x : X) (hm : 0 < M)
    (u : Supply X E M N m l k T t) :=
  (Z.run B P o b x hm u).map (J.result Z B)

variable (P : System ι m) (o : List ι) (b : ℕ) (x : X) (hm : 0 < M)
    (u : Supply X E M N m l k T t)

theorem solve_none :
    J.solve Z B P o b x hm u = none ↔ Z.run B P o b x hm u = none :=
  Option.map_eq_none_iff

theorem solve_some (s : Frame (X ⊕ Y) F) :
    J.solve Z B P o b x hm u = some s ↔
      ∃ a, Z.run B P o b x hm u = some a ∧ J.result Z B a = s :=
  Option.map_eq_some_iff

#print axioms solve_some
end Blueprint
end KiwiLean.R412.Perturbation.Exact
