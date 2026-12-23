import KiwiLean.R412.SearchSheetPermutation
import KiwiLean.R412.AlignedRadial

/-! Read full directional chains, not just individual coordinates, after
changing the numbering of a single successful LP trial. The actual controls,
suppression mask and price metrics are unchanged. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 150000
noncomputable section

namespace KiwiLean.R412.Bump.ChartLayer
open Adaptive Threshold Parameters
variable {X I B L E : Type*} [Fintype L] [DecidableEq L]
  {A : Atlas X B L} {n : E→ℕ} {D b K : ℝ} {a : X→Prop} {S : E→Finset X} {W : Family I X}
  {s : ℝ} {M : ℕ} {d f : X→X→ℝ} (V : ChartLayer A n D b K a S W s M d)

def withDistance (eq : f=d) : ChartLayer A n D b K a S W s M f :=
  { V with localRows:=eq.symm ▸ V.localRows }

theorem controls_withDistance {π : PseudoMetricSpace X} (P : V.Controls π) (eq : f=d) :
    (V.withDistance eq).Controls π := by cases eq;exact P
end KiwiLean.R412.Bump.ChartLayer

namespace KiwiLean.R412.Adaptive.Ruler.Legal
open Threshold
variable {X I : Type*} {n : ℕ} {D : ℝ} {R : Ruler X n D} {A : Family I X} {s K : ℝ}
  {d f : X→X→ℝ} {v w : Fin (n+1)→X→ℝ}

theorem chain_congr (p : R.Legal A d v s K) (q : R.Legal A f w s K)
    (e : d=f) (h : v=w) : p.chain=q.chain := by cases e;cases h;rfl
end KiwiLean.R412.Adaptive.Ruler.Legal

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters
variable {X I B L E : Type*} {N M m n : ℕ} [Fintype X] [Fintype L] [DecidableEq L]
  {S : Sheet X I B L E N} (J : S.Columns ≃ Fin m) (K : S.Columns ≃ Fin n) {y : Point m}
  {a : X→Prop} {b : ℝ} {C : Clock X I M N m} (O : S.Aligned J.toEmbedding a b y C)

include O in
theorem clockReads : C.coor.SameReads C.values (S.coor K.toEmbedding) (S.movePoint J K y) := by
  rw [O.values,O.coor];exact S.move_coorReads J K y

def movedClock : Clock X I M N n := C.readdress (S.coor K.toEmbedding) (S.movePoint J K y) (O.clockReads J K)

theorem move (hy : (S.matrix J.toEmbedding).feasible y) :
    S.Aligned K.toEmbedding a b (S.movePoint J K y) (O.movedClock J K) := by
  let d := S.coor K.toEmbedding
  let z := S.movePoint J K y
  let H := O.clockReads J K
  let Q := S.feasible K.toEmbedding (S.move_feasible J K y hy)
  refine ⟨⟨rfl,O.vertices,rfl,O.labels,O.K_eq,O.b_eq,O.scales,C.readdress_input d z H O.input,
    C.readdress_volume d z H O.volume,?_⟩,Q,?_⟩
  · intro j
    obtain ⟨V,h,hb,hp,hv⟩:= O.layers j
    let e := S.move_base J K y j
    refine ⟨V.withDistance e,V.controls_withDistance h e,hb,hp,fun k => ?_⟩
    have u:=hv k
    exact ⟨u.1.trans (S.move_dist J K y j k).symm,u.2.trans (S.move_scalar J K y j k).symm⟩
  · intro j
    obtain ⟨V,h,hb,hp,hv⟩:= O.exactChain j
    let e := S.move_base J K y j
    refine ⟨V.withDistance e,V.controls_withDistance h e,hb,hp,funext fun k => ?_⟩
    exact (congrFun hv k).trans ((O.valid.directions j k).chain_congr (Q.directions j k)
      (S.move_dist J K y j k).symm (S.move_scalar J K y j k).symm)

theorem moved_chain (hy : (S.matrix J.toEmbedding).feasible y) (j : Fin (N+1)) (e : E) :
    (O.move J K hy).chain j e = O.chain j e :=
  ((O.move J K hy).valid.directions j e).chain_congr _ (S.move_dist J K y j e) (S.move_scalar J K y j e)

theorem moved_vector (hy : (S.matrix J.toEmbedding).feasible y) :
    (O.move J K hy).vector=O.vector := by
  funext t e
  cases t with
  | none => rfl
  | some j =>
    change (O.move J K hy).metric j e=O.metric j e
    unfold metric
    rw [O.moved_chain J K hy]

theorem moved_delta [DecidableEq X] (W : History X M) (h : ℕ) :
    (O.movedClock J K).delta W h=C.delta W h := C.readdress_delta _ _ _ W h

theorem moved_joint [DecidableEq X] {W : History X M} {P : StarPlan S.atlas E} {D : PseudoMetricSpace X}
    (hy : (S.matrix J.toEmbedding).feasible y) (h : P.Joint O.vector b (C.delta W N) D) :
    P.Joint (O.move J K hy).vector b ((O.movedClock J K).delta W N) D := by
  rw [O.moved_vector J K hy,O.moved_delta J K W N];exact h

#print axioms move
#print axioms moved_joint
end KiwiLean.R412.Adaptive.Sheet.Aligned
