import KiwiLean.R403FrameTrace
import KiwiLean.R403GreedyFrame

/-!
# R403 Part II: from reciprocal columns to the relative trace

The hypothesis is a total family of column maps, not a resolution of the
identity, an orthogonal decomposition into finite modules, or a trace.
The Greedy construction supplies the Parseval identity and the resulting
trace is normalized on every column representing a projection.
-/

open Filter Set
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

structure ColumnSystem (F H : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  alg : Subring (H →L[ℂ] H)
  closed : IsClosed (alg : Set (H →L[ℂ] H))
  adj_mem : ∀ {T}, T ∈ alg → star T ∈ alg
  pair : (F →L[ℂ] H) → H → Prop
  left : ∀ {T A a}, T ∈ alg → pair A a → pair (T ∘L A) (T a)
  square : ∀ {A a}, pair A a → A ∘L adj A ∈ alg
  swap : ∀ {A B a b}, pair A a → pair B b → ‖adj A b‖ = ‖adj B a‖

namespace ColumnSystem

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H}

structure Seeds (C : ColumnSystem F H) where
  Y : ℕ → F →L[ℂ] H
  y : ℕ → H
  col : ∀ i, C.pair (Y i) (y i)
  norm_le : ∀ i, ‖Y i‖ ≤ 1
  total : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ i v, Y i v ∈ S) → ∀ u, u ∈ S

namespace Seeds

variable (s : C.Seeds)

lemma residue_mem (n : ℕ) : Greedy.residue s.Y n ∈ C.alg := by
  induction n with
  | zero => rw [Greedy.residue]; exact C.alg.one_mem
  | succ n ih =>
    rw [Greedy.residue_succ]
    exact C.alg.sub_mem ih (C.square (C.left ih (s.col n.unpair.1)))

def vector (n : ℕ) : H := Greedy.residue s.Y n (s.y n.unpair.1)

lemma pair (n : ℕ) : C.pair (Greedy.col s.Y n) (s.vector n) :=
  C.left (s.residue_mem n) (s.col n.unpair.1)

def frame : TraceFrame ℕ F H where
  alg := C.alg
  closed := C.closed
  adj_mem := C.adj_mem
  X := Greedy.col s.Y
  x := s.vector
  parseval := Greedy.parseval s.Y s.norm_le s.total
  reciprocity := by
    intro T ht i j
    rw [C.swap (s.pair j) (C.left ht (s.pair i)),
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint]

lemma frame_pair (n : ℕ) : C.pair (s.frame.X n) (s.frame.x n) := s.pair n

/-- The diagonal of the constructed relative trace. -/
theorem normalization {A : F →L[ℂ] H} {a : H} (ha : C.pair A a)
    {P : H →L[ℂ] H} (hP : IsStarProjection P) (he : P = A ∘L adj A) :
    P ∈ s.frame.ideal.fin ∧ s.frame.ideal.tr P = ‖a‖ ^ 2 := by
  have hp : P ∈ s.frame.alg := he.symm ▸ C.square ha
  exact s.frame.projection_trace hp hP he fun i ↦ C.swap ha (s.frame_pair i)

#print axioms frame
#print axioms normalization

end Seeds
end ColumnSystem
end KiwiLean.R403
