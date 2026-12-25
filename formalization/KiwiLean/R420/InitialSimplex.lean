import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Lean.Elab.Tactic.Omega

/-! A centered generic ray configuration contains a full positive simplex.
This provides a starting chamber with exactly d+1 active inequalities. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Set
set_option autoImplicit false
variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

theorem centered_hull (p : V → (Fin d → ℝ))
    (centered : ∀ L : Dual ℝ (Fin d → ℝ),
      (∀ i, 0≤L (p i)) → ∀ i, L (p i)=0) :
    (0 : Fin d → ℝ) ∈ convexHull ℝ (Set.range p) := by
  by_contra n
  have cmp := (Set.finite_range p).isCompact_convexHull (𝕜:=ℝ)
  obtain ⟨L,u,low,high⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) cmp.isClosed n
  have up : 0 < u := by simpa using low
  have ppos (i : V) : 0 < L (p i) :=
    up.trans (high _ (subset_convexHull ℝ _ (mem_range_self i)))
  have zero := centered L.toLinearMap (fun i => (ppos i).le)
  exact (ppos (Classical.choice ‹Nonempty V›)).ne' (zero _)

theorem initial_simplex (p : V → (Fin d → ℝ))
    (centered : ∀ L : Dual ℝ (Fin d → ℝ),
      (∀ i, 0≤L (p i)) → ∀ i, L (p i)=0)
    (spark : ∀ (I : Type) [Fintype I] (v : I → V), Function.Injective v →
      Fintype.card I ≤ d → LinearIndependent ℝ (p ∘ v)) :
    ∃ (I : Type) (_ : Fintype I) (v : I → V) (w : I → ℝ),
      Function.Injective v ∧ Fintype.card I = d+1 ∧ AffineIndependent ℝ (p ∘ v) ∧
      (∀ i, 0<w i) ∧ ∑ i,w i=1 ∧ ∑ i,w i • p (v i)=0 := by
  obtain ⟨I,hi,z,w,sub,ind,pos,one,zero⟩ :=
    eq_pos_convex_span_of_mem_convexHull (centered_hull p centered)
  let _ : Fintype I := hi
  choose v hv using (fun i : I => sub (mem_range_self i))
  have eq : p ∘ v = z := funext hv
  have vinj : Function.Injective v := fun i j h => ind.injective
    ((hv i).symm.trans ((congrArg p h).trans (hv j)))
  have dim : finrank ℝ (Fin d → ℝ) = d := by simp
  have upper := ind.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  rw [dim] at upper
  have lower : d < Fintype.card I := by
    by_contra! h
    have li := spark I v vinj h
    rw [eq] at li
    rw [Fintype.linearIndependent_iff] at li
    have allzero := li _ zero
    have wz : ∑ i,w i=0 := Finset.sum_eq_zero (fun i _ => allzero i)
    rw [one] at wz
    exact one_ne_zero wz
  refine ⟨I,hi,v,w,vinj,by omega,?_,pos,one,?_⟩
  · rw [eq]; exact ind
  · change ∑ i,w i • (p ∘ v) i=0
    rw [eq]
    exact zero

#print axioms initial_simplex
end KiwiLean.R420.Wall
