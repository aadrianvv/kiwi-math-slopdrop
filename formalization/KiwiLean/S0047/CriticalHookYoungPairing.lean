import KiwiLean.S0047.CriticalHookYoungIncidence
import KiwiLean.S0047.CriticalHookDifferential

/-! The sign twist pairs a partition with its transpose, not with itself.  This
realizes the exact nonnegative pairing and both branching operators in the
critical-hook local inequality. Only the actual skew characters still have to
be identified with their Young-lattice coefficient vectors. -/
namespace KiwiLean.S0047.CriticalHook.YoungGraph
open Finset
noncomputable section
open scoped Classical

def twist : Vec →ₗ[ℕ] Vec →ₗ[ℕ] ℕ :=
  Finsupp.linearCombination ℕ fun p : YoungDiagram=>Finsupp.lapply (R:=ℕ) p.transpose

lemma twist_atom_left (p:YoungDiagram) (y:Vec) : twist (atom p) y=y p.transpose := by
  simp [twist,atom]

lemma nat_span (P : Vec→Prop) (empty:P 0) (plus:∀u v,P u→P v→P (u+v))
    (ones:∀p,P (atom p)) (v:Vec) : P v := by
  induction v using Finsupp.induction_linear with
  | zero=>exact empty
  | add u v a b=>exact plus u v a b
  | single p n=>
    induction n with
    | zero=>simpa using empty
    | succ k ih=>
      rw [show (Finsupp.single p (k+1):Vec)=Finsupp.single p k+atom p from Finsupp.single_add _ _ _]
      exact plus _ _ ih (ones p)

lemma transpose_partner (p q : YoungDiagram) : p=q.transpose ↔ q=p.transpose := by
  constructor <;> intro H <;> simp [H]

theorem twist_symm (x y:Vec) : twist x y=twist y x := by
  apply nat_span (fun x=>∀y,twist x y=twist y x) _ _ _ x y
  · intro y;simp
  · intro x z hx hz y;simp [map_add,LinearMap.add_apply,hx,hz]
  · intro p y
    apply nat_span (fun z=>twist (atom p) z=twist z (atom p)) _ _ _ y
    · simp
    · intro y z hy hz;simp [map_add,LinearMap.add_apply,hy,hz]
    · intro q
      rw [twist_atom_left,twist_atom_left]
      simp only [atom,Finsupp.single_apply]
      rw [show (q=p.transpose)=(p=q.transpose) from propext (transpose_partner p q).symm]

theorem twist_adjoint (x y:Vec) : twist (U x) y=twist x (D y) := by
  apply nat_span (fun x=>∀y,twist (U x) y=twist x (D y)) _ _ _ x y
  · intro y;simp
  · intro x z hx hz y;simp [map_add,LinearMap.add_apply,hx,hz]
  · intro p y
    apply nat_span (fun z=>twist (U (atom p)) z=twist (atom p) (D z)) _ _ _ y
    · simp
    · intro y z hy hz;simp [map_add,hy,hz]
    · intro q
      rw [twist_symm (U (atom p)),twist_atom_left,twist_atom_left]
      simp only [U,D,branch_atom,collect_apply,mem_up,mem_down,YoungDiagram.card_transpose]
      have T:p≤q.transpose ↔ p.transpose≤q := by
        constructor <;> intro h <;> simpa using YoungDiagram.transpose_mono h
      rw [T]
      simp only [eq_comm]

/-- Concrete sign-twisted branching: no abstract commutator, adjunction or
nonnegativity hypotheses remain in the factorial estimate. -/
theorem hook_floor_concrete {m:ℕ} (hm:2≤m) (X:YoungDiagram→Vec) (g:ℕ→ℕ)
    (unit:1 ≤ ∑p:Level m 0,twist (X p.val) (X p.val))
    (at_zero:g 0 ≤ ∑p:Level m 0,twist (X p.val) (X p.val))
    (branch:∀r,r+1<m→(∑p:Level m (r+1),twist (X p.val) (X p.val))=g (r+1)+g r)
    (localErase:∀r,r+1<m→∀p:Level m r,∀q:Level m (r+1),Link p q→X q.val=U (X p.val))
    (factor:∀r,r+1<m→∀p:Level m r,∃y,X p.val=raised U (isolatedCells m p.val).card y) :
    m.factorial ≤ 2*g (m-1) := by
  exact hook_floor_from_skew_tower hm X U.toAddMonoidHom D (fun x y=>twist x y)
    (by intro;simp) (by intro;simp [LinearMap.add_apply]) twist_symm twist_adjoint
    young_differential g unit at_zero branch localErase factor

#print axioms twist_adjoint
#print axioms hook_floor_concrete
end
end KiwiLean.S0047.CriticalHook.YoungGraph
