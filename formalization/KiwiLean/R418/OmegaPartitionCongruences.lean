import KiwiLean.R418.IntrinsicOmegaShell
import KiwiLean.R418.InvariantPartitionHeight

/-! Native presentation on the original carrier: actual invariant equivalence classes
form the fine partition, not a chosen quotient map or a chosen group representation.
The finite exceptional-index and coarse-sort maps live on those classes. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
universe u
namespace OmegaShell
variable {α κ : Type u} {G:Subgroup (Equiv.Perm α)}

def classPerm (D : InvariantBlockSystem G) (g:G) : Equiv.Perm (Quotient D.val) where
  toFun := Quotient.map g.val (fun x y h=>(D.property g x y).mpr h)
  invFun := Quotient.map g.val.symm (fun x y h=>(D.property g⁻¹ x y).mpr h)
  left_inv := fun q=>Quotient.inductionOn q (fun x=>congrArg (Quotient.mk D.val) (g.val.symm_apply_apply x))
  right_inv := fun q=>Quotient.inductionOn q (fun x=>congrArg (Quotient.mk D.val) (g.val.apply_symm_apply x))

def classAction (D : InvariantBlockSystem G) : G→*Equiv.Perm (Quotient D.val) where
  toFun := classPerm D
  map_one' := Equiv.ext (fun q=>Quotient.inductionOn q (fun _=>rfl))
  map_mul' := fun _ _=>Equiv.ext (fun q=>Quotient.inductionOn q (fun _=>rfl))

/-- A raw one-coarse-class motion is worded entirely with original points and their
equivalence classes. No induced index-action data need accompany an omega-partition. -/
def OriginalShellMoves (D : InvariantBlockSystem G) (s:Quotient D.val→Option κ) : Prop :=
  ∀i:κ,∀σ:Equiv.Perm (SortFibre s i),∃g:G,
    (∀x:α,∀h:s (Quotient.mk D.val x)=some i,Quotient.mk D.val (g.val x)=(σ ⟨_,h⟩).val) ∧
    (∀x:α,s (Quotient.mk D.val x)≠some i→D.val.r (g.val x) x)

theorem class_action_has_shell_moves (D:InvariantBlockSystem G) (s:Quotient D.val→Option κ)
    (raw:OriginalShellMoves D s) : NativeShellMoves (classAction D) s := by
  intro i σ
  obtain ⟨g,on,off⟩ := raw i σ
  refine ⟨g,?_,?_⟩
  · rintro ⟨b,hb⟩
    induction b using Quotient.inductionOn with
    | _ x => exact on x hb
  · intro b
    induction b using Quotient.inductionOn with
    | _ x => exact fun hx=>Quotient.sound (off x hx)

/-- Actual quotient recognition and finitely many actual original transporters, directly
from the fine congruence, finite top partition and one-sort support lifts on the carrier. -/
theorem original_partition_index_action [Finite κ] (D:InvariantBlockSystem G) (s:Quotient D.val→Option κ)
    [Finite (Exceptional s)] [∀i,Countable (SortFibre s i)] [∀i,Infinite (SortFibre s i)]
    (raw:OriginalShellMoves D s) :
    CellularGenerated (finiteAgreementClosure (classAction D).range) ∧
    ∃S:Finset (Quotient D.val),∀b,∃r∈S,∃g:G,classAction D g b=r := by
  have move := class_action_has_shell_moves D s raw
  exact ⟨cellular_of_native_omega_partition _ s move _ (le_finiteAgreementClosure _),
    native_omega_finite_representatives _ s move⟩

/-- For a height-one partition, each fine congruence class is merely finite. Boundedness
is a conclusion and independent finite fibres are not presumed to split as a product. -/
theorem first_native_partition_both_rates [Infinite α] [DecidableEq α] [Finite κ]
    (D:InvariantBlockSystem G) (s:Quotient D.val→Option κ)
    [Finite (Exceptional s)] [∀i,Countable (SortFibre s i)] [∀i,Infinite (SortFibre s i)]
    (raw:OriginalShellMoves D s) (finiteCells:∀r,Finite (cells (Quotient.mk D.val) r)) :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  obtain ⟨C,S⟩ := original_partition_index_action D s raw
  obtain ⟨d,hd⟩ := uniform_finite_fibres_of_representatives G (Quotient.mk D.val) (classAction D)
    (fun _ _=>rfl) S finiteCells
  exact bounded_cover_both_rates G (Quotient.mk D.val) (classAction D) (fun _ _=>rfl) d (fun c=>(hd c).some) C

#print axioms original_partition_index_action
#print axioms first_native_partition_both_rates
end OmegaShell
end KiwiLean.R418
