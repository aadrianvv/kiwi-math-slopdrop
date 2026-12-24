import KiwiLean.R418.IntrinsicTranspositionFibres
import KiwiLean.R418.CellularBothRates

/-! Automatic cellular recognition with no supplied decomposition: count how many
canonical classes are determined by the actual point transpositions. If there are
finitely many, arbitrary exceptional finite classes and countable infinite classes
assemble into a native shell, and the original exact Cameron roots follow. -/
namespace KiwiLean.R418
open OccupiedSetPattern OmegaShell Filter
open scoped NNReal ENNReal Topology
universe u
namespace IntrinsicTranspositions
variable {α β:Type u}

abbrev InfiniteIndices (π:α→β) := {r:β // Infinite (cells π r)}
noncomputable def coarse (π:α→β) (x:α) : Option (InfiniteIndices π) :=
  by classical exact if h:Infinite (cells π (π x)) then some ⟨π x,h⟩ else none

private theorem coarse_some (π:α→β) (x:α) (i:InfiniteIndices π) : coarse π x=some i ↔ π x=i.val := by
  classical
  unfold coarse
  split_ifs with h
  · exact ⟨fun e=>congrArg Subtype.val (Option.some.inj e),fun e=>congrArg some (Subtype.ext e)⟩
  · exact ⟨fun e=>by contradiction,fun e=>False.elim (h (e ▸ i.property))⟩

private theorem coarse_exception_finite [Finite β] (π:α→β) : Finite (Exceptional (coarse π)) := by
  classical
  let J := {r:β // Finite (cells π r)}
  let : ∀j:J,Finite (cells π j.val) := fun j=>j.property
  have cap (x:Exceptional (coarse π)) : Finite (cells π (π x.val)) := by
    apply not_infinite_iff_finite.mp
    intro huge
    have H := (coarse_some π x.val ⟨π x.val,huge⟩).mpr rfl
    rw [x.property] at H; contradiction
  let e (x:Exceptional (coarse π)) : (j:J)×cells π j.val := ⟨⟨π x.val,cap x⟩,⟨x.val,rfl⟩⟩
  exact Finite.of_injective e (fun x y eq=>Subtype.ext (congrArg (fun h:(j:J)×cells π j.val=>h.2.val) eq))

private theorem coarse_infinite (π:α→β) (i:InfiniteIndices π) : Infinite (SortFibre (coarse π) i) := by
  let : Infinite (cells π i.val) := i.property
  let e (x:cells π i.val) : SortFibre (coarse π) i := ⟨x.val,(coarse_some π x.val i).mpr x.property⟩
  exact Infinite.of_injective e (fun x y h=>Subtype.ext (congrArg (fun y:SortFibre (coarse π) i=>y.val) h))

/-- Finitely many arbitrarily-sized, possibly nonisomorphic cells. All infinite cells
receive native sorts; all finite cells contribute a *deduced* finite exceptional set. -/
theorem finite_full_block_group_generated [Finite β] [Countable α] (π:α→β) (G:Subgroup (Equiv.Perm α))
    (all:∀p:Equiv.Perm α,(∀x,π (p x)=π x)→p∈G) : CellularGenerated G := by
  classical
  let s:=coarse π
  let : Finite (Exceptional s) := coarse_exception_finite π
  let : ∀i,Infinite (SortFibre s i) := coarse_infinite π
  have moves:NativeShellMoves G.subtype s := by
    intro i f
    let V:=SortFibre s i
    let e:V↪α := Function.Embedding.subtype _
    let p:=f.viaEmbedding e
    have keep:∀x,π (p x)=π x := by
      intro x
      by_cases good:s x=some i
      · let y:V:=⟨x,good⟩
        change π (f.viaEmbedding e (e y))=π x
        rw [f.viaEmbedding_apply]
        exact ((coarse_some π _ i).mp (f y).property).trans ((coarse_some π _ i).mp good).symm
      · rw [show p x=x from f.viaEmbedding_apply_of_notMem e x (by rintro ⟨y,h⟩; exact good (h ▸ y.property))]
    refine ⟨⟨p,all p keep⟩,fun x=>f.viaEmbedding_apply e x,?_⟩
    intro x hx
    exact f.viaEmbedding_apply_of_notMem e x (by rintro ⟨y,h⟩; exact hx (h ▸ y.property))
  exact cellular_of_native_omega_partition G.subtype s moves G (by rintro _ ⟨g,rfl⟩; exact g.property)

/-- Canonical test on the original group itself. Finite-index symmetry or compatible
component coordinatizations have not been postulated. -/
theorem finite_transposition_quotient_generated [Countable α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (closed:finiteAgreementClosure G=G) [Finite (Quotient (blocks G).val)] : CellularGenerated G := by
  apply finite_full_block_group_generated (Quotient.mk (blocks G).val) G
  intro p same
  apply (show finiteAgreementClosure G≤G from closed.le)
  exact contains_all_block_permutations G p (fun x=>Quotient.exact (same x))

/-- Sharp original (0,1) from finitely many canonical swap classes, without a separate
oligomorphy hypothesis or an input hierarchy. -/
theorem finite_transposition_quotient_both_rates [Countable α] [Infinite α] [DecidableEq α]
    (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G) [Finite (Quotient (blocks G).val)] :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  cameron_limits_on_cellular (finite_transposition_quotient_generated G closed)

#print axioms finite_full_block_group_generated
#print axioms finite_transposition_quotient_both_rates
end IntrinsicTranspositions
end KiwiLean.R418
