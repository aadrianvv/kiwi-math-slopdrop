import KiwiLean.R418.OmegaShellFiniteRank

/-! Native form of the shell recognition: no uniform labelling of the countable fine
classes within each coarse sort is required. The actual one-sort, exterior-supported
permutation lifting hypothesis is exactly the quotient-motion part of a Lachlan
omega-partition. A finite list of coarse sorts and the exceptional finite part are
constructed into a spatial chart; that chart need not be equivariant for other moves. -/
namespace KiwiLean.R418
open Finset Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
universe u
namespace OmegaShell
variable {β κ H α : Type u}

abbrev SortFibre (s:β→Option κ) (i:κ) := {b:β // s b=some i}
abbrev Exceptional (s:β→Option κ) := {b:β // s b=none}

/-- The witness is an actual element fixing all other indices, and its arbitrary action
inside the named sort is prescribed only via a permutation of this very fibre. -/
def NativeShellMoves [Group H] (ρ:H→*Equiv.Perm β) (s:β→Option κ) : Prop :=
  ∀i:κ,∀σ:Equiv.Perm (SortFibre s i),∃g:H,
    (∀b:SortFibre s i,ρ g b.val=(σ b).val) ∧ (∀b:β,s b≠some i→ρ g b=b)

/-- The underlying partition is not presented as a pre-coordinatized product. This
choice-based bijection is used only to describe the index action; lifts come from
separate real group moves, not an assumed coherent numbering. -/
private noncomputable def chartInv {X : Type u} {n:ℕ} (s:β→Option κ) (e:κ≃Fin n) (coord:∀i,SortFibre s i≃X) :
    (Exceptional s ⊕ Fin n×X) ≃ β := by
  let f : Exceptional s ⊕ Fin n×X→β := Sum.elim Subtype.val (fun p=>((coord (e.symm p.1)).symm p.2).val)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have eq := congrArg s h
      change s a.val=s ((coord (e.symm j)).symm y).val at eq
      rw [a.property,((coord _).symm y).property] at eq; contradiction
    · have eq := congrArg s h
      change s ((coord (e.symm i)).symm x).val=s b.val at eq
      rw [b.property,((coord _).symm x).property] at eq; contradiction
    · have eq := congrArg s h
      change s ((coord (e.symm i)).symm x).val=s ((coord (e.symm j)).symm y).val at eq
      rw [((coord _).symm x).property,((coord _).symm y).property] at eq
      have ij := e.symm.injective (Option.some.inj eq)
      subst j
      exact congrArg Sum.inr (Prod.ext rfl ((coord (e.symm i)).symm.injective (Subtype.ext h)))
  · intro b
    cases eq:s b with
    | none => exact ⟨Sum.inl ⟨b,eq⟩,rfl⟩
    | some i =>
      refine ⟨Sum.inr (e i,coord i ⟨b,eq⟩),?_⟩
      change ((coord (e.symm (e i))).symm (coord i ⟨b,eq⟩)).val=b
      rw [e.symm_apply_apply,(coord i).symm_apply_apply]

/-- Conjugate only the prescribed *one-fibre* permutation. No action on an unselected
fibre needs coordinatization. -/
private theorem chart_moves {X : Type u} {n:ℕ} [Group H] (ρ:H→*Equiv.Perm β) (s:β→Option κ)
    (e:κ≃Fin n) (coord:∀i,SortFibre s i≃X) (move:NativeShellMoves ρ s) :
    ∀i:Fin n,∀v:Equiv.Perm X,∃g:H,∀b,
      (chartInv s e coord).symm (ρ g b)=shellHom (Exceptional s) n X (fun j=>if j=i then v else 1) ((chartInv s e coord).symm b) := by
  classical
  intro i v
  let d := e.symm i
  let c := coord d
  let localP := c.symm.permCongrHom v
  obtain ⟨g,on,off⟩ := move d localP
  refine ⟨g,?_⟩
  intro b
  let φ := chartInv s e coord
  obtain ⟨z,rfl⟩ := φ.surjective b
  change φ.symm (ρ g (φ z))=_
  rw [←show φ=chartInv s e coord from rfl,φ.symm_apply_apply]
  apply φ.symm_apply_eq.mpr
  rcases z with x|⟨j,x⟩
  · change ρ g x.val=x.val
    exact off x.val (by rw [x.property]; simp)
  · by_cases eq : j=i
    · subst j
      change ρ g (c.symm x).val=(c.symm ((if i=i then v else 1) x)).val
      rw [ite_eq_left rfl]
      have H := on (c.symm x)
      change ρ g (c.symm x).val=(c.symm (v (c (c.symm x)))).val at H
      rwa [c.apply_symm_apply] at H
    · change ρ g ((coord (e.symm j)).symm x).val=((coord (e.symm j)).symm ((if j=i then v else 1) x)).val
      rw [ite_eq_right eq]
      apply off
      rw [((coord (e.symm j)).symm x).property]
      exact fun he=>eq (e.symm.injective (Option.some.inj he))

/-- Recognition directly in the native quotient. Each nonexceptional coarse class
contains countably infinitely many genuine fine indices; the exceptional set is finite. -/
theorem cellular_of_native_omega_partition [Group H] [Finite κ] (ρ:H→*Equiv.Perm β) (s:β→Option κ)
    [Finite (Exceptional s)] [∀i,Countable (SortFibre s i)] [∀i,Infinite (SortFibre s i)]
    (move:NativeShellMoves ρ s) (Q:Subgroup (Equiv.Perm β)) (cover:ρ.range≤Q) : CellularGenerated Q := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let X := ULift.{u} ℕ
  let c (i:κ) : SortFibre s i ≃ X := Classical.choice inferInstance
  exact cellular_shell_of_supported_moves ρ Q cover (chartInv s e c).symm (chart_moves ρ s e c move)

/-- Finite many true orbit representatives in the native shell, each reached by an
actual group member, which is essential when transporting local orbit spectra. -/
theorem native_omega_finite_representatives [Group H] [Finite κ] (ρ:H→*Equiv.Perm β) (s:β→Option κ)
    [Finite (Exceptional s)] [∀i,Countable (SortFibre s i)] [∀i,Infinite (SortFibre s i)]
    (move:NativeShellMoves ρ s) : ∃S:Finset β,∀b,∃r∈S,∃g:H,ρ g b=r := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let X := ULift.{u} ℕ
  let c (i:κ) : SortFibre s i ≃ X := Classical.choice inferInstance
  exact finite_shell_representatives ρ (chartInv s e c).symm (chart_moves ρ s e c move)

#print axioms cellular_of_native_omega_partition
#print axioms native_omega_finite_representatives
end OmegaShell
end KiwiLean.R418
