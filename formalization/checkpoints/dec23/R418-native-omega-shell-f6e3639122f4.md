# R418: intrinsic omega-partition quotients, original rank-one Cameron limits and actual partition height

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/OmegaShellActions.lean`

```lean
import KiwiLean.R418.CellularActions
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.Prod

/-! True first-coordinate quotient in a Lachlan omega-partition. It is enough for each
individual infinite shell to have all its permutations lift with the rest of the domain
fixed. Joint independent moves, hence an actual generated cellular subgroup of the
quotient, are derived rather than assumed. Exceptional points merely form a finite set. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {X E β H : Type u}

/-- The full countable symmetric action is generated, in the same universe as the
original orbit domain, including the empty/finite-degree boundary. -/
theorem full_symmetric_generated (X : Type u) [Countable X] : CellularGenerated (⊤ : Subgroup (Equiv.Perm X)) := by
  rcases finite_or_infinite X with f|f
  · let : Finite X := f; exact .finite _
  · let : Infinite X := f
    let : Denumerable X := (nonempty_denumerable X).some
    let U := PUnit.{u+1}
    let e : ℕ×U ≃ X := (Equiv.prodPUnit ℕ).trans (Denumerable.eqv X).symm
    exact .supergroup le_top (.conjugate e (.copies (.finite (⊥ : Subgroup (Equiv.Perm U)))))

def bySort (n : ℕ) (X : Type u) : (Fin n→Equiv.Perm X) →* Equiv.Perm (Fin n×X) where
  toFun := Equiv.prodCongrRight
  map_one' := Equiv.ext (fun _=>rfl)
  map_mul' _ _ := Equiv.ext (fun _=>rfl)

/-- Peel off a whole infinite shell, not one of its points. -/
private def splitHead (n : ℕ) (X : Type u) : (X ⊕ Fin n×X) ≃ Fin (n+1)×X where
  toFun := Sum.elim (fun x=>(0,x)) (fun p=>(p.1.succ,p.2))
  invFun p := Fin.cases (.inl p.2) (fun j=>.inr (j,p.2)) p.1
  left_inv := by rintro (x|⟨j,x⟩) <;> rfl
  right_inv := by rintro ⟨j,x⟩; induction j using Fin.cases <;> rfl

/-- All independent per-sort motions are themselves a cellular group on finitely many
countable sorts. Sorting does not name any particular element of a sort. -/
theorem independent_sorts_generated (n : ℕ) (X : Type u) [Countable X] :
    CellularGenerated (bySort n X).range := by
  induction n with
  | zero => exact .finite _
  | succ n ih =>
    let e := splitHead n X
    apply CellularGenerated.supergroup _ (CellularGenerated.conjugate e (CellularGenerated.sum (full_symmetric_generated X) ih))
    rintro g ⟨h,⟨⟨p,q⟩,hpq,eq⟩,rfl⟩
    obtain ⟨a,ha⟩ := hpq.2
    change bySort n X a=q at ha
    refine ⟨Fin.cases p a,?_⟩
    apply Equiv.ext
    rintro ⟨i,x⟩
    rw [←eq,←ha]
    induction i using Fin.cases <;> rfl

/-- At the index level a lifted local permutation has no effect on exceptional points. -/
def shellHom (E : Type u) (n : ℕ) (X : Type u) : (Fin n→Equiv.Perm X)→*Equiv.Perm (E ⊕ Fin n×X) where
  toFun s := Equiv.sumCongr (Equiv.refl E) (bySort n X s)
  map_one' := Equiv.ext (by rintro (x|x) <;> rfl)
  map_mul' _ _ := Equiv.ext (by rintro (x|x) <;> rfl)

theorem shell_range_generated (E : Type u) [Finite E] (n : ℕ) (X : Type u) [Countable X] :
    CellularGenerated (shellHom E n X).range := by
  apply CellularGenerated.supergroup _ (CellularGenerated.sum (.finite (⊥ : Subgroup (Equiv.Perm E))) (independent_sorts_generated n X))
  rintro g ⟨⟨h,p⟩,hp,rfl⟩
  obtain ⟨s,rfl⟩ := hp.2
  have hh : h=1 := hp.1
  subst h
  exact ⟨s,rfl⟩

/-- A subgroup of a finite product which contains every single-coordinate move contains
the whole product, even when the groups of moves are not commutative. -/
private theorem all_of_single {K : Type*} [Group K] {n : ℕ} (S : Subgroup (Fin n→K))
    (single : ∀i v,(fun j=>if j=i then v else 1)∈S) (s:Fin n→K) : s∈S := by
  classical
  have partial' (T:Finset (Fin n)) : (fun j=>if j∈T then s j else 1)∈S := by
    induction T using Finset.induction_on with
    | empty =>
      have eq : (fun j:Fin n=>if j∈(∅:Finset (Fin n)) then s j else 1)=(1:Fin n→K) := funext (fun j=>ite_eq_right (notMem_empty j))
      rw [eq]; exact S.one_mem
    | @insert a T h ih =>
      have eq : (fun j=>if j∈insert a T then s j else 1) = (fun j=>if j=a then s a else 1) * (fun j=>if j∈T then s j else 1) := by
        funext j; by_cases e:j=a
        · subst j; simp [h]
        · simp [e]
      rw [eq]; exact S.mul_mem (single a (s a)) ih
  simpa using partial' Finset.univ

/-- Actual quotient recognition from the one-shell lifts. `X` can be any countable
index sort, and a shell move need not act trivially *inside* any fibre. -/
theorem cellular_shell_of_supported_moves {n : ℕ} [Finite E] [Countable X] [Group H]
    (ρ:H→*Equiv.Perm β) (Q:Subgroup (Equiv.Perm β)) (cover:ρ.range≤Q) (chart:β ≃ E ⊕ Fin n×X)
    (moves:∀i:Fin n,∀v:Equiv.Perm X,∃g:H,∀b,chart (ρ g b)=shellHom E n X (fun j=>if j=i then v else 1) (chart b)) :
    CellularGenerated Q := by
  let e := chart.symm
  let S := (Q.comap e.permCongrHom.toMonoidHom).comap (shellHom E n X)
  have one (i:Fin n) (v:Equiv.Perm X) : (fun j=>if j=i then v else 1)∈S := by
    obtain ⟨g,hg⟩ := moves i v
    change e.permCongrHom (shellHom E n X _)∈Q
    have Eq : e.permCongrHom (shellHom E n X (fun j=>if j=i then v else 1))=ρ g := by
      apply Equiv.ext; intro z
      change chart.symm (shellHom E n X (fun j=>if j=i then v else 1) (chart z))=ρ g z
      exact chart.symm_apply_eq.mpr (hg z).symm
    rw [Eq]; exact cover ⟨g,rfl⟩
  apply CellularGenerated.supergroup _ (CellularGenerated.conjugate e (shell_range_generated E n X))
  rintro h ⟨p,⟨s,rfl⟩,rfl⟩
  exact all_of_single S one s

#print axioms independent_sorts_generated
#print axioms cellular_shell_of_supported_moves
end OmegaShell
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:50:24Z
4b5f17fee67c071446b55d5820ff5e539543d564a2be4c6739f7e04827705c19  KiwiLean/R418/OmegaShellActions.lean
'KiwiLean.R418.OmegaShell.independent_sorts_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.cellular_shell_of_supported_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:50:26Z
4b5f17fee67c071446b55d5820ff5e539543d564a2be4c6739f7e04827705c19  KiwiLean/R418/OmegaShellActions.lean
38a210f8d50e982d921a30cc94a620df301dd2221ad9cf00becb99c1e1aaea85  .lake/build/lib/lean/KiwiLean/R418/OmegaShellActions.olean
```

## `KiwiLean/R418/OmegaShellFiniteRank.lean`

```lean
import KiwiLean.R418.OmegaShellActions
import KiwiLean.R418.FiniteCoverTupleRate

/-! The first genuine Lachlan omega-partition level. There is *no* supplied uniform
fibre bound and no cellularity hypothesis for either the original group or its image:
finite single fibres, finitely many coarse sorts, and supported lifts of their independent
permutations suffice for the exact original Cameron roots. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
universe u
namespace OmegaShell
variable {X E β H α : Type u}

/-- Finitely many real quotient orbits; chosen representatives need not form an invariant
subset. The transport is furnished by an actual ambient group member. -/
theorem finite_shell_representatives {n:ℕ} [Finite E] [Nonempty X] [Group H]
    (ρ:H→*Equiv.Perm β) (chart:β ≃ E ⊕ Fin n×X)
    (moves:∀i:Fin n,∀v:Equiv.Perm X,∃g:H,∀b,chart (ρ g b)=shellHom E n X (fun j=>if j=i then v else 1) (chart b)) :
    ∃S:Finset β,∀b,∃r∈S,∃g:H,ρ g b=r := by
  classical
  let x0 : X := Classical.choice inferInstance
  let repr : E ⊕ Fin n→β := Sum.elim (fun e=>chart.symm (.inl e)) (fun i=>chart.symm (.inr (i,x0)))
  let : Fintype E := Fintype.ofFinite _
  refine ⟨univ.image repr,?_⟩
  intro b
  cases h : chart b with
  | inl e =>
    refine ⟨repr (.inl e),mem_image_of_mem _ (mem_univ _),1,?_⟩
    simpa [repr] using (chart.eq_symm_apply.mpr h)
  | inr p =>
    rcases p with ⟨i,x⟩
    obtain ⟨g,hg⟩ := moves i (Equiv.swap x x0)
    refine ⟨repr (.inr i),mem_image_of_mem _ (mem_univ _),g,chart.eq_symm_apply.mpr ?_⟩
    rw [hg,h]
    change Sum.inr (i,(if i=i then Equiv.swap x x0 else 1) x)=Sum.inr (i,x0)
    simp

/-- Pointwise finite fibres are uniformly bounded as a consequence of genuine transport,
not asserted as part of the partition. No compatible choice of their labellings is made. -/
theorem uniform_finite_fibres_of_representatives (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ:G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (reps:∃S:Finset β,∀b,∃r∈S,∃g:G,ρ g b=r) (localFin:∀c,Finite (cells π c)) :
    ∃d:ℕ,∀c,Nonempty (cells π c ↪ Fin d) := by
  classical
  obtain ⟨S,hs⟩ := reps
  let d := ∑ r : S, Nat.card (cells π r.val)
  refine ⟨d,?_⟩
  intro c
  obtain ⟨r,hr,g,hg⟩ := hs c
  let r' : S := ⟨r,hr⟩
  let : Fintype (cells π r) := @Fintype.ofFinite _ (localFin r)
  have cap : Fintype.card (cells π r)≤d := by
    rw [←Nat.card_eq_fintype_card]
    exact Finset.single_le_sum (f:=fun a:S=>Nat.card (cells π a.val)) (fun _ _=>Nat.zero_le _) (mem_univ r')
  let go : cells π c ↪ cells π r := ⟨fun a=>⟨g.val a.val,(commute g a.val).trans ((congrArg (ρ g) a.property).trans hg)⟩,
    fun _ _ h=>Subtype.ext (g.val.injective (congrArg Subtype.val h))⟩
  exact ⟨(go.trans (Fintype.equivFin _).toEmbedding).trans (Fin.castLEEmb cap)⟩

/-- Rank one of the hereditary shell proof, with pointwise (not uniformly assumed)
finite fibres and the ordinary one-shell-at-a-time lifting requirements. -/
theorem first_omega_partition_both_rates {n:ℕ} [Finite E] [Countable X] [Nonempty X]
    [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π:α→β)
    (ρ:G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (chart:β ≃ E ⊕ Fin n×X)
    (moves:∀i:Fin n,∀v:Equiv.Perm X,∃g:G,∀b,chart (ρ g b)=shellHom E n X (fun j=>if j=i then v else 1) (chart b))
    (localFin:∀c,Finite (cells π c)) :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  obtain ⟨d,cap⟩ := uniform_finite_fibres_of_representatives G π ρ commute (finite_shell_representatives ρ chart moves) localFin
  exact bounded_cover_both_rates G π ρ commute d (fun c=>(cap c).some)
    (cellular_shell_of_supported_moves ρ _ (le_finiteAgreementClosure _) chart moves)

#print axioms finite_shell_representatives
#print axioms uniform_finite_fibres_of_representatives
#print axioms first_omega_partition_both_rates
end OmegaShell
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:50:35Z
44cbfe36250a70fc0de0130dd79f197cee8d36bf81ee915c2d3e25d7157131ef  KiwiLean/R418/OmegaShellFiniteRank.lean
'KiwiLean.R418.OmegaShell.finite_shell_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.uniform_finite_fibres_of_representatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.OmegaShell.first_omega_partition_both_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:50:39Z
44cbfe36250a70fc0de0130dd79f197cee8d36bf81ee915c2d3e25d7157131ef  KiwiLean/R418/OmegaShellFiniteRank.lean
05c7e0f07f4375db43f4abe736dac63f811927ae1ca95dfbe7d0b934ae2a7e13  .lake/build/lib/lean/KiwiLean/R418/OmegaShellFiniteRank.olean
```

## `KiwiLean/R418/IntrinsicOmegaShell.lean`

```lean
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
```

### Strict receipt

```text
START=2026-12-23T02:50:45Z
9d9cd6b1595f1fc0eaad478bd05fd874f8995c96ab9f0bd8cc863e4c027db886  KiwiLean/R418/IntrinsicOmegaShell.lean
'KiwiLean.R418.OmegaShell.cellular_of_native_omega_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.native_omega_finite_representatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T02:50:56Z
9d9cd6b1595f1fc0eaad478bd05fd874f8995c96ab9f0bd8cc863e4c027db886  KiwiLean/R418/IntrinsicOmegaShell.lean
bc93f877fb7a198ca797fca9dcc35635870422ca8889403aa1b2f8b6cfc3b2b4  .lake/build/lib/lean/KiwiLean/R418/IntrinsicOmegaShell.olean
```

## `KiwiLean/R418/InvariantPartitionHeight.lean`

```lean
import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Data.Set.Card

/-! Oligomorphy precludes unbounded strict *canonical* refinement depth without any
stability assumption. The rank budget is the actual number of pair orbits, not the
number of points or an abstract well-foundedness premise. This supplies a termination
criterion for intrinsic hereditary partition constructions that are equivariant at
every original level; it does not assert existence of a splitting congruence. -/
namespace KiwiLean.R418
open Finset
variable {α:Type*} (G:Subgroup (Equiv.Perm α))

abbrev InvariantBlockSystem := {E:Setoid α // ∀g:G,∀x y,E.r (g.val x) (g.val y) ↔ E.r x y}
abbrev RepeatedPairOrbits := Quotient (actionTupleSetoid G (Fin 2))

/-- The diagonal is retained: this is the genuine orbit space of all pairs, with
repetitions, not the generally smaller collection of unlabelled 2-set orbits. -/
noncomputable def blockSpectrum (E:InvariantBlockSystem G) : Set (RepeatedPairOrbits G) :=
  {q|E.val.r (q.out 0) (q.out 1)}

private theorem spectrum_on_words (E:InvariantBlockSystem G) (v:Fin 2→α) :
    Quotient.mk (actionTupleSetoid G (Fin 2)) v∈blockSpectrum G E ↔ E.val.r (v 0) (v 1) := by
  let q : RepeatedPairOrbits G := Quotient.mk _ v
  have move : MatchOrbit G ∅ q.out v := Quotient.exact (show Quotient.mk _ q.out=Quotient.mk _ v from q.out_eq)
  obtain ⟨g,hg,_,hm⟩ := move
  have eq := E.property ⟨g,hg⟩ (q.out 0) (q.out 1)
  change E.val.r (g (q.out 0)) (g (q.out 1)) ↔ _ at eq
  rw [hm,hm] at eq
  exact eq.symm

theorem block_spectrum_subset {E F:InvariantBlockSystem G} : blockSpectrum G E ⊆ blockSpectrum G F ↔ E ≤ F := by
  constructor
  · intro sub x y h
    let v : Fin 2→α := Fin.cases x (fun _=>y)
    exact (spectrum_on_words G F v).mp (sub ((spectrum_on_words G E v).mpr h))
  · intro H q h; exact H h

/-- Exact cap on every successive distinguishing pair-orbit. It yields the
original-group height bound even if the partition was discovered by another route. -/
theorem partition_height [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n))
    {t:ℕ} (E:Fin (t+1)→InvariantBlockSystem G) (strict : ∀i:Fin t, E i.succ < E i.castSucc) :
    t ≤ Nat.card (RepeatedPairOrbits G) := by
  let : Finite (RepeatedPairOrbits G) := finite_assignment_orbits G (Fin 2) (oligo _)
  let mass (i:Fin (t+1)) := (blockSpectrum G (E i)).ncard
  have drop (i:Fin t) : mass i.succ < mass i.castSucc := by
    apply Set.ncard_lt_ncard
    exact ⟨(block_spectrum_subset G).mpr (strict i).le,fun h=>(strict i).not_ge ((block_spectrum_subset G).mp h)⟩
    exact Set.toFinite _
  have cap (i:Fin (t+1)) : i.val+mass i≤mass 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => have h:=drop i; change i.val+1+mass i.succ≤_; change i.val+mass i.castSucc≤_ at ih; omega
  have endcap:=cap (Fin.last t)
  have size := Set.ncard_le_card (blockSpectrum G (E 0))
  change t+mass (Fin.last t)≤mass 0 at endcap
  exact (Nat.le_add_right _ _).trans (endcap.trans size)

/-- No infinite strict sequence of globally invariant equivalence refinements can be
hidden inside a finite pair-orbit profile, regardless of original degree. -/
theorem no_infinite_invariant_refinement [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n)) :
    ¬∃E:ℕ→InvariantBlockSystem G,∀n,E (n+1)<E n := by
  rintro ⟨E,desc⟩
  let t:=Nat.card (RepeatedPairOrbits G)+1
  have h:=partition_height G oligo (t:=t) (fun i=>E i.val) (fun i=>desc i.val)
  dsimp only [t] at h; omega

#print axioms partition_height
#print axioms no_infinite_invariant_refinement
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:54:01Z
afc643617a2dcfa30c91d7b9e6365f072dbbcddb2799a942a81395375a569f8e  KiwiLean/R418/InvariantPartitionHeight.lean
'KiwiLean.R418.partition_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.no_infinite_invariant_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:54:03Z
afc643617a2dcfa30c91d7b9e6365f072dbbcddb2799a942a81395375a569f8e  KiwiLean/R418/InvariantPartitionHeight.lean
f7ad963e14e954b2317ef7900100685a58535c385f00a08c7e461b44f18a05a0  .lake/build/lib/lean/KiwiLean/R418/InvariantPartitionHeight.olean
```

## `KiwiLean/R418/OmegaPartitionCongruences.lean`

```lean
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
```

### Strict receipt

```text
START=2026-12-23T02:55:13Z
9da860b91096d3afc1f87e50967d036bfaa536e37ce91733d50ddd11b2adebb3  KiwiLean/R418/OmegaPartitionCongruences.lean
'KiwiLean.R418.OmegaShell.original_partition_index_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.first_native_partition_both_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:55:17Z
9da860b91096d3afc1f87e50967d036bfaa536e37ce91733d50ddd11b2adebb3  KiwiLean/R418/OmegaPartitionCongruences.lean
cc67dda4ee65ffcf953cd80a4693448041b4c002aef581364702d9c9ea0631b4  .lake/build/lib/lean/KiwiLean/R418/OmegaPartitionCongruences.olean
```

## `KiwiLean/R418/OrdinaryRadiiLabelled.lean`

```lean
import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.CellularLabelled

/-! Full factorial normalization and the zero labelled rate from genuine weighted ordinary
orbit series, even when the action itself is not assembled from the cellular constructors.
Only finite palettes of unit weight enter this implication. -/
namespace KiwiLean.R418
open Finset Filter
open scoped NNReal ENNReal Topology
variable {α:Type*}
namespace ColourAmplification
private theorem coloured_series {G:Subgroup (Equiv.Perm α)} (C:HasOrdinaryRadii G) (k:ℕ)
    (r:ℝ) (hr:0≤r) (low:r<1) : DecorationGraph.Series G (fun _:Fin k=>1) r := by
  by_cases pos : 0<r
  · exact C (Fin k) (fun _=>1) (fun _=>by decide) pos low Summable.of_finite
  · have eq : r=0 := le_antisymm (le_of_not_gt pos) hr
    subst r
    have H := C (Fin k) (fun _=>1) (fun _=>by decide) (z:=1/2) (by norm_num) (by norm_num) Summable.of_finite
    apply Summable.of_nonneg_of_le (fun _=>pow_nonneg (by norm_num) _) _ H
    intro q
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Finiteness of each true finite-colour rank now needs only the hereditary ordinary radius conclusion. -/
theorem finite_rank_of_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) (k n : ℕ) : Finite (Rank G k n) := by
  have s := coloured_series C k (1/2) (by norm_num) (by norm_num)
  apply Finite.of_summable_const (pow_pos (by norm_num : (0:ℝ)<1/2) n)
  exact (s.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : Rank G k n→_))).congr
    (fun t=>congrArg ((1/2:ℝ)^·) t.property)

theorem rank_series_of_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) (k : ℕ) (r : ℝ)
    (hr : 0≤r) (low : r<1) : Summable (fun n : ℕ=>(Nat.card (Rank G k n):ℝ)*r^n) := by
  classical
  have s := coloured_series C k r hr low
  let ar := DecorationGraph.orbitWt G (fun _ : Fin k=>1)
  let unlink : ((n:ℕ)×Rank G k n) ≃ DecorationGraph.Orbits G (Fin k) := Equiv.sigmaFiberEquiv ar
  have ser : Summable (fun t : (n:ℕ)×Rank G k n=>r^t.1) := (s.comp_injective unlink.injective).congr
    (fun t=>congrArg (r^·) t.2.property)
  have h := ((summable_sigma_of_nonneg (f:=fun t : (n:ℕ)×Rank G k n=>r^t.1) (fun t=>pow_nonneg hr _)).mp ser).2
  apply h.congr
  intro n
  let : Finite (Rank G k n) := finite_rank_of_radii C k n
  let : Fintype (Rank G k n) := Fintype.ofFinite _
  simp [tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- For every radius choose an integer k larger than it, and dominate the actual factorial-
normalized tuple EGF at z by the ordinary k-colour series at z/k. -/
theorem entire_by_ordinary_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) :
    (∀n,Finite (TupleOrbits G α n)) ∧ ∀z:ℝ≥0,Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n) := by
  classical
  let : ∀k n,Finite (Rank G k n) := finite_rank_of_radii C
  have fin (n : ℕ) : Finite (TupleOrbits G α n) := by
    let e := (read_coloured_order G n 1).some
    exact Finite.of_injective (fun t : TupleOrbits G α n=>e (t,fun _=>0)) (fun _ _ h=>congrArg Prod.fst (e.injective h))
  let : ∀n,Finite (TupleOrbits G α n) := fin
  refine ⟨fin,?_⟩
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt (z:ℝ)
  have kp : 0<(k:ℝ) := z.2.trans_lt hk
  let r := (z:ℝ)/k
  have low : r<1 := (div_lt_one kp).mpr hk
  have nonneg : 0≤r := div_nonneg z.2 kp.le
  have s := rank_series_of_radii C k r nonneg low
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) _ s
  intro n
  let e := (read_coloured_order G n k).some
  have B := Nat.card_le_card_of_injective e e.injective
  have natB : Nat.card (TupleOrbits G α n)*k^n ≤ Nat.card (Rank G k n)*n.factorial := by
    simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin] using B
  have bound : (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial := by exact_mod_cast natB
  have fac : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have scale : (z:ℝ)=k*r := by dsimp only [r]; field_simp
  simp only [tupleOrbitSeq,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
  rw [scale,mul_pow,div_mul_eq_mul_div,←mul_assoc]
  apply (div_le_iff₀ fac).mpr
  calc (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n*r^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial*r^n := mul_le_mul_of_nonneg_right bound (pow_nonneg nonneg _)
       _ = _ := by ring

end ColourAmplification

theorem entire_tuple_of_ordinary_radii {G:Subgroup (Equiv.Perm α)} (H:HasOrdinaryRadii G) : EntireTupleAction G :=
  ColourAmplification.entire_by_ordinary_radii H

theorem tuple_root_limit_of_ordinary_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have pos : 0<r.toNNReal := by rw [←ENNReal.coe_pos,ENNReal.coe_toNNReal rt]; exact hr
  have sum := (entire_tuple_of_ordinary_radii C).2 r.toNNReal⁻¹
  have s : Summable (fun n : ℕ=>tupleOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable pos s] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms entire_tuple_of_ordinary_radii
#print axioms tuple_root_limit_of_ordinary_radii
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:54:30Z
0bd20227a786bd9f657e7cf35ff42218c436b2c8c46f81480ce3f485af98d995  KiwiLean/R418/OrdinaryRadiiLabelled.lean
'KiwiLean.R418.entire_tuple_of_ordinary_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.tuple_root_limit_of_ordinary_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:54:33Z
0bd20227a786bd9f657e7cf35ff42218c436b2c8c46f81480ce3f485af98d995  KiwiLean/R418/OrdinaryRadiiLabelled.lean
bd5e69f7dad7f47702123e4c5a324063fb0141f05fb45458db659bd51c80854c  .lake/build/lib/lean/KiwiLean/R418/OrdinaryRadiiLabelled.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/OmegaShellActions.lean",
    "source_sha256": "4b5f17fee67c071446b55d5820ff5e539543d564a2be4c6739f7e04827705c19",
    "olean_sha256": "38a210f8d50e982d921a30cc94a620df301dd2221ad9cf00becb99c1e1aaea85",
    "axioms": {
      "KiwiLean.R418.OmegaShell.independent_sorts_generated": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.cellular_shell_of_supported_moves": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/OmegaShellFiniteRank.lean",
    "source_sha256": "44cbfe36250a70fc0de0130dd79f197cee8d36bf81ee915c2d3e25d7157131ef",
    "olean_sha256": "05c7e0f07f4375db43f4abe736dac63f811927ae1ca95dfbe7d0b934ae2a7e13",
    "axioms": {
      "KiwiLean.R418.OmegaShell.finite_shell_representatives": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.uniform_finite_fibres_of_representatives": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.first_omega_partition_both_rates": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/IntrinsicOmegaShell.lean",
    "source_sha256": "9d9cd6b1595f1fc0eaad478bd05fd874f8995c96ab9f0bd8cc863e4c027db886",
    "olean_sha256": "bc93f877fb7a198ca797fca9dcc35635870422ca8889403aa1b2f8b6cfc3b2b4",
    "axioms": {
      "KiwiLean.R418.OmegaShell.cellular_of_native_omega_partition": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.native_omega_finite_representatives": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/InvariantPartitionHeight.lean",
    "source_sha256": "afc643617a2dcfa30c91d7b9e6365f072dbbcddb2799a942a81395375a569f8e",
    "olean_sha256": "f7ad963e14e954b2317ef7900100685a58535c385f00a08c7e461b44f18a05a0",
    "axioms": {
      "KiwiLean.R418.partition_height": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.no_infinite_invariant_refinement": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/OmegaPartitionCongruences.lean",
    "source_sha256": "9da860b91096d3afc1f87e50967d036bfaa536e37ce91733d50ddd11b2adebb3",
    "olean_sha256": "cc67dda4ee65ffcf953cd80a4693448041b4c002aef581364702d9c9ea0631b4",
    "axioms": {
      "KiwiLean.R418.OmegaShell.original_partition_index_action": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.first_native_partition_both_rates": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/OrdinaryRadiiLabelled.lean",
    "source_sha256": "0bd20227a786bd9f657e7cf35ff42218c436b2c8c46f81480ce3f485af98d995",
    "olean_sha256": "bd5e69f7dad7f47702123e4c5a324063fb0141f05fb45458db659bd51c80854c",
    "axioms": {
      "KiwiLean.R418.entire_tuple_of_ordinary_radii": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.tuple_root_limit_of_ordinary_radii": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

