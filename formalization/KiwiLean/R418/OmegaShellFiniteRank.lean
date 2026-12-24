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
