module

public import KiwiLean.P1aSupport.P1aBalancedEnergy
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

noncomputable def balancedOptimizer {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ) (score : P→X→ℝ) :
    ↥(BalancedAlloc (P := P) (X := X) k) :=
  ⟨(balanced_energy_exists_unique k hcard τ hτ score).exists.choose,
    (balanced_energy_exists_unique k hcard τ hτ score).exists.choose_spec.1⟩

theorem balancedOptimizer_max {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ) (score : P→X→ℝ) :
    IsMaxOn (balancedEnergy τ score) (BalancedAlloc k) (balancedOptimizer k hcard τ hτ score).val :=
  (balanced_energy_exists_unique k hcard τ hτ score).exists.choose_spec.2

theorem balancedEnergy_continuous_joint {P X : Type*} [Fintype P] [Fintype X] (τ : ℝ) :
    Continuous (fun z : (P→X→ℝ) × (P→X→ℝ) => balancedEnergy τ z.1 z.2) := by
  unfold balancedEnergy
  apply continuous_finsetSum
  intro l _
  apply continuous_finsetSum
  intro x _
  have f : Continuous (fun u : P→X→ℝ => u l x) :=
    (continuous_apply x).comp (continuous_apply l)
  exact ((f.comp continuous_fst).mul (f.comp continuous_snd)).sub
    (continuous_const.mul ((f.comp continuous_snd).pow 2))

theorem balancedOptimizer_continuous {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ) :
    Continuous (balancedOptimizer k hcard τ hτ : (P→X→ℝ) → ↥(BalancedAlloc k)) := by
  let opt := balancedOptimizer k hcard τ hτ
  let K := BalancedAlloc (P := P) (X := X) k
  let := isCompact_iff_compactSpace.mp (balancedAlloc_compact (P := P) (X := X) k)
  apply continuous_of_isClosed_graph
  have he : (opt : (P→X→ℝ) → ↥K).graph =
      ⋂ u : ↥K, {z : (P→X→ℝ) × ↥K | balancedEnergy τ z.1 u.val≤balancedEnergy τ z.1 z.2.val} := by
    ext ⟨s,a⟩
    change opt s=a ↔ _
    rw [eq_comm (a := opt s)]
    simp only [mem_iInter]
    constructor
    · rintro rfl u
      exact balancedOptimizer_max k hcard τ hτ s u.property
    · intro h
      obtain ⟨b,_,huniq⟩ := balanced_energy_exists_unique k hcard τ hτ s
      apply Subtype.ext
      exact (huniq a.val ⟨a.property,fun u hu => h ⟨u,hu⟩⟩).trans
        (huniq (opt s).val ⟨(opt s).property,balancedOptimizer_max k hcard τ hτ s⟩).symm
  change IsClosed (opt : (P→X→ℝ) → ↥K).graph
  rw [he]
  apply isClosed_iInter
  intro u
  apply isClosed_le
  · exact (balancedEnergy_continuous_joint τ).comp (continuous_fst.prodMk continuous_const)
  · exact (balancedEnergy_continuous_joint τ).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem balancedAlloc_relabel {P X : Type*} [Fintype P] [Fintype X] {k : ℕ}
    (e : P≃P) {u : P→X→ℝ} (hu : u∈BalancedAlloc k) :
    (fun l => u (e l))∈BalancedAlloc k := by
  refine ⟨fun l x => hu.1 (e l) x,?_,fun l => hu.2.2 (e l)⟩
  intro x
  exact (e.sum_comp (fun l => u l x)).trans (hu.2.1 x)

theorem balancedEnergy_relabel {P X : Type*} [Fintype P] [Fintype X]
    (e : P≃P) (τ : ℝ) (score u : P→X→ℝ) :
    balancedEnergy τ (score ∘ e) (u ∘ e) = balancedEnergy τ score u :=
  e.sum_comp (fun l => ∑ x, (score l x*u l x-τ*(u l x)^2))

/-- The soft allocation is continuous and equivariant under any relabeling,
in particular the cyclic action on the prime number of sites. -/
theorem balancedOptimizer_relabel {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ)
    (score : P→X→ℝ) (e : P≃P) :
    (balancedOptimizer k hcard τ hτ (score ∘ e)).val =
      (balancedOptimizer k hcard τ hτ score).val ∘ e := by
  let u := balancedOptimizer k hcard τ hτ score
  have hv := balancedAlloc_relabel e u.property
  have hm : IsMaxOn (balancedEnergy τ (score ∘ e)) (BalancedAlloc k) (u.val ∘ e) := by
    intro w hw
    change balancedEnergy τ (score ∘ e) w≤balancedEnergy τ (score ∘ e) (u.val ∘ e)
    rw [balancedEnergy_relabel]
    have H : balancedEnergy τ score (w ∘ e.symm)≤balancedEnergy τ score u.val :=
      balancedOptimizer_max k hcard τ hτ score (balancedAlloc_relabel e.symm hw)
    rw [←balancedEnergy_relabel e τ score (w ∘ e.symm)] at H
    simpa [Function.comp_def] using H
  obtain ⟨b,_,huniq⟩ := balanced_energy_exists_unique k hcard τ hτ (score ∘ e)
  exact ((huniq _ ⟨(balancedOptimizer k hcard τ hτ (score ∘ e)).property,
    balancedOptimizer_max k hcard τ hτ _⟩).trans (huniq _ ⟨hv,hm⟩).symm)

#print axioms balancedOptimizer_continuous
#print axioms balancedOptimizer_relabel
end KiwiLean.P1a
