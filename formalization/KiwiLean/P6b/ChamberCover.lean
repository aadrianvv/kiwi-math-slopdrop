import KiwiLean.P6b.FixedChamber
import KiwiLean.P6b.LeaderTail

/-! A cover of the actual clique mesh by the chambers with leader
thresholds. The resulting quantitative multipartite bound has no
assumption on edges internal to a part. -/

namespace KiwiLean.P6b.Chamber
open KiwiLean.P6a KiwiLean.P6b.Tail Finset
noncomputable section

variable {I V : Type} {m : I → ℕ} (e : (Σ i, Fin (m i)) ≃ V)

def labels (σ : Sample m) (x : V → ℕ) : Rows m :=
  fun i j ↦ x (e ⟨i,σ i j⟩)

theorem labels_injective (σ : Sample m) : Function.Injective (labels e σ) := by
  intro x y he
  funext v
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective v
  simpa only [labels,Equiv.apply_symm_apply] using congrFun (congrFun he i) ((σ i).symm j)

theorem labels_sort (x : V → ℕ) :
    ∃ σ : Sample m, ∀ i, Antitone (labels e σ x i) := by
  let f (i : I) (j : Fin (m i)) := OrderDual.toDual (x (e ⟨i,j⟩))
  exact ⟨fun i ↦ Tuple.sort (f i),fun i ↦ Tuple.monotone_sort (f i)⟩

variable [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V}

theorem fits_of_extends {σ : Sample m} {K t : ℕ} (ht : ∀ i, t < m i)
    (he : Extends G (fun i j ↦ e ⟨i,j⟩) σ t)
    {x : V → ℕ} (hx : x ∈ grid G K) (hm : ∀ i, Antitone (labels e σ x i)) :
    Fits ht K (labels e σ x) := by
  refine ⟨hm,?_⟩
  intro ℓ
  obtain ⟨p,hp,hb,hc⟩ := he ℓ
  let pick (i : I) := e ⟨i,σ i (p i)⟩
  have hi : Function.Injective pick := by
    intro i j hij
    exact congrArg Sigma.fst (e.injective hij)
  have hcl : G.IsClique ((univ.image pick : Finset V) : Set V) := by
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ,pick] using hc
  have hsum := mem_grid.mp hx _ hcl
  rw [sum_image hi.injOn] at hsum
  have h₁ := Finset.sum_erase_add univ (fun i ↦ x (pick i)) (mem_univ ℓ)
  have h₂ := Finset.sum_erase_add univ (z ht (labels e σ x)) (mem_univ ℓ)
  have hle : ∑ j ∈ univ.erase ℓ, z ht (labels e σ x) j ≤
      ∑ j ∈ univ.erase ℓ, x (pick j) := by
    apply sum_le_sum
    intro j _
    exact hm j (show p j ≤ ⟨t,ht j⟩ from hb j)
  have hlead : x (pick ℓ) = labels e σ x ℓ (first ht ℓ) :=
    congrArg (labels e σ x ℓ) (show p ℓ = first ht ℓ from Fin.ext hp)
  omega

variable [Nonempty I]

/-- Every mesh point lies in at least one of the chambers. Ties need not
be broken consistently between chambers. -/
theorem volume_of_extends (T : Sample m → ℕ) (ht : ∀ σ i, T σ < m i)
    (he : ∀ σ, Extends G (fun i j ↦ e ⟨i,j⟩) σ (T σ)) :
    gridVolume G ≤ (∑ σ, (Fintype.card I : ℝ) ^ (Fintype.card I * T σ)) /
      (Fintype.card V).factorial := by
  have hn : ∑ i, m i = Fintype.card V := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr e
  have cover (K : ℕ) (x : V → ℕ) (hx : x ∈ grid G K) :
      ∃ σ : Sample m, Fits (ht σ) K (labels e σ x) := by
    obtain ⟨σ,hm⟩ := labels_sort e x
    exact ⟨σ,fits_of_extends e (ht σ) (he σ) hx hm⟩
  simpa only [Nat.cast_sum,Nat.cast_pow] using
    grid_bound G hn T ht (labels e) (labels_injective e) cover

/-- Quantitative version of the multipartite estimate. Here J is a
deterministic upper bound on the top depth and L bounds the number
of unexposed slots below it in each part. -/
theorem multipartite_bound {Δ J L : ℕ}
    (miss : Missing G (fun i j ↦ e ⟨i,j⟩) Δ) (size : ∀ i, J + L ≤ m i)
    (hL : 0 < L) (budget : Fintype.card I * Δ ≤ J)
    {ρ : ℝ} (hρ : ρ = (Fintype.card I : ℝ) ^ (Fintype.card I) *
      (((Fintype.card I)^2 * Δ : ℕ) : ℝ) / L) (hρ' : ρ < 1) :
    gridVolume G ≤ (∏ i, ((m i).factorial : ℝ)) *
      (1 + Fintype.card I * ρ / (1-ρ)) / (Fintype.card V).factorial := by
  obtain ⟨T,bd,he,hm⟩ := exists_leader_moment miss size hL budget hρ hρ'
  have ht (σ : Sample m) (i : I) : T σ < m i := by
    have := bd σ
    have := size i
    omega
  apply (volume_of_extends e T ht he).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sample_card,Nat.cast_prod] using hm

#print axioms volume_of_extends
#print axioms multipartite_bound
end
end KiwiLean.P6b.Chamber
