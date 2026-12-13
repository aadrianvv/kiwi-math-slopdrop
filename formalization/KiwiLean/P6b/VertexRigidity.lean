import KiwiLean.P6b.SequentialReassignment
import KiwiLean.P6b.EntropySecant

/-! P6b §3: simultaneous subsequences of the closed nondegree and all
neighborhood masses. The only analytic input to the selection step is
the evaluated one-deletion inequality, stated explicitly below. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] {I : Type}

/-- Normalization uses the original vertex count in both fractions. -/
def OneDeletion (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (v : I → ℝ) (a b : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ →
  ∀ (u : ∀ j, V (φ j)) (z : ℝ) (J : Finset I), z ∈ Set.Icc (0:ℝ) 1 →
    Tendsto (fun j ↦ nonadjFrac (G (φ j)) (u j)) atTop (𝓝 z) →
    (∀ i ∉ J, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ j in atTop, η ≤ neighborMass (G (φ j)) (c (φ j)) (u j) i) →
    deletionMultiplier a b z ≤ ∑ i ∈ J, v i

theorem limit_partMass_le (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (u : ∀ j, V j) (v w : I → ℝ) (z : ℝ) (J : Finset I)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (hz : Tendsto (fun j ↦ nonadjFrac (G j) (u j)) atTop (𝓝 z))
    (hw : ∀ i, Tendsto (fun j ↦ neighborMass (G j) (c j) (u j) i) atTop (𝓝 (w i)))
    (hJ : ∀ i ∈ J, w i = 0) : (∑ i ∈ J, v i) ≤ z := by
  have h₁ := tendsto_finsetSum J (fun i _ ↦ hp i)
  have h₂ := hz.add (tendsto_finsetSum J (fun i _ ↦ hw i))
  rw [sum_eq_zero hJ,add_zero] at h₂
  exact le_of_tendsto_of_tendsto' h₁ h₂ (fun j ↦ partMass_le_nonadj (G j) (c j) (u j) J)

variable [∀ j, Nonempty (V j)] [Fintype I]

theorem vertex_profile_subseq (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (u : ∀ j, V j) :
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∃ (z : ℝ) (w : I → ℝ),
      z ∈ Set.Icc (0:ℝ) 1 ∧ (∀ i, w i ∈ Set.Icc (0:ℝ) 1) ∧
      Tendsto (fun j ↦ nonadjFrac (G (ψ j)) (u (ψ j))) atTop (𝓝 z) ∧
      ∀ i, Tendsto (fun j ↦ neighborMass (G (ψ j)) (c (ψ j)) (u (ψ j)) i)
        atTop (𝓝 (w i)) := by
  let F (j : ℕ) (k : Option I) : ℝ :=
    match k with
    | none => nonadjFrac (G j) (u j)
    | some i => neighborMass (G j) (c j) (u j) i
  let A := Set.pi Set.univ (fun _ : Option I ↦ Set.Icc (0:ℝ) 1)
  have ha : IsCompact A := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hF (j : ℕ) : F j ∈ A := by
    intro k _
    cases k with
    | none => exact ⟨nonadjFrac_nonneg _ _,nonadjFrac_le_one _ _⟩
    | some i =>
      change neighborMass (G j) (c j) (u j) i ∈ Set.Icc (0:ℝ) 1
      unfold neighborMass
      exact ⟨by positivity,(div_le_one (by positivity)).mpr (Nat.cast_le.mpr (card_le_univ _))⟩
  obtain ⟨g,hg,ψ,hψ,ht⟩ := ha.tendsto_subseq hF
  have h := tendsto_pi_nhds.mp ht
  exact ⟨ψ,hψ,g none,(fun i ↦ g (some i)),hg none (Set.mem_univ _),
    (fun i ↦ hg (some i) (Set.mem_univ _)),h none,fun i ↦ h (some i)⟩

/-- Apply strict secant rigidity to the zero-neighbor classes on each
subsequence, then recover the outside missing fraction by an identity. -/
theorem oneDeletion_sparse [DecidableEq I] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I) (small : I)
    {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (if i = small then b else a)))
    (hdel : OneDeletion G c (fun i ↦ if i = small then b else a) a b) :
    SparseAssignments G c := by
  unfold SparseAssignments Uniform.SparseChoices
  intro φ hφ u
  obtain ⟨ψ,hψ,z,w,hz₀,hw₀,hz,hw⟩ :=
    vertex_profile_subseq (V := fun j ↦ V (φ j)) (fun j ↦ G (φ j)) (fun j ↦ c (φ j)) u
  let J := univ.filter (fun i ↦ w i = 0)
  have hmass (i : I) : Tendsto (fun j ↦ partMass (c (φ (ψ j))) i) atTop
      (𝓝 (if i = small then b else a)) :=
    (hp i).comp (hφ.comp hψ).tendsto_atTop
  have hlo := hdel (φ ∘ ψ) (hφ.comp hψ) (fun j ↦ u (ψ j)) z J hz₀ hz
  have hl : deletionMultiplier a b z ≤ ∑ i ∈ J, if i = small then b else a := by
    apply hlo
    intro i hi
    have hpos : 0 < w i := lt_of_le_of_ne (hw₀ i).1
      (fun he ↦ hi (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
    exact ⟨w i / 2,half_pos hpos,((tendsto_order.mp (hw i)).1 (w i / 2) (half_lt_self hpos)).mono
      (fun _ hh ↦ hh.le)⟩
  have hu := limit_partMass_le (V := fun j ↦ V (φ (ψ j)))
    (fun j ↦ G (φ (ψ j))) (fun j ↦ c (φ (ψ j))) (fun j ↦ u (ψ j))
    (fun i ↦ if i = small then b else a) w z J hmass hz hw
    (fun i hi ↦ (mem_filter.mp hi).2)
  obtain ⟨i,hJ,hzi⟩ := deletion_rigidity hb hab small J hl hu
  have hi : i ∈ J := by rw [hJ]; exact mem_singleton_self _
  have hwz : w i = 0 := (mem_filter.mp hi).2
  have hw' := hw i
  rw [hwz] at hw'
  refine ⟨ψ,hψ,i,hw',?_⟩
  simp_rw [outsideMiss_eq]
  have h := (hz.add hw').sub (hmass i)
  rw [add_zero,← hzi,sub_self] at h
  exact h

#print axioms vertex_profile_subseq
#print axioms oneDeletion_sparse
end
end KiwiLean.P6b
