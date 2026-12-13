import KiwiLean.P6b.ExactForcing

/-! Localized shapes: internal edits only, or o(n) missing edits only.
The internal count is bounded explicitly by a constant depending on p. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

def Localized {V I : Type} [Fintype V] (G : SimpleGraph V) (c : V → I)
    (α : ℝ) (K : ℕ) (ε : ℝ) :=
  (∀ i, α*Fintype.card V ≤ ((colorPart c i).card:ℝ)) ∧
  internalCount G c ≤ K ∧ (missingCount G c:ℝ) ≤ ε*Fintype.card V ∧
  internalCount G c * missingCount G c = 0

variable {I : Type} [Fintype I] [LinearOrder I] {t k : ℕ} {p ρ σ ε : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem localized_fixed (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (hg : UniformGood G c)
    (ho : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hk : ∀ j, internalCount (G j) (c j) = k) (hε : 0 < ε) :
    ∀ᶠ j in atTop, Localized (G j) (c j) (smallMass t p/2) ⌈Real.exp (2*gamma t p)⌉₊ ε := by
  have hn (j) : (0:ℝ)*Fintype.card (V j) ≤ (missingCount (G j) (c j):ℝ) := by simp
  have hK := (force_defects h prof ht hl hu hI hg ho hk le_rfl hn
    (l := k) (fun _ ↦ Nat.sub_le _ _)).1
  have hD : ∀ᶠ j in atTop, (missingCount (G j) (c j):ℝ) ≤ ε*Fintype.card (V j) := by
    by_contra! hbad
    obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently hbad
    have hh := force_defects (h.sub hφ) prof ht hl hu hI (hg.comp hφ) (ho.comp hφ)
      (fun j ↦ hk (φ j)) hε.le (fun j ↦ (hp j).le) (l := k) (fun _ ↦ Nat.sub_le _ _)
    exact hε.ne' hh.2.1
  have hHD : ∀ᶠ j in atTop, k*missingCount (G j) (c j) = 0 := by
    by_contra! hbad
    obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently hbad
    have hs (j) : 0 < missingCount (G (φ j)) (c (φ j)) :=
      Nat.pos_of_ne_zero (fun he ↦ hp j (by rw [he,mul_zero]))
    have hk' : 0 < k := Nat.pos_of_ne_zero (fun he ↦ hp 0 (by rw [he,zero_mul]))
    have hh := force_defects (h.sub hφ) prof ht hl hu hI (hg.comp hφ) (ho.comp hφ)
      (fun j ↦ hk (φ j)) le_rfl (fun j ↦ hn (φ j)) (l := k-1)
      (fun j ↦ Nat.sub_le_sub_left (hs j) k)
    exact (Nat.sub_lt hk' (Nat.zero_lt_succ 0)).not_ge hh.2.2
  obtain ⟨hb,hba,_⟩ := mass_equations ht hl hu
  have hs : ∀ᶠ j in atTop, ∀ i, smallMass t p/2 < partMass (c j) i := by
    refine eventually_all.mpr fun i ↦ (h.hm i).eventually_const_lt ?_
    unfold branchMass
    split <;> linarith only [hb,hba]
  filter_upwards [hD,hHD,hs,h.hn.eventually (eventually_gt_atTop 0)] with j h₁ h₂ h₃ h₄
  unfold Localized
  rw [hk]
  exact ⟨fun i ↦ ((lt_div_iff₀ h₄).mp (h₃ i)).le,hK,h₁,h₂⟩

private theorem fixed_internal {u : ℕ → ℕ} {K : ℕ} (h : ∀ᶠ j in atTop, u j < K) :
    ∃ (φ : ℕ → ℕ) (k : ℕ), Tendsto φ atTop atTop ∧ ∀ j, u (φ j) = k := by
  have hh : ∃ k : Fin K, ∃ᶠ j in atTop, u j = k.val := by
    by_contra hbad
    have he : ∀ᶠ j in atTop, ∀ k : Fin K, u j ≠ k.val := by
      refine eventually_all.mpr fun k ↦ ?_
      by_contra h'
      exact hbad ⟨k,h'⟩
    obtain ⟨j,hj,hj'⟩ := (he.and h).exists
    exact hj ⟨_,hj'⟩ rfl
  obtain ⟨k,hk⟩ := hh
  obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently hk
  exact ⟨φ,k.val,hφ,hp⟩

theorem localized_some [∀ j, Nonempty (V j)]
    (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (ho : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hε : 0 < ε) :
    ∃ (j : ℕ) (d : V j → I), Localized (G j) d (smallMass t p/2) ⌈Real.exp (2*gamma t p)⌉₊ ε := by
  obtain ⟨φ,d,hφ,h',hg⟩ := clean_diagonal h prof ht hl hu hI ho
  obtain ⟨K,hK⟩ := internal_bound h' prof ht hl hu hI hg
  obtain ⟨ψ,k,hψ,hk⟩ := fixed_internal hK
  obtain ⟨j,hj⟩ := (localized_fixed (h'.sub hψ) prof ht hl hu hI (hg.comp hψ)
    ((ho.comp hφ).comp hψ) hk hε).exists
  exact ⟨φ (ψ j),d (ψ j),hj⟩

#print axioms localized_fixed
#print axioms localized_some
end
end KiwiLean.P6b.Exact
