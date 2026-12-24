import KiwiLean.P6b.SequentialReassignment

/-! P6b §3. After reassignment there are eventually no internal edges.
The analytic input is isolated in PairDeletionCheck: the lower and
upper inequalities for a putative edge along a subsequence. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] {I : Type}

/-- What the evaluated two-vertex inequalities imply for a persistent
edge. The two endpoints need not themselves be labeled i in this input. -/
def PairDeletionCheck (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (d : ∀ j, V j → I) (v : I → ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (u w : ∀ j, V (φ j)) (i : I),
    (∀ j, (G (φ j)).Adj (u j) (w j)) →
    Tendsto (fun j ↦ nonadjFrac (G (φ j)) (u j)) atTop (𝓝 (v i)) →
    Tendsto (fun j ↦ nonadjFrac (G (φ j)) (w j)) atTop (𝓝 (v i)) →
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ ℓ, ℓ ≠ i →
      η * Fintype.card (V (φ j)) ≤
        ((pairNeighbors (G (φ j)) (d (φ j)) (u j) (w j) ℓ).card : ℝ)) →
    v i ^ 2 ≤ v i ^ 2 / 2

/-- At each reassigned vertex the new part proportion differs from
its closed nondegree proportion by at most the two defect rates. -/
private theorem endpoint_nonadj (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (d : ∀ j, V j → I) (v : I → ℝ) (Δ : ℕ → ℕ)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ) / Fintype.card (V j)) atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j ∧
      (neighborsFor (G j) (d j) u (d j u)).card ≤ Δ j)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : ∀ j, V (φ j)) (i : I)
    (hu : ∀ j, d (φ j) (u j) = i) :
    Tendsto (fun j ↦ nonadjFrac (G (φ j)) (u j)) atTop (𝓝 (v i)) := by
  have h₁ : Tendsto (fun j ↦ ((crossMiss (G (φ j)) (d (φ j)) (u j)).card : ℝ) /
      Fintype.card (V (φ j))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) ?_
      (hΔ.comp hφ.tendsto_atTop)
    filter_upwards [hφ.tendsto_atTop.eventually hs] with j hj
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hj (u j)).1) (by positivity)
  have h₂ : Tendsto (fun j ↦ neighborMass (G (φ j)) (d (φ j)) (u j)
      (d (φ j) (u j))) atTop (𝓝 0) := by
    unfold neighborMass
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) ?_
      (hΔ.comp hφ.tendsto_atTop)
    filter_upwards [hφ.tendsto_atTop.eventually hs] with j hj
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hj (u j)).2) (by positivity)
  have h := (h₁.add ((hp i).comp hφ.tendsto_atTop)).sub h₂
  rw [zero_add,sub_zero] at h
  refine h.congr' ?_
  filter_upwards with j
  simp only [Function.comp_apply,crossMiss_eq,hu]
  ring

variable [∀ j, Nonempty (V j)] [Fintype I] [Nonempty I]

/-- A common positive fraction of each *other* class remains in the
common neighborhood. The fraction does not depend on the class. -/
private theorem other_pairs (G : ∀ j, SimpleGraph (V j))
    (d : ∀ j, V j → I) (v : I → ℝ) (Δ : ℕ → ℕ)
    (hv : ∀ i, 0 < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ) / Fintype.card (V j)) atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j ∧
      (neighborsFor (G j) (d j) u (d j u)).card ≤ Δ j)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (u w : ∀ j, V (φ j)) (i : I)
    (hu : ∀ j, d (φ j) (u j) = i) (hw : ∀ j, d (φ j) (w j) = i) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ ℓ, ℓ ≠ i →
      η * Fintype.card (V (φ j)) ≤
        ((pairNeighbors (G (φ j)) (d (φ j)) (u j) (w j) ℓ).card : ℝ) := by
  classical
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset I) v univ_nonempty
  refine ⟨v a/2,half_pos (hv a),eventually_all.mpr ?_⟩
  intro ℓ
  have hlt : v a/2 < v ℓ := (half_lt_self (hv a)).trans_le (ha ℓ (mem_univ _))
  have hlim := ((hp ℓ).sub (hΔ.const_mul (2 : ℝ))).comp hφ.tendsto_atTop
  rw [mul_zero,sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hlt),hφ.tendsto_atTop.eventually hs]
    with j hj hk
  intro hℓ
  have hpairs := pair_neighbors_lower (G (φ j)) (d (φ j)) (u j) (w j) ℓ
    (by rw [hu]; exact hℓ.symm) (by rw [hw]; exact hℓ.symm)
  have hb : (colorPart (d (φ j)) ℓ).card ≤
      (pairNeighbors (G (φ j)) (d (φ j)) (u j) (w j) ℓ).card + 2*Δ (φ j) := by
    have h₁ := (hk (u j)).1
    have h₂ := (hk (w j)).1
    omega
  have hb' : ((colorPart (d (φ j)) ℓ).card : ℝ) ≤
      ((pairNeighbors (G (φ j)) (d (φ j)) (u j) (w j) ℓ).card : ℝ) + 2*Δ (φ j) := by
    exact_mod_cast hb
  change v a/2 < ((colorPart (d (φ j)) ℓ).card : ℝ)/Fintype.card (V (φ j)) -
    2*((Δ (φ j) : ℝ)/Fintype.card (V (φ j))) at hj
  rw [← mul_div_assoc,← sub_div,lt_div_iff₀ (by positivity)] at hj
  linarith only [hj,hb']

/-- If an edge persists, pass to a subsequence in one fixed class i.
Its two endpoints have limiting nondegree vᵢ, and each other class
contains linearly many common neighbors. The deletion check would
then imply vᵢ² ≤ vᵢ²/2, contrary to vᵢ > 0. -/
theorem eventually_independent (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (d : ∀ j, V j → I) (v : I → ℝ) (Δ : ℕ → ℕ)
    (hv : ∀ i, 0 < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ) / Fintype.card (V j)) atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j ∧
      (neighborsFor (G j) (d j) u (d j u)).card ≤ Δ j)
    (htwo : PairDeletionCheck G d v) :
    ∀ᶠ j in atTop, ∀ u w, (G j).Adj u w → d j u ≠ d j w := by
  have hgood : ∀ᶠ j in atTop, ∀ i, ¬∃ u w, (G j).Adj u w ∧ d j u = i ∧ d j w = i := by
    refine eventually_all.mpr ?_
    intro i
    by_contra hbad
    have hfreq : ∃ᶠ j in atTop, ∃ u w, (G j).Adj u w ∧ d j u = i ∧ d j w = i := hbad
    obtain ⟨ψ,hψ,hpψ⟩ := exists_seq_forall_of_frequently hfreq
    obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hψ
    let φ := ψ ∘ θ
    have hbad' (j : ℕ) : ∃ u w, (G (φ j)).Adj u w ∧ d (φ j) u = i ∧ d (φ j) w = i :=
      hpψ (θ j)
    choose u w he using hbad'
    have hu := fun j ↦ (he j).2.1
    have hw := fun j ↦ (he j).2.2
    have hlow := htwo φ hφ u w i (fun j ↦ (he j).1)
      (endpoint_nonadj G d v Δ hp hΔ hs φ hφ u i hu)
      (endpoint_nonadj G d v Δ hp hΔ hs φ hφ w i hw)
      (other_pairs G d v Δ hv hp hΔ hs φ hφ u w i hu hw)
    exact (half_lt_self (pow_pos (hv i) 2)).not_ge hlow
  filter_upwards [hgood] with j hj
  exact fun u w huw he ↦ hj (d j w) ⟨u,w,huw,he,rfl⟩

/-- Combined endpoint from the one-vertex sparse assignments and the
two-vertex deletion check on the reassigned partition. -/
theorem reassign_independent [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (v : I → ℝ) (hv : ∀ i, 0 < v i)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (hm : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hs : SparseAssignments G c)
    (htwo : ∀ d : ∀ j, V j → I,
      (∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i))) →
      Tendsto (fun j ↦ editRate (G j) (d j)) atTop (𝓝 0) → PairDeletionCheck G d v) :
    ∃ (d : ∀ j, V j → I) (Δ : ℕ → ℕ),
      (∀ i, Tendsto (fun j ↦ partMass (d j) i) atTop (𝓝 (v i))) ∧
      Tendsto (fun j ↦ editRate (G j) (d j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (Δ j : ℝ) / Fintype.card (V j)) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ u, (crossMiss (G j) (d j) u).card ≤ Δ j) ∧
      (∀ᶠ j in atTop, ∀ u w, (G j).Adj u w → d j u ≠ d j w) := by
  obtain ⟨d,Δ,hd,he,hΔ,hw⟩ := reassign_graphs_both G c v hv hp hm hs
  exact ⟨d,Δ,hd,he,hΔ,hw.mono (fun _ h u ↦ (h u).1),
    eventually_independent G d v Δ hv hd hΔ hw (htwo d hd he)⟩

#print axioms PairDeletionCheck
#print axioms eventually_independent
#print axioms reassign_independent
end
end KiwiLean.P6b
