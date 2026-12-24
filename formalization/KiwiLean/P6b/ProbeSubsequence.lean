import KiwiLean.P6b.VertexRigidity
import KiwiLean.P6b.SimultaneousCaps

/-! Compactness for a fixed finite set of omitted vertices. A single
positive threshold works simultaneously for every returned vertex and
every non-negligible neighboring class. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Classical Topology
noncomputable section

variable {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  {U I : Type} [Fintype U] [DecidableEq U] [Fintype I]

theorem probe_subseq (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (e : ∀ j, W j ⊕ U ≃ V j) (c : ∀ j, V j → I) (v : I → ℝ)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i))) :
    ∃ (φ : ℕ → ℕ) (z : U → ℝ) (J : U → Finset I) (η : ℝ), StrictMono φ ∧ 0 < η ∧
      (∀ u, Tendsto (fun j ↦ nonadjFrac (G (φ j)) (returned (e (φ j)) u)) atTop (𝓝 (z u))) ∧
      (∀ u, (∑ i ∈ J u, v i) ≤ z u) ∧
      (∀ u, ∀ i ∈ J u, Tendsto (fun j ↦ neighborMass (G (φ j)) (c (φ j))
        (returned (e (φ j)) u) i) atTop (𝓝 0)) ∧
      ∀ᶠ j in atTop, ∀ t ∈ tests (⊥ : SimpleGraph U), ∀ i ∉ J t.1,
        η * Fintype.card (V (φ j)) ≤ ((pairNeighbors (G (φ j)) (c (φ j))
          (returned (e (φ j)) t.1) (returned (e (φ j)) t.2) i).card:ℝ) := by
  let F (j : ℕ) (k : U × Option I) : ℝ :=
    match k.2 with
    | none => nonadjFrac (G j) (returned (e j) k.1)
    | some i => neighborMass (G j) (c j) (returned (e j) k.1) i
  let A := Set.pi Set.univ (fun _ : U × Option I ↦ Set.Icc (0:ℝ) 1)
  have ha : IsCompact A := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hF (j : ℕ) : F j ∈ A := by
    rintro ⟨u,o⟩ _
    cases o with
    | none =>
      exact ⟨nonadjFrac_nonneg _ _,nonadjFrac_le_one _ _⟩
    | some i =>
      change neighborMass (G j) (c j) (returned (e j) u) i ∈ Set.Icc (0:ℝ) 1
      unfold neighborMass
      exact ⟨by positivity,(div_le_one (by positivity)).mpr (Nat.cast_le.mpr (card_le_univ _))⟩
  obtain ⟨g,hg,φ,hφ,hg'⟩ := ha.tendsto_subseq hF
  let z (u : U) := g (u,none)
  let w (u : U) (i : I) := g (u,some i)
  let J (u : U) := univ.filter (fun i ↦ w u i = 0)
  have hz (u : U) : Tendsto (fun j ↦ nonadjFrac (G (φ j)) (returned (e (φ j)) u))
      atTop (𝓝 (z u)) := tendsto_pi_nhds.mp hg' (u,none)
  have hw (u : U) (i : I) : Tendsto (fun j ↦ neighborMass (G (φ j)) (c (φ j))
      (returned (e (φ j)) u) i) atTop (𝓝 (w u i)) := tendsto_pi_nhds.mp hg' (u,some i)
  have hv : ∀ᶠ n : ℕ in atTop, ∀ u i, i ∉ J u → 1/((n:ℝ)+1) < w u i := by
    refine eventually_all.mpr fun u ↦ eventually_all.mpr fun i ↦ ?_
    by_cases h : i ∈ J u
    · exact Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    have hpos : 0 < w u i := lt_of_le_of_ne (hg (u,some i) (Set.mem_univ _)).1
      (fun he ↦ h (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hpos).mono
      (fun _ hn _ ↦ hn)
  obtain ⟨n,hn⟩ := hv.exists
  let η := 1/((n:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨φ,z,J,η,hφ,hη,hz,?_,?_,?_⟩
  · intro u
    exact limit_partMass_le (V := fun j ↦ V (φ j)) (fun j ↦ G (φ j)) (fun j ↦ c (φ j))
      (fun j ↦ returned (e (φ j)) u) v (w u) (z u) (J u)
      (fun i ↦ (hm i).comp hφ.tendsto_atTop) (hz u) (hw u) (fun _ hi ↦ (mem_filter.mp hi).2)
  · intro u i hi
    have hh := hw u i
    rw [show w u i = 0 from (mem_filter.mp hi).2] at hh
    exact hh
  · have hh : ∀ᶠ j in atTop, ∀ u i, i ∉ J u →
        η ≤ neighborMass (G (φ j)) (c (φ j)) (returned (e (φ j)) u) i := by
      refine eventually_all.mpr fun u ↦ eventually_all.mpr fun i ↦ ?_
      by_cases hi : i ∈ J u
      · exact Eventually.of_forall (fun _ h ↦ (h hi).elim)
      exact ((hw u i).eventually_const_lt (hn u i hi)).mono (fun _ h _ ↦ h.le)
    filter_upwards [hh] with j hj
    rintro ⟨u,u'⟩ hu i hi
    have he : u = u' := by simpa [tests] using hu
    subst u'
    have hpair : pairNeighbors (G (φ j)) (c (φ j)) (returned (e (φ j)) u)
        (returned (e (φ j)) u) i =
        neighborsFor (G (φ j)) (c (φ j)) (returned (e (φ j)) u) i := by
      ext x
      simp [pairNeighbors]
    have h := hj u i hi
    unfold neighborMass at h
    exact ((le_div_iff₀ (by positivity)).mp h).trans_eq (congrArg (fun s : Finset (V (φ j)) ↦
      (s.card:ℝ)) hpair.symm)

#print axioms probe_subseq
end
end KiwiLean.P6b.Spread
