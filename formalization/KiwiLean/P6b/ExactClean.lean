import KiwiLean.P6b.ExactRepair

/-! At any prescribed tolerance, on a tail subsequence one has a
single coloring with uniform degree bounds on all the vertices. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {t : ℕ} {p C δ ρ σ τ η : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}


set_option maxHeartbeats 650000 in
theorem clean_core [∀ j, Nonempty (V j)]
    (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hopt : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hτ : 0 < τ) (hC : C*charge (largeMass t p) (τ/2) < 1)
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      min δ (τ/2)*Fintype.card (V j)) :
    ∃ (φ : ℕ → ℕ) (d : ∀ j, V (φ j) → I), Tendsto φ atTop atTop ∧
      Near (V := fun j ↦ V (φ j)) t H p i₀ ρ σ (fun j ↦ G (φ j)) d ∧
      ∀ᶠ j in atTop, ∀ x, ProbeGood (G (φ j)) (d j) τ x := by
  obtain ⟨φ,z,J,η,hφ,hη,hz,hs,hm,hsize⟩ := probe_subseq G e c _ h.hm
  have hh := hφ.tendsto_atTop
  let W' j := W (φ j)
  let e' (j : ℕ) : W' j ⊕ U ≃ V (φ j) := e (φ j)
  have h' := h.sub hh
  obtain ⟨g,hg,hg',hg''⟩ := h'.assign (W := W') P e' J hz hη hsize
  have hc' := (hh.eventually hc).mono fun j hj w ↦ (hj w).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hc'' := (hh.eventually hc).mono fun j hj w ↦ (hj w).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hctrl := h'.comparison (W := W') P e' g ⊥ J hc' hη
    (Eventually.of_forall fun _ _ _ h' ↦ False.elim h') hsize (k := 0) (Nat.zero_le _)
  rw [Nat.cast_zero,zero_add,div_one] at hctrl
  have hgap := charged_energy (W := W') h' P (hopt.comp hh) (half_pos hτ) hC e' g z
    (fun u ↦ ∑ i ∈ J u, branchMass t p i₀ i) (hh.eventually hi) hz hg' hs hg'' hctrl
  exact ⟨φ,_,hh,h'.place (W := W') e' g,
    repaired_good (W := W') h' e' g hτ (hh.eventually hi) hc'' hz hgap (fun u ↦ hm u _ (hg u))⟩

theorem clean_subseq {L : Type} [Fintype L] [LinearOrder L] {i : L}
    {b : ∀ j, V j → L} [∀ j, Nonempty (V j)]
    (h : Near t H p i ρ σ G b) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card L = t+1)
    (hopt : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hτ : 0 < τ) :
    ∃ (φ : ℕ → ℕ) (d : ∀ j, V (φ j) → L), Tendsto φ atTop atTop ∧
      Near (V := fun j ↦ V (φ j)) t H p i ρ σ (fun j ↦ G (φ j)) d ∧
      ∀ᶠ j in atTop, ∀ x, ProbeGood (G (φ j)) (d j) τ x := by
  obtain ⟨hb,hba,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  have hq := charge_pos ha (half_pos hτ)
  have hr := charge_lt_one ha (half_pos hτ)
  obtain ⟨C,hC,hC'⟩ := exists_between (show 1 < 1 / charge (largeMass t p) (τ/2) from
    (lt_div_iff₀ hq).mpr (by rwa [one_mul]))
  obtain ⟨δ,P⟩ := params_exists prof ht hl hu i hI hC
  obtain ⟨φ,K,d,e,hφ,hm,he,hi,hc⟩ := bounded_core prof ht hl hu i hI G b h.hn h.hx h.hm h.he
    h.hρ h.hscore (lt_min P.hδ (half_pos hτ))
  have hh := hφ.tendsto_atTop
  have h' : Near (V := fun j ↦ V (φ j)) t H p i ρ σ (fun j ↦ G (φ j)) d :=
    ⟨h.hn.comp hh,h.hx.comp hh,hm,he,hh.eventually h.hcap,h.hρ,hh.eventually h.hscore,
      h.hσ,hh.eventually h.hratio⟩
  obtain ⟨ψ,d',hψ,hnear,hgood⟩ := clean_core (W := fun j ↦ Fin (Fintype.card (V (φ j))-K))
    h' P (hopt.comp hh) hτ ((lt_div_iff₀ hq).mp hC') e hi hc
  exact ⟨φ ∘ ψ,d',hh.comp hψ,hnear,hgood⟩

#print axioms clean_core
#print axioms clean_subseq
end
end KiwiLean.P6b.Exact
