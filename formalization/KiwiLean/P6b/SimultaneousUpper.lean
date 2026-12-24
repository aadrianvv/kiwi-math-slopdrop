import KiwiLean.P6b.SimultaneousCaps

/-! Uniform simultaneous-fiber bound for any fixed finite configuration.
The error and minimum neighborhood proportion can be chosen independently.
Setting F empty gives the product loss; if F has h edges, its factor is
at most 1/(h+1). -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Nonempty I]
  {v : I → ℝ} {η ξ : ℝ}

def factor (F : SimpleGraph U) (J : U → Finset I) (v : I → ℝ) :=
  pairVolume F * ∏ u, ∑ i ∈ J u, v i

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem factor_le (F : SimpleGraph U) [DecidableRel F.Adj] (J : U → Finset I)
    (hv : ∀ i, 0 < v i) {h : ℕ} (hh : h ≤ F.edgeFinset.card) :
    factor F J v ≤ (∏ u, ∑ i ∈ J u, v i)/((h:ℝ)+1) := by
  have hp : 0 ≤ ∏ u, ∑ i ∈ J u, v i :=
    prod_nonneg fun _ _ ↦ sum_nonneg fun i _ ↦ (hv i).le
  have he := (pairVolume_bound F).trans (div_le_div_of_nonneg_left zero_le_one
    (by positivity) (add_le_add (Nat.cast_le.mpr hh) le_rfl))
  simpa only [factor,one_div,div_eq_mul_inv,mul_comm,one_mul] using mul_le_mul_of_nonneg_right he hp

omit [DecidableEq I] [Nonempty I] in
private theorem choose_error (F : SimpleGraph U) (J : U → Finset I) (v : I → ℝ)
    (hξ : 0 < ξ) :
    ∃ ε > 0, (Fintype.card (U × U):ℝ)*ε +
      pairVolume F * (∏ u, reinsertionCap (J u) v ε) < factor F J v + ξ := by
  let f (ε : ℝ) := (Fintype.card (U × U):ℝ)*ε +
      pairVolume F * (∏ u, reinsertionCap (J u) v ε)
  have hc : Continuous f := by unfold f reinsertionCap; fun_prop
  have he : f 0 = factor F J v := by simp [f,reinsertionCap,factor]
  have ht := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  rw [he] at ht
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hp.and (ht.eventually_lt_const (lt_add_of_pos_right _ hξ))).exists

theorem simultaneous_upper (F : SimpleGraph U) (J : U → Finset I)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph V) (e : W ⊕ U ≃ V) (c : W → I),
      let B := G.comap (baseMap e)
      N ≤ Fintype.card W →
      (∀ i, |partMass c i - v i| ≤ δ) →
      (mismatch B.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card W:ℝ)^2 →
      Real.exp ((Fintype.card W:ℝ)*((∑ i, v i * Real.log (v i))-δ)) ≤ gridVolume B →
      Linked G e F c J η →
      gridVolume G ≤ gridVolume B * (factor F J v + ξ) := by
  obtain ⟨ε,hε,he⟩ := choose_error F J v hξ
  obtain ⟨μ,_,δ,hδ,N,h⟩ := Box.typical_relative hv hs hε hη hε
  refine ⟨δ,hδ,N,?_⟩
  intro V W _ _ _ _ _ G e c B hn hm h₁ h₂ hl
  obtain ⟨hq,hb⟩ := h W B c hn hm h₁ h₂
  refine (simultaneous_caps G e F c J hv hs hε hε hl ?_).trans
    (mul_le_mul_of_nonneg_left he.le (gridVolume_nonneg _))
  intro t ht
  let Q := Fintype.card I * editRadius B c
  have hp : FewOutside (J t.1) (links G e c t) v ε Q =
      (fun f ↦ ∃ i ∈ (J t.1)ᶜ, Box.Few (links G e c t i) (v i-ε) Q f) := by
    funext f
    simp [FewOutside]
  change Box.restrictedVolume B (FewOutside (J t.1) (links G e c t) v ε Q) ≤ ε * gridVolume B
  rw [hp]
  exact hb _ _ Q (fun _ _ _ hx ↦ (mem_filter.mp hx).2.1)
    (fun i hi ↦ hl.2 t ht i (mem_compl.mp hi)) hq

#print axioms factor_le
#print axioms simultaneous_upper
end
end KiwiLean.P6b.Fibers
