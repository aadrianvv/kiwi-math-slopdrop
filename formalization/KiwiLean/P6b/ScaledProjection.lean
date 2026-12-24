import KiwiLean.P6b.ScaledPairs
import KiwiLean.P6b.TwoPartProjection

/-! Simultaneous fibers over arbitrary codimension, with a single
exceptional event and component-dependent pair caps. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {V W U : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U]

theorem scaled_projection (G : SimpleGraph V) (e : W ⊕ U ≃ V)
    (F : SimpleGraph U) (c : U → ℝ) (hn : ∀ u, 0 ≤ c u)
    (hC : ∀ u v, F.Adj u v → c u = c v)
    (P : (W → ℝ) → Prop) (hP : Box.Down P)
    (hcap : ∀ x : V → ℝ, Feasible G x → ¬P (x ∘ baseMap e) →
      (∀ u, x (returned e u) ≤ c u) ∧
      (∀ u v, F.Adj u v → x (returned e u) + x (returned e v) ≤ c u)) :
    gridVolume G ≤ Box.restrictedVolume (G.comap (baseMap e)) P +
      gridVolume (G.comap (baseMap e)) * (pairVolume F * ∏ u, c u) := by
  have ht : Tendsto (fun K : ℕ ↦ (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun K : ℕ ↦ ∏ u, (c u+2/K)) atTop (𝓝 (∏ u, c u)) := by
    refine tendsto_finsetProd univ fun u _ ↦ ?_
    simpa only [add_zero] using (ht.const_div_atTop (2:ℝ)).const_add (c u)
  have lim := ((pairVolume_tendsto F).comp (scale_atTop c)).mul hh
  apply projected_volume G e P hP lim
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have h {z : U → ℕ} (hz : z ∈ returning G e P K) :
      (∀ u, (z u:ℝ)/K ≤ c u) ∧
      ∀ u v, F.Adj u v → (z u:ℝ)/K+(z v:ℝ)/K ≤ c u := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hbad⟩ := mem_filter.mp hx
    have hf : Feasible G (fun u ↦ (x u:ℝ)/K) := by
      intro S hS
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,div_le_one hk]
      exact_mod_cast mem_grid.mp hx S hS
    exact hcap _ hf hbad
  refine scaled_pairs F c hn hC hK _ (fun _ hz u ↦ (div_le_iff₀ hk).mp ((h hz).1 u)) ?_
  intro z hz u v huv
  rw [← div_le_iff₀ hk,add_div]
  exact (h hz).2 u v huv

theorem projected_le (G : SimpleGraph V) (e : W ⊕ U ≃ V) :
    gridVolume G ≤ gridVolume (G.comap (baseMap e)) := by
  let P := fun _ : W → ℝ ↦ False
  have hh : Box.Down P := by intro _ _ _ h; exact False.elim h
  have hv : Box.restrictedVolume (G.comap (baseMap e)) P = 0 := by
    symm
    refine tendsto_nhds_unique ?_ (Box.restricted_limit _ _ hh)
    simp only [Box.restrictedGrid,P,filter_false,card_empty,Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  have ht := scaled_projection G e ⊥ (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ rfl) P hh (by
      intro x hx _
      constructor
      · intro u
        simpa using hx {returned e u} (by simp)
      · simp)
  rw [hv,zero_add,prod_const_one,mul_one] at ht
  have hpair : pairVolume (⊥ : SimpleGraph U) ≤ 1 := by
    exact (pairVolume_bound _).trans ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  exact ht.trans (mul_le_of_le_one_right (gridVolume_nonneg _) hpair)

#print axioms scaled_projection
#print axioms projected_le
end
end KiwiLean.P6b.Fibers
