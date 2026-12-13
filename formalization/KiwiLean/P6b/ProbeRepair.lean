import KiwiLean.P6b.ProbeFrame

/-! At zero offset all assigned vertices have their true type.
Recolouring those vertices leaves the limiting partition unchanged
and restores the required degree bound on the entire graph. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  {t : ℕ} {p C δ ρ σ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Fintype (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

omit [Fintype I] in
theorem Near.place (h : Near t H p i₀ ρ σ G c) (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I) :
    Near t H p i₀ ρ σ G (fun j ↦ placed (e j) (c j) g) := by
  refine ⟨h.hn,h.hx,?_,?_,h.hcap,h.hρ,h.hscore,h.hσ,h.hratio⟩
  · intro i
    have hh := restore_masses g h.order_top (base_masses e c h.hn h.hm) i
    refine hh.congr' (Eventually.of_forall fun j ↦ ?_)
    change _ = ((colorPart (placed (e j) (c j) g) i).card:ℝ) / Fintype.card (V j)
    rw [placed_size]
  · have hh := h.he.add ((h.hn.const_div_atTop (Fintype.card U:ℝ)).const_mul 2)
    rw [mul_zero,add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
    filter_upwards [h.hn.eventually (eventually_gt_atTop 0)] with j hj
    let d := placed (e j) (c j) g
    let n : ℝ := Fintype.card (V j)
    have hm : (mismatch (G j).Adj (fun x y ↦ d x ≠ d y):ℝ) ≤
        (mismatch (G j).Adj (fun x y ↦ c j x ≠ c j y):ℝ) + 2 * Fintype.card U * n := by
      have hh' := (relabel_mismatch (G j) (c j) d).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (placed_moves (e j) (c j) g))) _)
      unfold n
      exact_mod_cast hh'
    have hn' : 0 < n := hj
    refine (div_le_div_of_nonneg_right hm (sq_nonneg n)).trans_eq ?_
    rw [add_div]
    change _ = _ / n^2 + 2 * ((Fintype.card U:ℝ)/n)
    congr 1
    field_simp

omit [Fintype I] [∀ j, Fintype (W j)] in
theorem Near.repaired_degrees (h : Near t H p i₀ ρ σ G c)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I) (hδ : 0 < δ)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (δ/2)*Fintype.card (V j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop
      (𝓝 (branchMass t p i₀ (g u))))
    (hm : ∀ u, Tendsto (fun j ↦ neighborMass (G j) (c j) (returned (e j) u) (g u))
      atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ x, ((crossMiss (G j) (placed (e j) (c j) g) x).card:ℝ) ≤
      δ*Fintype.card (V j) := by
  have hx : ∀ᶠ j in atTop, ∀ u,
      ((outsideMiss (G j) (c j) (returned (e j) u) (g u)).card:ℝ) / Fintype.card (V j) < δ/2 := by
    refine eventually_all.mpr fun u ↦ ?_
    have ht := ((hz u).add (hm u)).sub (h.hm (g u))
    rw [add_zero,sub_self] at ht
    simpa only [outsideMiss_eq] using ht.eventually_lt_const (half_pos hδ)
  filter_upwards [hc,hx,h.hn.eventually (eventually_gt_atTop 0),
    (h.hn.const_div_atTop (Fintype.card U:ℝ)).eventually_lt_const (half_pos hδ)]
    with j h₁ h₂ hn h₃
  intro x
  let d := placed (e j) (c j) g
  have ho : ((outsideMiss (G j) (c j) x (d x)).card:ℝ) ≤ (δ/2)*Fintype.card (V j) := by
    obtain ⟨w|u,rfl⟩ := (e j).surjective x
    · change ((outsideMiss _ _ _ (placed _ _ _ (baseMap (e j) w))).card:ℝ) ≤ _
      rw [placed_left]
      exact h₁ w
    · change ((outsideMiss _ _ _ (placed _ _ _ (returned (e j) u))).card:ℝ) ≤ _
      rw [placed_right]
      exact ((div_lt_iff₀ hn).mp (h₂ u)).le
  have hh : ((crossMiss (G j) d x).card:ℝ) ≤
      ((outsideMiss (G j) (c j) x (d x)).card:ℝ) + Fintype.card U := by
    exact_mod_cast (relabel_crossMiss (G j) (c j) d x).trans
      (Nat.add_le_add_left (placed_moves (e j) (c j) g) _)
  linarith only [hh,ho,(div_lt_iff₀ hn).mp h₃]

#print axioms Near.place
#print axioms Near.repaired_degrees
end
end KiwiLean.P6b.Fibers
