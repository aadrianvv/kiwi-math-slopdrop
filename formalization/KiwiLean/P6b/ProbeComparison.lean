import KiwiLean.P6b.ProbeFrame

/-! Simultaneous fibers combined with the chamber estimate on the base.
No independence assumption is needed on the remaining parts. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  {t : ℕ} {p C δ ρ σ η : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem Near.base_chamber (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      δ*Fintype.card (V j)) :
    ∀ᶠ j in atTop, gridVolume ((G j).comap (baseMap (e j))) ≤
      C * productWeight (baseSize (e j) (c j)) (Fintype.card (W j)) := by
  have hm := base_masses e c h.hn h.hm
  have hs : ∀ᶠ j in atTop, ∀ i, smallMass t p / 2 <
      (baseSize (e j) (c j) i:ℝ)/Fintype.card (V j) :=
    eventually_all.mpr fun i ↦ (hm i).eventually_const_lt (P.lb i)
  filter_upwards [h.order_top.eventually P.chamber,hs,hc,
    h.hn.eventually (eventually_gt_atTop 0)] with j hj hsj hcj hn
  exact hj _ _ (c j ∘ baseMap (e j)) (fun i ↦ ((lt_div_iff₀ hn).mp (hsj i)).le)
    (fun w ↦ (Nat.cast_le.mpr (cross_base (G j) (e j) (c j) w)).trans (hcj w))

def restoredRatio {X Y : Type} [Fintype X] [Fintype Y] (e : Y ⊕ U ≃ X)
    (c : X → I) (g : U → I) :=
  productWeight (restore g (baseSize e c)) (Fintype.card X) /
    productWeight (baseSize e c) (Fintype.card Y)

omit [∀ j, DecidableEq (W j)] in
theorem Near.restored_limit (h : Near t H p i₀ ρ σ G c)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I) :
    Tendsto (fun j ↦ restoredRatio (e j) (c j) g) atTop
      (𝓝 (∏ u, branchMass t p i₀ (g u))) := by
  apply restore_ratio g h.order_top _ (base_masses e c h.hn h.hm)
  exact Eventually.of_forall fun j ↦ ((Fintype.card_congr (e j)).symm.trans Fintype.card_sum).symm

theorem Near.comparison [DecidableEq U] (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I)
    (F : SimpleGraph U) [DecidableRel F.Adj] (J : U → Finset I)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      δ*Fintype.card (V j))
    (hη : 0 < η)
    (hedge : ∀ᶠ j in atTop, ∀ u w, F.Adj u w →
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w))
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests F, ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ))
    {k : ℕ} (hk : k ≤ F.edgeFinset.card) :
    Control (fun j ↦ rel t H p (G j))
      (fun j ↦ weightRatio t H (Fintype.card (V j)) (cap p (Fintype.card (V j)))
        (restore g (baseSize (e j) (c j))))
      (fun j ↦ restoredRatio (e j) (c j) g) C
      ((∏ u, ∑ i ∈ J u, branchMass t p i₀ i) / ((k:ℝ)+1)) := by
  let _ : Nonempty I := ⟨i₀⟩
  let X j := productWeight (baseSize (e j) (c j)) (Fintype.card (W j))
  let Y j := productWeight (restore g (baseSize (e j) (c j))) (Fintype.card (V j))
  refine control_of_fibers (X := X) (Y := Y) (U := fun j ↦ gridVolume (G j))
    (h.order_top.eventually (movingB_pos H P.ht P.hl P.hu))
    (Eventually.of_forall fun _ ↦ productWeight_pos _ _)
    (Eventually.of_forall fun _ ↦ productWeight_pos _ _) ?_
  intro ξ hξ
  obtain ⟨hv,hs,_⟩ := branch_minimizer P.prof P.ht P.hl P.hu i₀ P.hI
  have hh := simultaneous_sequence G e F J c hv hs h.hn h.hm h.he (h.vol P) hη hedge hsize hξ
  have hpos : 0 ≤ factor F J (branchMass t p i₀) + ξ :=
    add_nonneg (mul_nonneg (pairVolume_nonneg _)
      (prod_nonneg fun _ _ ↦ sum_nonneg fun i _ ↦ (hv i).le)) hξ.le
  filter_upwards [hh,h.base_chamber P e hc] with j hj hb
  exact hj.trans (mul_le_mul hb (add_le_add (factor_le F J hv hk) le_rfl) hpos
    (mul_nonneg (zero_le_one.trans P.hC.le) (productWeight_pos _ _).le))

#print axioms Near.comparison
end
end KiwiLean.P6b.Fibers
