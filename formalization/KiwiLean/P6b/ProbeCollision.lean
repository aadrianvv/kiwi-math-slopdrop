import KiwiLean.P6b.ProbeComparison
import KiwiLean.P6b.ProbeAssign
import KiwiLean.P6b.ProfileOffsets

/-! Corrected collision estimate including every removed vertex, and
its consequence for the unbounded real displacement from the target.
The only structural assumption here is independence on the base. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  {t : ℕ} {p ρ σ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem Near.corrected (h : Near t H p i₀ ρ σ G c)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y)) :
    ∀ᶠ j in atTop, (∑ i, (restore g (baseSize (e j) (c j)) i:ℝ)^2) +
      2*Fintype.card (V j)*correction g ((Fintype.card U:ℝ)^2) (Fintype.card (V j))
        (baseSize (e j) (c j)) (fun u ↦ nonadjFrac (G j) (returned (e j) u)) ≤
      cap p (Fintype.card (V j)) * (Fintype.card (V j):ℝ)^2 := by
  filter_upwards [hi,h.hcap,h.hn.eventually (eventually_gt_atTop (Fintype.card U:ℝ))]
    with j hj hc hn
  have hw : 0 < (Fintype.card (W j):ℝ) := by rw [split_card (e j)]; exact sub_pos.mpr hn
  let _ : Nonempty (W j) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hw)
  have hn' := lt_of_le_of_lt (Nat.cast_nonneg _) hn
  exact restore_collision g (Nat.cast_pos.mp hn')
    (split_collision (G j) (e j) (c j ∘ baseMap (e j)) hj hn' hc)

variable {C δ : ℝ}

set_option maxHeartbeats 650000 in
theorem Near.energy (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I) (z s : U → ℝ)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hs : ∀ u, branchMass t p i₀ (g u) ≤ s u)
    (hsz : ∀ u, s u ≤ z u)
    (ht : ∀ u, s u = branchMass t p i₀ (g u) ∨ branchMass t p i₀ (g u) = largeMass t p)
    (hctrl : Control (fun j ↦ rel t H p (G j))
      (fun j ↦ weightRatio t H (Fintype.card (V j)) (cap p (Fintype.card (V j)))
        (restore g (baseSize (e j) (c j))))
      (fun j ↦ restoredRatio (e j) (c j) g) C (∏ u, s u)) :
    ∃ (φ : ℕ → ℕ) (d : ℝ), StrictMono φ ∧ 0 ≤ d ∧
      Tendsto (fun j ↦ (restore g (baseSize (e (φ j)) (c (φ j))) i₀:ℝ) -
        target t p (Fintype.card (V (φ j)))) atTop (𝓝 d) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, rel t H p (G (φ j)) ≤
        C*Real.exp (-(gamma t p)*d)+ξ) ∧
      (d = 0 → (∀ u, z u = branchMass t p i₀ (g u)) ∧
        Tendsto (fun j ↦ weightRatio t H (Fintype.card (V (φ j))) (cap p (Fintype.card (V (φ j))))
          (restore g (baseSize (e (φ j)) (c (φ j))))) atTop (𝓝 1)) := by
  obtain ⟨hb,hba,_⟩ := mass_equations P.ht P.hl P.hu
  have hv := (branch_minimizer P.prof P.ht P.hl P.hu i₀ P.hI).1
  have hv' (u : U) := hv (g u)
  have hc := zero_lt_one.trans P.hC
  have hD := prod_pos (s := univ) (f := fun u ↦ branchMass t p i₀ (g u)) (fun u _ ↦ hv' u)
  have hm := base_masses e c h.hn h.hm
  have hr := h.restored_limit e g
  obtain ⟨ε,hε,hw⟩ := hctrl.lower hc
    (prod_nonneg fun u _ ↦ (hv' u).le.trans (hs u)) hD hr h.hσ h.hratio
  have hsum : ∀ᶠ j in atTop, ∑ i, restore g (baseSize (e j) (c j)) i = Fintype.card (V j) := by
    refine Eventually.of_forall fun j ↦ ?_
    rw [restore_sum,base_total]
    exact ((Fintype.card_congr (e j)).symm.trans Fintype.card_sum).symm
  have hlim := correction_limit g ((Fintype.card U:ℝ)^2) h.order_top hm hz
  have ha := absorb_mass (hb.trans hba) hv' hs hsz ht
  obtain ⟨φ,d,R,hφ,hd,_,hd',hR,_,hB,hzero⟩ :=
    factorial_upper i₀ P.hI P.prof P.ht P.hl P.hu (gamma_pos P.ht P.hl P.hu)
      h.order_top ((cap_tendsto p).comp h.order_top) hlim ha.1 hsum
      (restore_masses g h.order_top hm) (h.corrected e g hi) hε hw
  refine ⟨φ,d,hφ,hd,hd',?_,?_⟩
  · intro ξ hξ
    have hu := absorb_product (hb.trans hba) hv' hs hsz ht hB
    rw [prod_div_distrib] at hu
    filter_upwards [(hctrl.comp hφ.tendsto_atTop).upper hD (hr.comp hφ.tendsto_atTop) hR ξ hξ]
      with j hj
    exact hj.trans (add_le_add (mul_le_mul_of_nonneg_left hu hc.le) le_rfl)
  · intro hd₀
    obtain ⟨rfl,hZ,_⟩ := hzero hd₀
    exact ⟨fun u ↦ (ha.2.2 hZ u).1,hR⟩

#print axioms Near.corrected
#print axioms Near.energy
end
end KiwiLean.P6b.Fibers
