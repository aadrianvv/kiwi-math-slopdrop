import KiwiLean.P6b.ProbeGraph
import KiwiLean.P6b.ExactStrict

/-! No exceptional vertex can have a prescribed positive gap between
its nonadjacency proportion and its assigned mass. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

def Saturates (t : ℕ) (p : ℝ) (N : ℕ → ℕ) (A : ℕ → ℝ) :=
  ∀ r : ℝ, r < 1 → ∀ᶠ j in atTop, r*profileMax t p (N j) < A j

theorem Saturates.comp {t : ℕ} {p : ℝ} {N φ : ℕ → ℕ} {A : ℕ → ℝ}
    (h : Saturates t p N A) (hφ : Tendsto φ atTop atTop) :
    Saturates t p (N ∘ φ) (A ∘ φ) := fun r hr ↦ hφ.eventually (h r hr)

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  {t : ℕ} {p ρ σ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

variable {C δ τ : ℝ}

set_option maxHeartbeats 650000 in
theorem charged_energy (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hopt : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hτ : 0 < τ) (hC : C*charge (largeMass t p) τ < 1)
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
    ∀ u, z u-branchMass t p i₀ (g u) < τ := by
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
  obtain ⟨φ,d,R,hφ,hd,_,hoff,hR,_,hB,hzero⟩ :=
    factorial_upper i₀ P.hI P.prof P.ht P.hl P.hu (gamma_pos P.ht P.hl P.hu)
      h.order_top ((cap_tendsto p).comp h.order_top) hlim ha.1 hsum
      (restore_masses g h.order_top hm) (h.corrected e g hi) hε hw
  intro u
  by_contra! hbad
  have ha' := hb.trans hba
  rcases hd.eq_or_lt with hd₀|hd'
  · obtain ⟨_,hZ,_⟩ := hzero hd₀.symm
    rw [(ha.2.2 hZ u).1,sub_self] at hbad
    exact hτ.not_ge hbad
  · have hu := strict_absorb ha' hτ hv' hs hsz ht hB u hbad
    rw [prod_div_distrib] at hu
    let B := C*charge (largeMass t p) τ
    have hB' : 0 ≤ B := (mul_pos hc (charge_pos ha' hτ)).le
    have hq : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, rel t H p (G (φ j)) ≤
        B*Real.exp (-(gamma t p)*d)+ξ := by
      intro ξ hξ
      filter_upwards [(hctrl.comp hφ.tendsto_atTop).upper hD (hr.comp hφ.tendsto_atTop) hR ξ hξ]
        with j hj
      exact hj.trans (add_le_add ((mul_le_mul_of_nonneg_left hu hc.le).trans_eq
        (mul_assoc C _ _).symm) le_rfl)
    obtain ⟨r,hBr,hr⟩ := exists_between (show B < 1 from hC)
    have hup := profile_upper_positive P.ht P.hl P.hu (h.order_top.comp hφ.tendsto_atTop)
      hoff hd' hB' le_rfl hq (sub_pos.mpr hBr)
    rw [show B+(r-B) = r by ring] at hup
    obtain ⟨j,hj,hj'⟩ := (hup.and (hφ.tendsto_atTop.eventually (hopt r hr))).exists
    exact hj'.not_ge hj

#print axioms charged_energy
end
end KiwiLean.P6b.Exact
