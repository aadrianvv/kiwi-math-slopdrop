import KiwiLean.P6b.ProbeCollision
import KiwiLean.P6b.ProbeZero
import KiwiLean.P6b.ProbeRepair
import KiwiLean.P6b.ProbeSubsequence

/-! No sequence of counterexamples may have an independent, uniformly
dense core of bounded codimension. The choices of C and δ precede
the choice of the codimension. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {t : ℕ} {p C δ ρ σ ε η : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

set_option maxHeartbeats 850000 in
theorem Near.transfer (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (δ/2)*Fintype.card (V j))
    (z : U → ℝ) (J : U → Finset I)
    (hη : 0 < η)
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hs : ∀ u, (∑ i ∈ J u, branchMass t p i₀ i) ≤ z u)
    (hm : ∀ u, ∀ i ∈ J u, Tendsto (fun j ↦ neighborMass (G j) (c j)
      (returned (e j) u) i) atTop (𝓝 0))
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests (⊥ : SimpleGraph U), ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ))
    (hε : 0 < ε) :
    ∃ j, rel t H p (G j) ≤ (C+ε)*profileMax t p (Fintype.card (V j)) := by
  obtain ⟨g,hg,hg',hg''⟩ := h.assign P e J hz hη hsize
  have hc' := hc.mono fun j hj w ↦ (hj w).trans
    (mul_le_mul_of_nonneg_right (half_le_self P.hδ.le) (Nat.cast_nonneg _))
  have hctrl := h.comparison P e g ⊥ J hc' hη
    (Eventually.of_forall fun _ _ _ h' ↦ False.elim h') hsize (k := 0) (Nat.zero_le _)
  rw [Nat.cast_zero,zero_add,div_one] at hctrl
  obtain ⟨φ,d,hφ,hd,hoff,hup,hzero⟩ :=
    h.energy P e g z (fun u ↦ ∑ i ∈ J u, branchMass t p i₀ i) hi hz hg' hs hg'' hctrl
  have hh := hφ.tendsto_atTop
  rcases hd.eq_or_lt with hd|hd
  · obtain ⟨he,hwt⟩ := hzero hd.symm
    rw [← hd] at hoff
    have hz' (u : U) : Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop
        (𝓝 (branchMass t p i₀ (g u))) := by rw [← he]; exact hz u
    have hdeg := h.repaired_degrees e g P.hδ hc hz' (fun u ↦ hm u _ (hg u))
    have hw : Tendsto (fun j ↦ classRatio t H p (placed (e (φ j)) (c (φ j)) g))
        atTop (𝓝 1) := by
      refine hwt.congr' (Eventually.of_forall fun j ↦ ?_)
      unfold classRatio
      simp only [placed_size]
    have hoff' : Tendsto (fun j ↦ ((colorPart (placed (e (φ j)) (c (φ j)) g) i₀).card:ℝ) -
        target t p (Fintype.card (V (φ j)))) atTop (𝓝 0) := by
      simpa only [placed_size] using hoff
    obtain ⟨j,hj⟩ := (((h.place e g).sub hh).zero P (hh.eventually hdeg) hw hoff' hε).exists
    exact ⟨φ j,hj⟩
  · obtain ⟨j,hj⟩ := (profile_upper_positive P.ht P.hl P.hu (h.order_top.comp hh)
      hoff hd (zero_le_one.trans P.hC.le) le_rfl hup hε).exists
    exact ⟨φ j,hj⟩

theorem Near.core_test [∀ j, Nonempty (V j)]
    (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (δ/2)*Fintype.card (V j))
    (hε : 0 < ε) :
    ∃ j, rel t H p (G j) ≤ (C+ε)*profileMax t p (Fintype.card (V j)) := by
  obtain ⟨φ,z,J,η,hφ,hη,hz,hs,hm,hsize⟩ := probe_subseq G e c _ h.hm
  have hh := hφ.tendsto_atTop
  obtain ⟨j,hj⟩ := (h.sub hh).transfer (W := fun j ↦ W (φ j)) P (fun j ↦ e (φ j))
    (hh.eventually hi) (hh.eventually hc) z J hη hz hs hm hsize hε
  exact ⟨φ j,hj⟩

#print axioms Near.transfer
#print axioms Near.core_test
end
end KiwiLean.P6b.Fibers
