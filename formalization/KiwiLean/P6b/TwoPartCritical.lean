import KiwiLean.P6b.TwoPartRepair
import KiwiLean.P6b.TwoPartResidual

/-! Any limiting phase arising in the independent-core reduction is
ruled out, both at and strictly above the pressure boundary. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] {V W : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}
  {p t ρ σ C δ d τ ε η : ℝ} {H : ℝ → ℝ} {lower : Bool} {x : ℕ → ℝ}
  {J : U → Finset Bool} {z : U → ℝ} {g : U → Bool}

set_option maxHeartbeats 1150000 in
theorem critical_excluded (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (hprep : Prepared (smallMass 1 p) τ d) (hd : 0 < d)
    (hτ : τ < 1) (hC : 1 < (1-τ)*C) (hC' : C < 1+ε)
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (min δ (d/2)/2)*Fintype.card (V j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u))
      atTop (𝓝 (z u)))
    (hm : ∀ u, ∀ i ∈ J u, Tendsto (fun j ↦ neighborMass (G j) (c j)
      (returned (e j) u) i) atTop (𝓝 0))
    (a : Pressure p J z g t)
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (restore g (baseSize (e j) (c j)) true)) atTop (𝓝 t))
    (hbound : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, rel 1 H p (G j) ≤
        C * exponential p (holes J).card t + ξ)
    (hcomp : ∀ᶠ j in atTop, Competitor lower p (G j) (x j))
    (hbad : ∀ᶠ j in atTop, (1+ε)*best lower p (Fintype.card (V j)) <
      x j / movingB 1 H p (Fintype.card (V j))) : False := by
  have hl : 1/2 < p := by simpa only [Nat.cast_one,one_add_one_eq_two] using P.hl
  have hu : p < 1 := by simpa using P.hu
  let E j := strip (e j) J
  let f j := placed (e j) (c j) g
  let j₀ j := (colorPart (f j) true).card
  have hlabel (j) (u : ↥(holes J)) : f j (returned (E j) u) = false :=
    a.strip_label (e j) (c j) u
  have hsize (j : ℕ) : (holes J).card + j₀ j ≤ Fintype.card (V j) := by
    have he : j₀ j = baseSize (E j) (f j) true := by
      unfold j₀
      rw [split_size (E j) (f j) (fun _ ↦ false) (hlabel j)]
      simp [restore,assigned]
    rw [he,← holes_card J,← restored_card (E j),add_comm]
    exact Nat.add_le_add_right (card_le_univ _) _
  have hoff' : Tendsto (fun j ↦ offset p (Fintype.card (V j)) (j₀ j)) atTop (𝓝 t) := by
    simpa only [j₀,f,placed_size] using hoff
  obtain ⟨hcan,hzero⟩ := eventual_candidate hl hu h.order_top (Eventually.of_forall hsize)
    hoff' a.bound a.score
  obtain ⟨ξ,hξ,hgap⟩ := objective_gap hl hu P.hC hC' h.order_top hbad hcan hoff'
  rcases a.bound.eq_or_lt with he|he
  · obtain ⟨hreg,ht⟩ := a.repair h e he (lt_min P.hδ (half_pos hd)) hc hz hm
    rw [← holes_card J] at hgap he
    exact residual_excluded (h.place e g) P hprep hd hτ hC
      (X := fun j ↦ W j ⊕ Ordinary J) E hlabel hreg ht hoff' he hcomp hξ hgap
  · obtain ⟨j,hj,hz',hbound',hcomp',hB⟩ := (hgap.and ((hzero he).and
      ((hbound ξ hξ).and (hcomp.and (h.order_top.eventually
        (movingB_pos H P.ht P.hl P.hu)))))).exists
    rw [reward,hz',multiplier_no_burden,mul_one] at hj
    exact hj.not_ge ((div_le_div_of_nonneg_right hcomp'.le hB.le).trans hbound')

set_option maxHeartbeats 950000 in
theorem independent_excluded (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (hprep : Prepared (smallMass 1 p) τ d) (hd : 0 < d)
    (hτ : τ < 1) (hC : 1 < (1-τ)*C) (hC' : C < 1+ε) (hC'' : C ≤ Real.exp (slope p))
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (min δ (d/2)/2)*Fintype.card (V j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hs : ∀ u, missed p J u ≤ z u)
    (hm : ∀ u, ∀ i ∈ J u, Tendsto (fun j ↦ neighborMass (G j) (c j)
      (returned (e j) u) i) atTop (𝓝 0))
    (hη : 0 < η)
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests (⊥ : SimpleGraph U), ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ))
    (hfloor : ∀ᶠ j in atTop, Real.exp (-slope p) ≤ rel 1 H p (G j))
    (hcomp : ∀ᶠ j in atTop, Competitor lower p (G j) (x j))
    (hbad : ∀ᶠ j in atTop, (1+ε)*best lower p (Fintype.card (V j)) <
      x j / movingB 1 H p (Fintype.card (V j))) : False := by
  have hmδ := (half_le_self (le_min P.hδ.le (half_pos hd).le)).trans (min_le_left δ (d/2))
  have hc' := hc.mono fun j hj w ↦ (hj w).trans (mul_le_mul_of_nonneg_right hmδ (Nat.cast_nonneg _))
  obtain ⟨φ,g,t,hφ,a,hoff,hbound⟩ := pair_branch h P hC'' hfloor e hi hc' hz hs hη hsize
  have ht := hφ.tendsto_atTop
  exact critical_excluded (h.sub ht) P hprep hd hτ hC hC' (W := fun j ↦ W (φ j))
    (fun j ↦ e (φ j)) (ht.eventually hc) (fun u ↦ (hz u).comp ht)
    (fun u i hi ↦ (hm u i hi).comp ht) a hoff hbound (ht.eventually hcomp) (ht.eventually hbad)

#print axioms critical_excluded
#print axioms independent_excluded
end
end KiwiLean.P6b.TwoPart
