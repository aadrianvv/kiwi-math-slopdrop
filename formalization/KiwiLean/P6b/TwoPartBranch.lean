import KiwiLean.P6b.TwoPartPressure
import KiwiLean.P6b.TwoPartWindowLimit

/-! Any near-extremal sequence with bounded exceptional set admits
a genuine two-color lattice candidate. At a positive limiting deficit
the charge is saturated and the non-isolates can all be repaired. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {U : Type} [Fintype U]
  {p t C δ ρ σ η : ℝ} {H : ℝ → ℝ}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

theorem floor_pressure {q : ℕ} {f : ℕ → ℝ}
    (hC : C ≤ Real.exp (slope p))
    (hf : ∀ᶠ j in atTop, Real.exp (-slope p) ≤ f j)
    (hu : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, f j ≤ C * exponential p q t + ξ) :
    Real.exp (-2*slope p) ≤ exponential p q t := by
  have he : Real.exp (-slope p) ≤ C * exponential p q t := by
    by_contra! h
    obtain ⟨j,hj,hj'⟩ := (hf.and (hu _ (half_pos (sub_pos.mpr h)))).exists
    apply (not_lt_of_ge (hj.trans hj'))
    calc
      _ = (C * exponential p q t + Real.exp (-slope p))/2 := by ring
      _ < (Real.exp (-slope p) + Real.exp (-slope p))/2 :=
        div_lt_div_of_pos_right (add_lt_add_left h _) (by norm_num)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (slope p))
  rw [← Real.exp_add,show slope p+ -2*slope p = -slope p by ring]
  exact he.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)

structure Pressure (p : ℝ) (J : U → Finset Bool) (z : U → ℝ) (g : U → Bool) (t : ℝ) : Prop where
  split : ∀ u, (J u = {g u} ∧ missed p J u = branchMass 1 p true (g u)) ∨
    (J u = univ ∧ g u = false ∧ missed p J u = 1)
  bound : (holes J).card * smallMass 1 p ≤ (largeMass 1 p-smallMass 1 p)*t
  strict : (holes J).card * smallMass 1 p = (largeMass 1 p-smallMass 1 p)*t →
    ∀ u, z u = missed p J u
  score : Real.exp (-2*slope p) ≤ exponential p (holes J).card t

set_option maxHeartbeats 850000 in
theorem pair_branch [DecidableEq U] (h : Near 1 H p true ρ σ G c)
    (P : Params 1 H p true C δ) (hC : C ≤ Real.exp (slope p))
    (hfloor : ∀ᶠ j in atTop, Real.exp (-slope p) ≤ rel 1 H p (G j))
    (e : ∀ j, W j ⊕ U ≃ V j)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      δ*Fintype.card (V j))
    {z : U → ℝ} {J : U → Finset Bool}
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hs : ∀ u, missed p J u ≤ z u)
    (hη : 0 < η)
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests (⊥ : SimpleGraph U), ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ)) :
    ∃ (φ : ℕ → ℕ) (g : U → Bool) (t : ℝ), StrictMono φ ∧ Pressure p J z g t ∧
      Tendsto (fun j ↦ offset p (Fintype.card (V (φ j)))
        (restore g (baseSize (e (φ j)) (c (φ j))) true)) atTop (𝓝 t) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, rel 1 H p (G (φ j)) ≤
        C * exponential p (holes J).card t + ξ) := by
  have hl : 1/2 < p := by simpa only [Nat.cast_one,one_add_one_eq_two] using P.hl
  have hu : p < 1 := by simpa using P.hu
  obtain ⟨g,hg,hg',hg''⟩ := h.assign P e J hz hη hsize
  have hctrl := h.comparison P e g ⊥ J hc hη
    (Eventually.of_forall fun _ _ _ h' ↦ False.elim h') hsize (k := 0) (Nat.zero_le _)
  rw [Nat.cast_zero,zero_add,div_one] at hctrl
  obtain ⟨φ,t,hφ,_,hoff,_,_⟩ := h.energy P e g z (missed p J) hi hz hg' hs hg'' hctrl
  have htop := hφ.tendsto_atTop
  have hf := pressure_limit (h.sub htop) hl hu (W := fun j ↦ W (φ j))
    (fun j ↦ e (φ j)) g (htop.eventually hi) (fun u ↦ (hz u).comp htop) hoff
  obtain ⟨hb,he⟩ := hole_pressure hl hu hg hg'' hs hf
  have hw := pair_weight_limit P.prof hl hu (h.order_top.comp htop)
    (m := fun j ↦ restore g (baseSize (e (φ j)) (c (φ j))))
    (fun j ↦ restored_sum e c g (φ j)) hoff
  have hD : 0 < ∏ u, branchMass 1 p true (g u) :=
    prod_pos fun u _ ↦ (branch_minimizer P.prof P.ht P.hl P.hu true P.hI).1 _
  have hbound (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ j in atTop, rel 1 H p (G (φ j)) ≤ C * exponential p (holes J).card t + ξ := by
    have hh := (hctrl.comp htop).upper hD ((h.restored_limit e g).comp htop) hw ξ hξ
    have hprod := (hole_account hl hu hg hg'').2
    unfold missed at hprod
    rw [hprod,← Real.exp_add] at hh
    exact hh
  exact ⟨φ,g,t,hφ,⟨missed_split hl hu hg hg'',hb,he,
    floor_pressure hC (htop.eventually hfloor) hbound⟩,hoff,hbound⟩

#print axioms floor_pressure
#print axioms pair_branch
end
end KiwiLean.P6b.TwoPart
