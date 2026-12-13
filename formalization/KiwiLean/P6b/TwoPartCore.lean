import KiwiLean.P6b.TwoPartBudgets
import KiwiLean.P6b.TwoPartInherited

/-! P6b §4: an arbitrary bipartite core and isolates. The multiplier
is uniform in the number of isolates and the entire mixed-edge burden,
including the case of a divergent burden. The regularity assumptions
are on the original core, not on a preselected subgraph. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem mixed_core_bound {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
    {v : J → ℝ} {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hv : ∀ j, b ≤ v j)
    (hs : ∑ j, v j = 1) (opp : J → J) (hne : ∀ j, j ≠ opp j)
    (hcompl : ∀ j, 1-v (opp j) = v j) (hτ : 0 < τ) :
    ∃ d > 0, ∃ x > 0, ∃ M : ℕ,
    ∀ (V X A : Type) [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
      [Fintype A] [DecidableEq A] (G : SimpleGraph V) (e : X ⊕ A ≃ V)
      (f : X → J) (h : ℕ),
      let B := G.comap (baseMap e)
      M ≤ Fintype.card X → Regular B f v d x →
      Real.exp ((Fintype.card X:ℝ)*((∑ j, v j*Real.log (v j))-x)) ≤ gridVolume B →
      h ≤ (mixedEdges G e).card →
      gridVolume G ≤ productWeight (fun j ↦ (colorPart f j).card) (Fintype.card X) *
        (U b h + τ) := by
  obtain ⟨H,hH⟩ := select_level (half_pos hτ)
  obtain ⟨D,hD,hgeo⟩ := localized_bound hb hb' hv hs (half_pos hτ)
  let d := min D (b/4)
  have hd : 0 < d := lt_min hD (by positivity)
  let T := Σ i : Fin (H+1), Fin i.val → J
  let : Nonempty T := ⟨⟨⟨0,Nat.succ_pos H⟩,Fin.elim0⟩⟩
  choose δ hδ hNN using fun t : T ↦ hgeo (Fin t.1.val) t.2 (b/4) (by positivity)
  choose N hN using hNN
  let S := ∑ j, v j*Real.log (v j)
  obtain ⟨x,hx,hxb,M,hM⟩ := finite_budgets δ N hδ hb H S
  refine ⟨d/2,half_pos hd,x,hx,M,?_⟩
  intro V X A _ _ _ _ _ _ G e f h B hn hr hvol he
  obtain ⟨P,hP,u,hsel⟩ := select_mixed G e ((min_le_left h H).trans he)
  let I := Fin P.card
  let W := {w : X // w ∉ P}
  let g := f ∘ returned u
  let c := f ∘ baseMap u
  let k := opp ∘ g
  have hp := hP.trans (min_le_right h H)
  let t : T := ⟨⟨P.card,Nat.lt_succ_of_le hp⟩,g⟩
  have hcard : Fintype.card I ≤ H := by simpa only [I,Fintype.card_fin] using hp
  obtain ⟨hw,hc,hsize,hδ',hk⟩ := hM t _ _ _ hn hcard (restored_card u)
  let : Nonempty W := Fintype.card_pos_iff.mp hw
  obtain ⟨hreg,hvb⟩ := inherited_core B f v u hx hd (le_refl (4*x)) hc hk hr hvol
  obtain ⟨R,hcol,hsz,hlink⟩ := endpoint_links B f v u hv hd (min_le_right _ _) hxb hc
    hr.miss hreg.mass k (fun i ↦ hne (g i))
  let C := B.comap (baseMap u)
  have hm (j : J) : |partMass c j-v j| ≤ δ t := (hreg.mass j).trans hδ'
  have hmiss (w : W) : ((crossMiss C c w).card:ℝ) ≤ D*Fintype.card W :=
    (hreg.miss w).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hed : (mismatch C.Adj (fun y z ↦ c y ≠ c z):ℝ) ≤
      (δ t)^2 * (Fintype.card W:ℝ)^2 :=
    hreg.edits.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hδ' 2) (sq_nonneg _))
  have hvb' : Real.exp ((Fintype.card W:ℝ)*(S-δ t)) ≤ gridVolume C :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hδ' _) (by positivity))) hvb
  let E := refineSplit e u
  have H' := hN t V W A G E (mixedGraph G E) c k R (min h H) hsize hm hmiss hed hvb'
    (fun i ↦ hcompl (g i)) hcol hsz hlink (mixed_left G E) (mixed_right G E)
    (fun _ _ h' ↦ h'.2) hsel
  change gridVolume G ≤ productWeight (restore (f ∘ returned u)
    (fun j ↦ (colorPart (f ∘ baseMap u) j).card)) (Fintype.card W + Fintype.card I) *
    (U b (min h H)+τ/2) at H'
  rw [restored_parts u f,restored_card u] at H'
  exact H'.trans (mul_le_mul_of_nonneg_left (by linarith only [hH h b hb.le hb'])
    (weight_pos _ _).le)

#print axioms mixed_core_bound
end
end KiwiLean.P6b.TwoPart
