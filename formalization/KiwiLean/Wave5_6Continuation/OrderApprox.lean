import KiwiLean.Wave5_6Continuation.OrderGrid
import KiwiLean.Wave5_6Continuation.ShiftPower
import KiwiLean.Wave5_6Continuation.ResolventGlue

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

theorem append_order_outside_strip {m : ℕ} {x x' y : Tape m} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : sameOrder x x') (hClose : ∀ i, |(x i:ℝ)-(x' i:ℝ)| ≤ δ) (hy : y ∉ badStrip δ x) :
    sameOrder (Fin.append x y) (Fin.append x' y) := by
  have cmp (i j : Fin m) : (x i < y j ↔ x' i < y j) ∧ (y j < x i ↔ y j < x' i) := by
    have H : δ < |(x i:ℝ)-(y j:ℝ)| := by
      apply lt_of_not_ge
      intro hh
      exact hy (Set.mem_iUnion.mpr ⟨(i,j),hh⟩)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hClose i)
    change ((x i:ℝ) < (y j:ℝ) ↔ (x' i:ℝ) < (y j:ℝ)) ∧
      ((y j:ℝ) < (x i:ℝ) ↔ (y j:ℝ) < (x' i:ℝ))
    rcases le_total (x i:ℝ) (y j:ℝ) with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at H
      exact ⟨⟨fun _ => by linarith,fun _ => by linarith⟩,
        ⟨fun h => by linarith,fun h => by linarith⟩⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at H
      exact ⟨⟨fun h => by linarith,fun h => by linarith⟩,
        ⟨fun _ => by linarith,fun _ => by linarith⟩⟩
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro a
    refine Fin.addCases ?_ ?_ j
    · intro b
      simpa only [Fin.append_left] using h a b
    · intro b
      simpa only [Fin.append_left,Fin.append_right] using (cmp a b).1
  · intro a
    refine Fin.addCases ?_ ?_ j
    · intro b
      simpa only [Fin.append_left,Fin.append_right] using (cmp b a).2
    · intro b
      simp only [Fin.append_right]

theorem windowProd_same_order {m : ℕ} {w : Tape (m+1) → ℂ}
    (hw : ∀ a b, sameOrder a b → w a = w b) {x x' y : Tape m}
    (h : sameOrder (Fin.append x y) (Fin.append x' y)) :
    windowProd w x y = windowProd w x' y := by
  apply Finset.prod_congr rfl
  intro j _
  apply hw
  intro a b
  exact h _ _

theorem shiftOp_approximation {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w)
    (hwb : ∀ a, ‖w a‖ ≤ 1) (hOrder : ∀ a b, sameOrder a b → w a = w b) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : (Fin n → ℂ) →L[ℂ] BM (Tape m))
      (P : BM (Tape m) →L[ℂ] (Fin n → ℂ)), ‖rankResidual (shiftOp w hw hwb) m U P‖ < ε := by
  intro ε hε
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (max (0:ℝ) (4*(m:ℝ)^2/ε))
  have Npos : 0 < N := by
    have H : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
    exact_mod_cast H
  let δ : ℝ := (N:ℝ)⁻¹
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  let n := Fintype.card (GridType m N)
  let e : GridType m N ≃ Fin n := Fintype.equivFin _
  let c (x : Tape m) := e (label N x)
  let rep (i : Fin n) := gridRep m N (e.symm i)
  have hc : Measurable c := Measurable.of_discrete.comp (measurable_label m N)
  have hr (x : Tape m) : rep (c x) = gridRep m N (label N x) := by simp [rep,c]
  let K (p : Tape m × Tape m) := windowProd w p.1 p.2
  have hSame : ∀ x y, y ∉ badStrip δ x → K (x,y) = K (rep (c x),y) := by
    intro x y hy
    change windowProd w x y = windowProd w (rep (c x)) y
    rw [hr]
    exact windowProd_same_order hOrder (append_order_outside_strip hδ (gridRep_order x)
      (gridRep_close Npos x) hy)
  refine ⟨n,samplePullback c hc,(evalGrid rep).comp
    (columnKernel volume K (measurable_windowProd hw) (fun p => norm_windowProd hwb p.1 p.2)),?_⟩
  rw [rankResidual,shiftOp_full_kernel]
  have H := columnKernel_approx (volume : Measure (Tape m)) K (measurable_windowProd hw)
    (fun p => norm_windowProd hwb p.1 p.2) c hc rep (badStrip δ) (measurable_badStrip δ)
    (by positivity : 0 ≤ (m:ℝ)^2*(2*δ)) (badStrip_volume hδ) hSame
  apply H.trans_lt
  have hR : (0:ℝ) < N := by exact_mod_cast Npos
  have hM : 4*(m:ℝ)^2 / ε < N := (le_max_right _ _).trans_lt hN
  have hM' := (div_lt_iff₀ hε).mp hM
  change 2*((m:ℝ)^2*(2*((N:ℝ)⁻¹))) < ε
  rw [show 2*((m:ℝ)^2*(2*((N:ℝ)⁻¹))) = 4*(m:ℝ)^2/(N:ℝ) by ring]
  exact (div_lt_iff₀ hR).mpr (by linarith)

theorem shiftOp_scalar_meromorphic {m : ℕ} (hm : 0 < m) (w : Tape (m+1) → ℂ)
    (hw : Measurable w) (hwb : ∀ a, ‖w a‖ ≤ 1)
    (hOrder : ∀ a b, sameOrder a b → w a = w b)
    (f : BM (Tape m)) (L : BM (Tape m) →L[ℂ] ℂ) :
    ∃ F : ℂ → ℂ, (∀ z, MeromorphicNFAt F z) ∧
      F =ᶠ[nhds 0] fun z => L (zResolvent (shiftOp w hw hwb) z f) :=
  meromorphic_scalar_resolvent _ hm (shiftOp_approximation w hw hwb hOrder) f L

#print axioms shiftOp_scalar_meromorphic
end
end KiwiLean.Wave5_6.Continuation
