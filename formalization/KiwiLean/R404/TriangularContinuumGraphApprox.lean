import KiwiLean.R404.TriangularSpatialRounding

/-! Continuum integrability of the neighbor-graph kernels is inherited
from the verified finite graph sums, using the same half-open cells.
No new infinite product or graph elimination theorem is needed. -/

noncomputable section

open Set Filter MeasureTheory Finset Function
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

open VolumeGraph

def coordinateTupleBox (B : ℕ) (m : ℕ) : Set (Fin m → ℝ × ℝ) :=
  {y | ∀ i, ‖y i‖ ≤ (B:ℝ)}

theorem measurableSet_coordinateTupleBox (B m : ℕ) :
    MeasurableSet (coordinateTupleBox B m) := by
  have H : coordinateTupleBox B m = ⋂ i : Fin m, {y : Fin m → ℝ × ℝ | ‖y i‖ ≤ (B:ℝ)} := by
    ext y
    simp [coordinateTupleBox]
  rw [H]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const

def continuumGraphWeight {m : ℕ} (E : Finset (Fin (m+1) × Fin (m+1)))
    (y : Fin m → ℝ × ℝ) : ℝ :=
  graphWeight (fun z w : ℝ × ℝ => (dist z w)^(-armExponent)) E (Fin.cons 0 y)

def roundedGraphWeight {m : ℕ} (R : ℝ) (E : Finset (Fin (m+1) × Fin (m+1)))
    (x : Fin m → Site) : ℝ :=
  graphWeight (fun s t : Site => R^armExponent*(1+(latticeDist s t:ℝ))^(-armExponent)) E (Fin.cons 0 x)

def continuumGraphApprox {m : ℕ} (B : ℕ) (E : Finset (Fin (m+1) × Fin (m+1)))
    (n : ℕ) (y : Fin m → ℝ × ℝ) : ℝ :=
  latticeTupleStep (n+1:ℕ) (((B+1)*(n+1):ℕ):ℝ) m (roundedGraphWeight (n+1:ℕ) E) y

theorem continuumGraphWeight_nonneg {m : ℕ} (E : Finset (Fin (m+1) × Fin (m+1)))
    (y : Fin m → ℝ × ℝ) : 0 ≤ continuumGraphWeight E y := by
  unfold continuumGraphWeight graphWeight
  exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _

theorem measurable_continuumGraphWeight {m : ℕ} (E : Finset (Fin (m+1) × Fin (m+1))) :
    Measurable (continuumGraphWeight E) := by
  have h (i : Fin (m+1)) : Measurable (fun y : Fin m → ℝ × ℝ => (Fin.cons (α := fun _ => ℝ×ℝ) 0 y) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (measurable_const (a := (0:ℝ×ℝ)))
    · simpa only [Fin.cons_succ] using (measurable_pi_apply j : Measurable (fun y : Fin m → ℝ×ℝ => y j))
  unfold continuumGraphWeight graphWeight
  exact Finset.measurable_prod _ fun e _ => ((h e.1).dist (h e.2)).pow_const _

theorem roundedGraphWeight_nonneg {m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (E : Finset (Fin (m+1) × Fin (m+1))) (x : Fin m → Site) :
    0 ≤ roundedGraphWeight R E x := by
  unfold roundedGraphWeight graphWeight
  apply Finset.prod_nonneg
  intro e he
  positivity

theorem continuumGraphApprox_nonneg {m : ℕ} (B : ℕ) (E : Finset (Fin (m+1) × Fin (m+1)))
    (n : ℕ) (y : Fin m → ℝ × ℝ) : 0 ≤ continuumGraphApprox B E n y :=
  latticeTupleStep_nonneg _ _ _ _ (roundedGraphWeight_nonneg (by positivity) E) y

theorem measurable_continuumGraphApprox {m : ℕ} (B : ℕ) (E : Finset (Fin (m+1) × Fin (m+1)))
    (n : ℕ) : Measurable (continuumGraphApprox B E n) := measurable_latticeTupleStep _ _ _ _

theorem integrable_continuumGraphApprox {m : ℕ} (B : ℕ) (E : Finset (Fin (m+1) × Fin (m+1)))
    (n : ℕ) : Integrable (continuumGraphApprox B E n) := integrable_latticeTupleStep (by positivity) _ _ _

private theorem anchoredGraph_box_sum_le {m M : ℕ} (hM : 0 < M)
    (E : Finset (Fin (m+1) × Fin (m+1))) (hLoop : Loopless E) (hOut : OutDegreeOne E) :
    (∑ x : Fin m → latticeBox (M:ℝ), graphWeight (volumeKernel M) E
        (Fin.cons (volumeBoxZero M) (fun i => (⟨(x i).val,
          latticeBox_nat_eq_boxAround M ▸ (x i).property⟩ : boxAround 0 M)))) ≤ (72*(M:ℝ)^2)^m := by
  let e : (latticeBox (M:ℝ) : Set Site) ≃ (boxAround 0 M : Set Site) :=
    Equiv.subtypeEquivRight fun _ => by rw [latticeBox_nat_eq_boxAround]
  let f : (Fin m → latticeBox (M : ℝ)) ≃ (Fin m → boxAround 0 M) := Equiv.piCongrRight fun _ => e
  let g : (Fin m → boxAround 0 M) ≃ AnchoredAssignment (0 : Fin (m+1)) (volumeBoxZero M) :=
    anchoredFinCons m (volumeBoxZero M)
  have he : (∑ x : Fin m → latticeBox (M:ℝ), graphWeight (volumeKernel M) E
      (Fin.cons (volumeBoxZero M) (fun i => (⟨(x i).val,
        latticeBox_nat_eq_boxAround M ▸ (x i).property⟩ : boxAround 0 M)))) =
      ∑ x : AnchoredAssignment (0:Fin (m+1)) (volumeBoxZero M), graphWeight (volumeKernel M) E x.val := by
    exact (f.trans g).sum_comp (fun x => graphWeight (volumeKernel M) E x.val)
  rw [he]
  simpa only [Fintype.card_fin,Nat.add_sub_cancel] using
    anchoredGraph_sum_le (volumeKernel_localSummation M hM) (0:Fin (m+1)) (volumeBoxZero M) E hLoop hOut

theorem integral_continuumGraphApprox_le {m : ℕ} (B : ℕ)
    (E : Finset (Fin (m+1) × Fin (m+1))) (hLoop : Loopless E) (hOut : OutDegreeOne E) (n : ℕ) :
    (∫ y, continuumGraphApprox B E n y) ≤ (72*((B:ℝ)+1)^2)^m := by
  let R : ℕ := n+1
  let M : ℕ := (B+1)*R
  have hR : 0 < R := by dsimp [R]; omega
  have hM : 0 < M := Nat.mul_pos (Nat.succ_pos B) hR
  have hRM : (R:ℝ) ≤ (M:ℝ) := by
    exact_mod_cast (show R ≤ M by dsimp [M]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos B))
  have hRp : (0:ℝ) < R := by exact_mod_cast hR
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  have hKernel (x : Fin m → latticeBox (M:ℝ)) :
      roundedGraphWeight R E (fun i => (x i).val) ≤
        graphWeight (volumeKernel M) E (Fin.cons (volumeBoxZero M) (fun i =>
          (⟨(x i).val,latticeBox_nat_eq_boxAround M ▸ (x i).property⟩ : boxAround 0 M))) := by
    let X : Fin (m+1) → Site := Fin.cons 0 (fun i => (x i).val)
    let Y : Fin (m+1) → boxAround 0 M := Fin.cons (volumeBoxZero M) (fun i =>
      ⟨(x i).val,latticeBox_nat_eq_boxAround M ▸ (x i).property⟩)
    have hVals (i : Fin (m+1)) : (Y i).val = X i := by
      exact Fin.cases rfl (fun _ => rfl) i
    change (∏ e ∈ E, (R:ℝ)^armExponent*(1+(latticeDist (X e.1) (X e.2):ℝ))^(-armExponent)) ≤
      ∏ e ∈ E, volumeKernel M (Y e.1) (Y e.2)
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro e _
    rw [volumeKernel,hVals,hVals]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hRp.le hRM ha) (by positivity)
  change (∫ y, latticeTupleStep (R:ℝ) (M:ℝ) m (roundedGraphWeight R E) y) ≤ _
  rw [integral_latticeTupleStep_eq hRp]
  calc
    _ ≤ ((R:ℝ)⁻¹)^(2*m) * (72*(M:ℝ)^2)^m :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun x _ => hKernel x)).trans
        (anchoredGraph_box_sum_le hM E hLoop hOut)) (by positivity)
    _ = _ := by
      have hMr : (M:ℝ)=((B:ℝ)+1)*(R:ℝ) := by simp [M]
      calc
        _ = (((R:ℝ)⁻¹)^2*(72*(M:ℝ)^2))^m := by
          rw [show ((R:ℝ)⁻¹)^(2*m)=(((R:ℝ)⁻¹)^2)^m by rw [pow_mul]]
          exact (mul_pow _ _ _).symm
        _ = _ := congrArg (fun c : ℝ => c^m) (by rw [hMr]; field_simp [hRp.ne'])

private theorem floor_in_largeBox {B n : ℕ} {z : ℝ×ℝ} (hz : ‖z‖ ≤ (B:ℝ)) :
    latticeFloorSite (n+1:ℕ) z ∈ latticeBox (((B+1)*(n+1):ℕ):ℝ) := by
  let R : ℝ := ((n+1:ℕ):ℝ)
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast Nat.succ_pos n
  have hRp : 0 < R := by linarith only [hR]
  have h := dist_roundedCoordinates_le hRp z
  have h' := dist_triangle (roundedCoordinates R z) z 0
  rw [dist_zero_right,dist_zero_right] at h'
  have H : ‖roundedCoordinates R z‖ ≤ (B:ℝ)+1 := by
    have H₀ : 1/R ≤ 1 := (div_le_iff₀ hRp).mpr (by simpa only [one_mul] using hR)
    linarith only [h,h',H₀,hz]
  unfold roundedCoordinates at H
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hRp.le),norm_latticeCoordinates,
    ← div_eq_inv_mul,div_le_iff₀ hRp] at H
  change (siteRadius (latticeFloorSite R z):ℝ) ≤ _
  push_cast
  simpa only [R,Nat.cast_succ] using H

theorem tendsto_continuumGraphApprox {m B : ℕ}
    (E : Finset (Fin (m+1) × Fin (m+1))) (hLoop : Loopless E)
    {y : Fin m → ℝ × ℝ} (hBox : y ∈ coordinateTupleBox B m)
    (hInj : Injective (Fin.cons (0:ℝ×ℝ) y)) :
    Tendsto (fun n => continuumGraphApprox B E n y) atTop (𝓝 (continuumGraphWeight E y)) := by
  let z : Fin (m+1) → ℝ×ℝ := Fin.cons 0 y
  let R (n : ℕ) := ((n+1:ℕ):ℝ)
  have hT : Tendsto R atTop atTop := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hRound (r : ℝ) (i : Fin (m+1)) :
      Fin.cons (α := fun _ => Site) 0 (fun j => latticeFloorSite r (y j)) i = latticeFloorSite r (z i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [z,latticeFloorSite_zero]
    · simp [z]
  have hK (e : Fin (m+1) × Fin (m+1)) (he : e ∈ E) :
      Tendsto (fun n => (R n)^armExponent*
        (1+(latticeDist (latticeFloorSite (R n) (z e.1)) (latticeFloorSite (R n) (z e.2)):ℝ))^(-armExponent))
        atTop (𝓝 ((dist (z e.1) (z e.2))^(-armExponent))) := by
    have hd : dist (z e.1) (z e.2) ≠ 0 := dist_ne_zero.mpr (fun heq => hLoop e he (hInj heq))
    have hD := (tendsto_latticeDist_floor_scale (z e.1) (z e.2)).comp hT
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl hd)).tendsto.comp hD).congr' ?_
    apply Eventually.of_forall
    intro n
    change ((1+(latticeDist (latticeFloorSite (R n) (z e.1))
      (latticeFloorSite (R n) (z e.2)):ℝ))/R n)^(-armExponent) = _
    have hn : 0 < R n := by dsimp [R]; positivity
    rw [Real.div_rpow (by positivity) hn.le,Real.rpow_neg hn.le,div_inv_eq_mul,mul_comm]
  unfold continuumGraphWeight graphWeight
  refine (tendsto_finsetProd E hK).congr' ?_
  apply Eventually.of_forall
  intro n
  dsimp only [continuumGraphApprox]
  rw [latticeTupleStep_eq_floor (by positivity),ite_eq_left (fun i => floor_in_largeBox (hBox i))]
  simp only [roundedGraphWeight,graphWeight,hRound,R,z]

#print axioms integral_continuumGraphApprox_le
#print axioms tendsto_continuumGraphApprox

end KiwiLean.R404.Triangular

