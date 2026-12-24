import KiwiLean.P5e.TubeInsertion

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory Restart Bonus
open scoped NNReal ENNReal
noncomputable section

def exitEvent (τ : Path → ℝ≥0∞) (A : Set Path) (r : ℝ≥0) (R L D : ℝ) :=
  steering τ A r R (L+2,-D) (L+2,D) (1/2)

theorem exit_probability (L D K : ℝ) (hK : 0 ≤ K) :
    ∃ c > (0:ℝ), ∀ (τ : Path → ℝ≥0∞) (A : Set Path) (R : ℝ) (r : ℝ≥0),
      Stop τ → Decided τ A → 0 < r → (∀ x ∈ A, ‖position τ R x‖ ≤ K) →
      c * (Law (wiener unitCov)).real A ≤
        (Law (wiener unitCov)).real (exitEvent τ A r R L D) := by
  obtain ⟨c,hc,hs⟩ := elbowTube_support (L+2,-D) (L+2,D) (1/2) K (by norm_num) hK
  exact ⟨c,hc,fun τ A R r ht ha hr hlim =>
    steer_probability (wiener_spec _) ht ha hr (position_legal ht R)
      (elbowTube_meas _ _ _) hc.le (fun x hx => hs _ (hlim x hx))⟩

theorem position_rectangle {x : Path} {s : ℝ≥0} {R D : ℝ}
    (hR : 0 < R) (hD : 4/3 ≤ D)
    (hx : |x s 0 - 1 - D*R| ≤ D*R/4) (hy : |x s 1 - 1 + D*R| ≤ D*R/4) :
    ‖scaledPosition x s R‖ ≤ 5*D/4 ∧ (scaledPosition x s R).2 ≤ -1 := by
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  have hc : 0 ≤ D*R := mul_nonneg (by linarith) hR.le
  have hu₀ : -(5*D/4)*R ≤ x s 0-1 := by nlinarith
  have hu₁ : x s 0-1 ≤ (5*D/4)*R := by linarith
  have hv₀ : -(5*D/4)*R ≤ x s 1-1 := by linarith
  have hv₁ : x s 1-1 ≤ (5*D/4)*R := by nlinarith
  have hb : (1:ℝ)*R ≤ (3*D/4)*R :=
    mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hneg : x s 1-1 ≤ (-1)*R := by linarith
  refine ⟨?_,(div_le_iff₀ hR).mpr hneg⟩
  rw [Prod.norm_def, max_le_iff]
  change |(x s 0-1)/R| ≤ 5*D/4 ∧ |(x s 1-1)/R| ≤ 5*D/4
  exact ⟨abs_le.mpr ⟨(le_div_iff₀ hR).mpr hu₀,(div_le_iff₀ hR).mpr hu₁⟩,
    abs_le.mpr ⟨(le_div_iff₀ hR).mpr hv₀,(div_le_iff₀ hR).mpr hv₁⟩⟩

theorem embed_pathwise {a R D e C L H : ℝ} {k : ℕ} {r : ℝ≥0}
    (hR : 1 ≤ R) (hr : Real.sqrt (r:ℝ) = R) (haD : a ≤ D) (hea : e < a)
    (he : e ≤ 1/2) (hC : 1 ≤ C) (hD : 1000*C ≤ D) (hL : 4*D ≤ L) (hH : 0 < H) :
    let τ := delay (arrivalStop a R) r
    let A := enterEvent a R D e r
    exitEvent (insertStop τ k) (insertEvent A τ k H (C*R)) r R L D ⊆
      parts entrance 0 ⁻¹' Embedded H (L*R) := by
  dsimp only
  intro x hx
  let τ := delay (arrivalStop a R) r
  let s := (τ x).toNNReal
  let v := (insertStop τ k x).toNNReal
  have hR' : 0 < R := by linarith
  have hA := enter_event_decided a R D e r
  obtain ⟨hs,hx₀,hx₁⟩ := enter_event_geometry hR' hr haD hea hx.1.1
  have hi : shift x s ∈ Insertion entrance k H (C*R) := hx.1.2.2
  have h₀ : |x s 0-1-D*R| ≤ R/2 := hx₀.trans (by nlinarith)
  have h₁ : |x s 1-1+D*R| ≤ R/2 := hx₁.trans (by nlinarith)
  have hv : v = s+clock entrance (shift x s) (32*k) := insert_clock hA hx.1
  have hrect := insertion_rectangle hC hD hR h₀ h₁ hi _ le_rfl
  have hg := position_rectangle hR' (by linarith : 4/3 ≤ D) hrect.1 hrect.2
  have hbefore := insertion_before hC hD hR h₀ h₁ hi hs
  rw [← hv] at hbefore
  have hneg := hg.2
  rw [← hv] at hneg
  have hw : normWindow r (shift x v) ∈ follows (horizontal (scaledPosition x v R) L D) (1/2) :=
    hx.2
  obtain ⟨hf,hout⟩ := horizontal_on_shift hbefore hR' hr (by linarith : 0 ≤ L)
    (by linarith : 1 ≤ D) hneg hw
  exact embedded_of_ball hC hD hR hL hH h₀ h₁ hi hs hf hout

/-- The tube argument costs a constant factor independent of the scale
and number of inserted blocks. The only scale-sensitive probability is
arrival at the compact target before the first quadrant crossing. -/
theorem embedded_probability (a D e C L : ℝ)
    (he₀ : 0 < e) (he₁ : e ≤ 1/2) (hea : e < a) (haD : a ≤ D)
    (hC : 1 ≤ C) (hD : 1000*C ≤ D) (hL : 4*D ≤ L)
    (hf : ∀ᵐ x ∂Law (wiener unitCov), entrance x ≠ ∞) :
    ∃ c > (0:ℝ), ∀ (R : ℝ) (r : ℝ≥0) (k : ℕ) (H : ℝ),
      1 ≤ R → Real.sqrt (r:ℝ) = R → 0 < r → 0 < H →
      c * (Law (wiener unitCov)).real (arrival a R) *
        (Law (wiener unitCov)).real (Insertion entrance k H (C*R)) ≤
          (Law (wiener unitCov)).real (parts entrance 0 ⁻¹' Embedded H (L*R)) := by
  obtain ⟨ce,hce,hen⟩ := enter_probability a D e he₀
  obtain ⟨cx,hcx,hex⟩ := exit_probability L D (5*D/4) (by linarith)
  refine ⟨cx*ce,by positivity,?_⟩
  intro R r k H hR hr hp hH
  let τ := delay (arrivalStop a R) r
  let A := enterEvent a R D e r
  let τ' := insertStop τ k
  let A' := insertEvent A τ k H (C*R)
  let P := Law (wiener unitCov)
  have ht : Stop τ := (hit_stop (Wedge.near_closed a R)).delay r
  have ha : Decided τ A := enter_event_decided a R D e r
  have ht' : Stop τ' := ht.after (entrance_stop.epoch _)
  have ha' : Decided τ' A' := insert_decided ht ha k H (C*R)
  have hb (x : Path) (hx : x ∈ A') : ‖position τ' R x‖ ≤ 5*D/4 := by
    let s := (τ x).toNNReal
    obtain ⟨_,h₀,h₁⟩ := enter_event_geometry (by linarith : 0 < R) hr haD hea hx.1
    have hu : shift x s ∈ Insertion entrance k H (C*R) := hx.2.2
    have h₀' : |x s 0-1-D*R| ≤ R/2 := h₀.trans (by nlinarith)
    have h₁' : |x s 1-1+D*R| ≤ R/2 := h₁.trans (by nlinarith)
    have hrect := insertion_rectangle hC hD hR h₀' h₁' hu _ le_rfl
    have hnorm := (position_rectangle (by linarith : 0 < R)
      (by linarith : 4/3 ≤ D) hrect.1 hrect.2).1
    change ‖scaledPosition x ((insertStop τ k x).toNNReal) R‖ ≤ 5*D/4
    rw [insert_clock ha hx]
    exact hnorm
  calc
    (cx*ce) * P.real (arrival a R) * P.real (Insertion entrance k H (C*R)) =
      cx * ((ce * P.real (arrival a R)) * P.real (Insertion entrance k H (C*R))) := by ring
    _ ≤ cx * (P.real A * P.real (Insertion entrance k H (C*R))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hen R r (by linarith) hp) measureReal_nonneg) hcx.le
    _ = cx * P.real A' := by rw [insert_probability ht ha hf]
    _ ≤ P.real (exitEvent τ' A' r R L D) := hex τ' A' R r ht' ha' hp hb
    _ ≤ _ := measureReal_mono (embed_pathwise hR hr haD hea he₁ hC hD hL hH)
      (measure_ne_top P _)

#print axioms embed_pathwise
#print axioms exit_probability
#print axioms embedded_probability
end
end KiwiLean.P5e.Tube
