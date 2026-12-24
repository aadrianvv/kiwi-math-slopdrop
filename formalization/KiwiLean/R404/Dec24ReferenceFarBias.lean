import KiwiLean.R404.Dec24ReferenceRectangleCore
import KiwiLean.R404.TriangularSiteLawMonotone

/-! A compact bias-neighborhood supplier suffices for the actual all-p
reference rectangle laws. Away from the critical point, compare the
unfavorable crossing color to the fixed boundary parameter. The inner
one-arm bound is trivial on the bounded reference-length interval. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory
open scoped Classical Real

private theorem open_reference_rectangle_increasing (s : ℕ) : IncreasingColors (openHorizontalCrossing s) := by
  rintro a b ⟨r, hr⟩ h
  exact ⟨r, fun z hz => h z (hr hz)⟩

private theorem closed_reference_rectangle_decreasing (s : ℕ) :
    ∀ ⦃old new : Config⦄, old ∈ wideClosedCrossing s → colorBelow old new → new ∈ wideClosedCrossing s := by
  rintro old new ⟨u,v,hu,hv,W⟩ h
  refine ⟨u,v,hu,hv,W.mono ?_⟩
  rintro z ⟨hc,hr⟩
  refine ⟨?_,hr⟩
  change old z = false at hc
  change new z = false
  cases hN : new z with
  | false => rfl
  | true => have hh := h z hN; rw [hc] at hh; contradiction

theorem referenceRectangles_of_near_bias {e A B c : ℝ}
    (he : 0<e) (he' : e≤1/2) (hA : 0≤A) (hB : 0≤B) (hc : 0<c)
    (near : ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ)≠1/2 → |(p:ℝ)-1/2|≤e →
      ((p:ℝ)<1/2 → SubcriticalTailInputs p (referenceRadius p) A B c) ∧
      (1/2<(p:ℝ) → SupercriticalTailInputs p (referenceRadius p) A B c)) :
    ReferenceRectangleInputs := by
  let minus : Set.Icc (0:ℝ) 1 := ⟨1/2-e,by constructor <;> linarith⟩
  let plus : Set.Icc (0:ℝ) 1 := ⟨1/2+e,by constructor <;> linarith⟩
  let D := e^(-(4/3:ℝ))
  have hm : (minus:ℝ)<1/2 := by change 1/2-e<1/2;linarith
  have hp : 1/2<(plus:ℝ) := by change 1/2<1/2+e;linarith
  have hmBias : |(minus:ℝ)-1/2|=e := by change |1/2-e-1/2|=e;rw [abs_of_nonpos (by linarith)];ring
  have hpBias : |(plus:ℝ)-1/2|=e := by change |1/2+e-1/2|=e;rw [abs_of_nonneg (by linarith)];ring
  have hmD : referenceRadius minus=D := by unfold referenceRadius D;rw [hmBias]
  have hpD : referenceRadius plus=D := by unfold referenceRadius D;rw [hpBias]
  have hD : 1≤D := hmD ▸ referenceRadius_ge_one minus hm.ne
  have hD0 : 0<D := by linarith
  have hmLaw := (near minus hm.ne hmBias.le).1 hm
  have hpLaw := (near plus hp.ne' hpBias.le).2 hp
  let A' := max A (D^armExponent)
  let c' := c/D
  have hA' : 0≤A' := hA.trans (le_max_left _ _)
  have hc' : 0<c' := div_pos hc hD0
  have hcc : c'≤c := div_le_self hc.le hD
  refine ⟨A',B,c',hA',hB,hc',?_⟩
  intro p hpc
  let T := referenceRadius p
  have hT : 1≤T := referenceRadius_ge_one p hpc
  have hT0 : 0<T := by linarith
  have nearArm (h : ∀ L : ℕ, 0<L → (L:ℝ)≤T → (siteLaw p).real (fullPlaneArm 0 L)≤A*(L:ℝ)^(-armExponent)) :
      ∀ L : ℕ, 0<L → (L:ℝ)≤T → (siteLaw p).real (fullPlaneArm 0 L)≤A'*(L:ℝ)^(-armExponent) := by
    intro L hL hLT
    exact (h L hL hLT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have nearExp (s : ℕ) : B*Real.exp (-(c*((s:ℝ)/T)))≤B*Real.exp (-(c'*((s:ℝ)/T))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcc (by positivity)))) hB
  by_cases hn : |(p:ℝ)-1/2|≤e
  · by_cases hlt : (p:ℝ)<1/2
    · have h := (near p hpc hn).1 hlt
      exact Or.inl ⟨nearArm h.inner_arm,fun s hs => (h.rectangle s hs).trans (nearExp s)⟩
    · have hgt : 1/2<(p:ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) hpc.symm
      have h := (near p hpc hn).2 hgt
      exact Or.inr ⟨nearArm h.inner_arm,fun s hs => (h.closed_rectangle s hs).trans (nearExp s)⟩
  have hfar : e≤|(p:ℝ)-1/2| := le_of_lt (lt_of_not_ge hn)
  have hTD : T≤D := Real.rpow_le_rpow_of_nonpos he hfar (by norm_num : -(4/3:ℝ)≤0)
  have farArm (L : ℕ) (hL : 0<L) (hLT : (L:ℝ)≤T) :
      (siteLaw p).real (fullPlaneArm 0 L)≤A'*(L:ℝ)^(-armExponent) := by
    have hl : 0<(L:ℝ) := by exact_mod_cast hL
    have ha : 0≤armExponent := by norm_num [armExponent]
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (L:ℝ)^armExponent*(L:ℝ)^(-armExponent) := by rw [←Real.rpow_add hl,add_neg_cancel,Real.rpow_zero]
      _ ≤ A'*(L:ℝ)^(-armExponent) := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow hl.le (hLT.trans hTD) ha).trans (le_max_right _ _)) (by positivity)
  have farExp (s : ℕ) : B*Real.exp (-(c*((s:ℝ)/D)))≤B*Real.exp (-(c'*((s:ℝ)/T))) := by
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      c'*((s:ℝ)/T) ≤ c'*(s:ℝ) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hT) hc'.le
      _ = c*((s:ℝ)/D) := by unfold c';ring
  by_cases hlt : (p:ℝ)<1/2
  · have hle : p≤minus := by
      change (p:ℝ)≤1/2-e
      rw [abs_of_neg (sub_neg.mpr hlt)] at hfar
      linarith
    refine Or.inl ⟨farArm,?_⟩
    intro s hs
    have hmono := siteLaw_real_mono_of_increasing hle (measurableSet_openHorizontalCrossing s)
      (open_reference_rectangle_increasing s)
    have hbnd := hmLaw.rectangle s hs
    rw [hmD] at hbnd
    exact hmono.trans (hbnd.trans (farExp s))
  · have hle : plus≤p := by
      change 1/2+e≤(p:ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))] at hfar
      linarith
    refine Or.inr ⟨farArm,?_⟩
    intro s hs
    have hmono := siteLaw_real_antitone_of_decreasing hle (measurableSet_wideClosedCrossing s)
      (closed_reference_rectangle_decreasing s)
    have hbnd := hpLaw.closed_rectangle s hs
    rw [hpD] at hbnd
    exact hmono.trans (hbnd.trans (farExp s))

#print axioms referenceRectangles_of_near_bias
end KiwiLean.R404.Triangular
end
