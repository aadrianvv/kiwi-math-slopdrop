
import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.TriangularFreshTrialProbability

/-! The two circuit trials on the exact finite strip support used by
FISHER. Square sides are interpreted under the original infinite site
law and then restricted to the specified finite bits, without any
conditioning on the old crossing. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

theorem stripTrialDomain_eq_box {t : ℕ} {column : ℤ} {peak : Site}
    (hcol : |peak.1-column| ≤ 2*(t:ℤ)) :
    stripTrialDomain t column peak = boxAround peak (16*t) := by
  refine le_antisymm inter_subset_left ?_
  intro x hx
  refine ⟨hx,?_⟩
  have h := hx
  rw [boxAround_eq_prod] at h
  have a : peak.1 - ((16*t:ℕ):ℤ) ≤ x.1 := h.1.1
  have b : x.1 ≤ peak.1 + ((16*t:ℕ):ℤ) := h.1.2
  have z : |x.1-peak.1| ≤ 16*(t:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  change |x.1-column| ≤ 20*(t:ℤ)
  rw [show x.1-column=(x.1-peak.1)+(peak.1-column) by ring]
  exact (abs_add_le _ _).trans ((add_le_add z hcol).trans (by omega))

theorem measureReal_le_trial_of_preimage_subset {p : Set.Icc (0:ℝ) 1}
    {S : Set Site} (hS : S.Finite) {A : Set Config} {T : Set (S→Bool)}
    (sub : A ⊆ readColors S ⁻¹' T) :
    (siteLaw p).real A ≤ (colorsOnLaw S p).real T := by
  let : Finite S := hS.to_subtype
  exact (measureReal_mono (μ := siteLaw p) sub).trans_eq
    ((measurePreserving_readColors S p).measureReal_preimage (Set.to_countable T).measurableSet.nullMeasurableSet)

theorem StripWindow.small_trial {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {t J : ℕ} (ht : 20≤t) (hJ : 20≤J) (range : 2*t≤J*m) (column : ℤ) (peak z : Site)
    (hcol : |peak.1-column|≤2*(t:ℤ)) (hclose : latticeDist peak z≤5*t) :
    (q^(2*J+1))^4 ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (smallCircuitTrial (stripTrialDomain t column peak) z t) := by
  let S := stripTrialDomain t column peak
  have fit : boxAround z t ⊆ S := by
    change boxAround z t ⊆ stripTrialDomain t column peak
    rw [stripTrialDomain_eq_box hcol]
    intro x hx
    have H : latticeDist peak x≤5*t+t := boxAround_subset_add hclose hx
    exact H.trans (by omega)
  refine (H.open_circuit hm z ht hJ range).trans
    (measureReal_le_trial_of_preimage_subset (finite_stripTrialDomain t column peak) ?_)
  rintro ω ⟨C,hC⟩
  refine ⟨C,?_⟩
  rw [localOpenSites_read]
  exact fun x hx => ⟨hC hx,fit (C.boundary_subset_box hx)⟩

private theorem measurable_squareSideTests (r k : ℕ) : MeasurableSet (squareSideTests r k) := by
  let a : ℤ := r
  let d : ℤ := k
  have B := (local_horizontalRect (-a) (-a) (2*r) k).measurableSet (axisRectangle_finite _ _ _ _)
  have T := (local_horizontalRect (-a) (a-d) (2*r) k).measurableSet (axisRectangle_finite _ _ _ _)
  have L := (local_verticalRect (-a) (-a) k (2*r)).measurableSet (axisRectangle_finite _ _ _ _)
  have R := (local_verticalRect (a-d) (-a) k (2*r)).measurableSet (axisRectangle_finite _ _ _ _)
  exact B.inter (T.inter (L.inter R))

theorem StripWindow.large_trial {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {t J : ℕ} (ht : 0<t) (hJ : 11≤J) (range : 22*t≤J*m) (column : ℤ) (peak : Site)
    (hcol : |peak.1-column|≤2*(t:ℤ)) :
    (q^(2*J+1))^4 ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (largeCircuitTrial (stripTrialDomain t column peak) peak t) := by
  let S := stripTrialDomain t column peak
  let E := squareSideTests (11*t) (2*t)
  have ht2 : 0<2*t := by omega
  have klt : 2*t<11*t := by omega
  have ratio : 2*(11*t)≤J*(2*t) := by
    have H := Nat.mul_le_mul_right (2*t) hJ
    omega
  have low : (q^(2*J+1))^4 ≤ (siteLaw p).real E :=
    H.squareSides hm ht2 klt ratio (by omega)
  have hmap : (siteLaw p).real (shiftConfig peak ⁻¹' E) = (siteLaw p).real E :=
    (measurePreserving_shiftConfig p peak).measureReal_preimage (measurable_squareSideTests _ _).nullMeasurableSet
  have sub : shiftConfig peak ⁻¹' E ⊆ readColors S ⁻¹' largeCircuitTrial S peak t := by
    intro ω hω
    obtain ⟨C,hC,hh⟩ := squareSideTests_surrounds ht2 klt hω
    let D := C.shift peak
    have hD : D.Surrounds peak := by
      simpa only [add_zero] using C.shift_surrounds peak hC
    have bounds (x : Site) (hx : x∈D.vertices) :
        9*t≤latticeDist peak x ∧ latticeDist peak x≤11*t ∧ ω x=true := by
      let y := -peak+x
      have e : peak+y=x := by dsimp [y]; abel
      have hy : y∈C.vertices := (C.shift_mem_vertices_iff peak y).mp (e.symm ▸ hx)
      have hd : latticeDist peak x=latticeDist 0 y := by
        rw [← e]
        simpa only [add_zero] using latticeDist_add_left peak 0 y
      obtain ⟨lo,hi,ho⟩ := hh y hy
      change ω (peak+y)=true at ho
      refine ⟨?_,?_,?_⟩
      · rw [hd]; omega
      · rw [hd]; exact hi
      · rwa [e] at ho
    refine ⟨D,hD,fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩,?_⟩
    rw [localOpenSites_read]
    intro x hx
    have B := bounds x hx
    refine ⟨B.2.2,?_⟩
    change x∈stripTrialDomain t column peak
    rw [stripTrialDomain_eq_box hcol]
    exact B.2.1.trans (by omega)
  exact (low.trans_eq hmap.symm).trans
    (measureReal_le_trial_of_preimage_subset (finite_stripTrialDomain t column peak) sub)

#print axioms StripWindow.small_trial
#print axioms StripWindow.large_trial

end
end KiwiLean.R404.Triangular.RectPivotal

