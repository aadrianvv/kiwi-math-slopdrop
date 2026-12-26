import KiwiLean.R404.DrivePilot

/-! The auxiliary comparison process starts from the prescribed
angle. A clipping scale chosen before observing the grid data keeps
the entire comparison process nonnegative. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Polygon

theorem reflected {a f : ℝ → ℝ} {d T : ℝ} (h : Reference d T a f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ca : ContinuousOn a (Icc 0 T)) (zero : 0 ≤ a 0)
    (lip : ∀ s t : ℝ, s ≤ t → (a s - a t)*d ≤ t-s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ a t + f t := by
  by_contra! neg
  let S := Icc 0 t ∩ (fun u => a u + f u) ⁻¹' Ici 0
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have cl : IsClosed S :=
    ((ca.add h.continuous).mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have mem : (0:ℝ) ∈ S := ⟨⟨le_rfl,ht.1⟩,show 0 ≤ a 0+f 0 by rwa [h.1,add_zero]⟩
  obtain ⟨s,hs,last⟩ := (isCompact_Icc.of_isClosed_subset cl inter_subset_left).exists_isMaxOn
    ⟨0,mem⟩ continuousOn_id
  have start : 0 ≤ a s + f s := hs.2
  have st : s < t := hs.1.2.lt_of_ne (by rintro rfl;exact neg.not_ge start)
  obtain ⟨c,hc,e⟩ := h.secant hs.1.1 st ht.2
  have fail : a c + f c < 0 := by
    refine lt_of_not_ge fun pos => hc.1.not_ge ?_
    exact last (show c ∈ S from ⟨⟨hs.1.1.trans hc.1.le,hc.2.le⟩,pos⟩)
  have cut : confine d (a c + f c) = d :=
    max_eq_right ((min_le_left _ _).trans (fail.le.trans dp.le))
  rw [angular,cut] at e
  have gain : a s - a t ≤ f t - f s := by
    rw [e]
    apply le_of_mul_le_mul_right _ dp
    linarith only [lip s t st.le,mul_le_mul_of_nonneg_right (cot_mid dp ds) (sub_nonneg.mpr st.le)]
  linarith only [start,gain,neg]

theorem pilot (m : ℕ) {δ T r c : ℝ} (dp : 0 < δ) (tp : 0 ≤ T) (rp : 0 < r) (cp : 0 ≤ c) :
    ∃ (d : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ → ℝ), 0 < d ∧ d ≤ r/10 ∧
      ∀ y : EuclideanSpace ℝ (Fin m),
        Reference d T (fun x => path (r/40) δ y x + c) (f y) ∧
        ∀ t ∈ Icc 0 T, 0 ≤ path (r/40) δ y t + c + f y t := by
  let L : ℝ := m*(r/40)/δ
  let d := min (r/10) (min (1/4) (1/(1+L)))
  have lp : 0 ≤ L := by unfold L;positivity
  have pos : 0 < d := by unfold d;positivity
  have small : d ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have bd : L*d ≤ 1 := by
    have le : d ≤ 1/(1+L) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 1+L)).mp le,pos]
  let a := fun (y : EuclideanSpace ℝ (Fin m)) x => path (r/40) δ y x + c
  have ca (y) : ContinuousOn (a y) (Icc 0 T) :=
    ((path_cont _ _ _).add continuous_const).continuousOn
  choose f ref using fun y => reference_exists pos (by linarith [Real.two_le_pi]) tp (ca y)
  refine ⟨d,f,pos,min_le_left _ _,fun y => ⟨ref y,?_⟩⟩
  intro t ht
  apply reflected (ref y) pos small (ca y) (by unfold a;rwa [Polygon.zero _ dp _,zero_add]) _ ht
  intro x z xz
  have u := path_lip (by positivity : 0 ≤ r/40) dp (m:=m) y x z
  rw [abs_of_nonpos (sub_nonpos.mpr xz),neg_sub] at u
  unfold a
  rw [add_sub_add_right_eq_sub]
  apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans u) pos.le).trans
  change L*(z-x)*d ≤ z-x
  linarith only [mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr xz)]

#print axioms pilot

end Shadow

end
end KiwiLean.R404.Triangular.Drive
