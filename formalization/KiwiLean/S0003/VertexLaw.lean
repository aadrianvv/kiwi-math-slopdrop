import KiwiLean.S0003.OffsetLaw
import KiwiLean.S0003.Hyperplanes

/-! Exact d-plane intersection probability. The Jacobian accounts
for dependent normals automatically by a zero determinant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

abbrev Coord (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := Coord d →L[ℝ] ℝ

variable {α : Type*} {d : ℕ}

def rows (F : Fin d → Form d) : Coord d →ₗ[ℝ] Coord d :=
  LinearMap.pi fun i => (F i).toLinearMap

def jac (F : Fin d → Form d) := |LinearMap.det (rows F)|

lemma rows_meas (F : Fin d → Form d) {Q : Set (Coord d)} (h : IsSigmaCompact Q) :
    MeasurableSet (rows F '' Q) := by
  obtain ⟨K,b,e⟩ := h.image (rows F).continuous_of_finiteDimensional
  rw [←e]
  exact MeasurableSet.iUnion fun n => (b n).isClosed.measurableSet

def crossesWindow (F : α → Form d) (Q : Set (Coord d)) (t : Finset α) :=
  {a : α → ℝ | (Q ∩ level F a t).Nonempty}

lemma select_rows (F : α → Form d) (Q : Set (Coord d)) {t : Finset α} (e : Fin d ≃ t) :
    crossesWindow F Q t =
      (fun a : α → ℝ => fun i => a (e i)) ⁻¹' (rows (fun i => F (e i)) '' Q) := by
  ext a
  constructor
  · rintro ⟨x,h,g⟩
    exact ⟨x,h,funext fun i => g _ (e i).property⟩
  rintro ⟨x,h,g⟩
  refine ⟨x,h,fun i hi => ?_⟩
  obtain ⟨j,r⟩ := e.surjective ⟨i,hi⟩
  have E : F (e j) x = a (e j) := congrFun g j
  rw [r] at E
  exact E

variable [Fintype α]

lemma vertex_probability {T : ℝ} (p : 0 < T) (F : α → Form d) {Q : Set (Coord d)}
    (h : IsSigmaCompact Q) (w : ∀ i, ∀ x ∈ Q, |F i x| ≤ T)
    {t : Finset α} (e : Fin d ≃ t) :
    (iid α (offsetLaw T)).real (crossesWindow F Q t) =
      (1/(2*T))^d * (jac (fun i => F (e i)) * volume.real Q) := by
  let inst := offset_prob p
  let A (i : Fin d) := F (e i)
  have L := subfamily (offsetLaw T)
    (show Function.Injective (fun i : Fin d => (e i).val) from
      Subtype.val_injective.comp e.injective)
  have C : rows A '' Q ⊆ univ.pi (fun _ => Icc (-T) T) := by
    rintro _ ⟨x,hx,rfl⟩ i _
    exact abs_le.mp (w _ _ hx)
  rw [measureReal_def,select_rows F Q e,←Measure.map_apply L.measurable (rows_meas A h),
    L.map_eq,iid_offsets p,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (rows_meas A h),
    inter_eq_left.mpr C,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Arrangement
end KiwiLean.S0003
