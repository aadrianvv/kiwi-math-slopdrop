import KiwiLean.R400.FixedSchifferAnchored
import KiwiLean.R400.FixedSchifferExterior
import Mathlib.Tactic.Ring

/-!
# Every field in the actual one-anchor span admits the same Schiffer construction

The exterior holomorphy, boundary tangency, and a removable product f′v
are all closed under real linear combinations. Thus no decomposition
into separate variations or multiple independently chosen corrections
is needed. A double pole is supplied only if the derivative vanishes
to second order at the actual anchor.
-/

namespace KiwiLean.R400.FixedSchifferAnchoredField

open Complex Set Metric
open FixedSchifferAnchored FixedSchifferExterior FixedSchifferInnerPatch FixedStationarityFields

noncomputable section

structure RemovableTangent (R r : ℝ) (f : ℂ→ℂ) (x : ℂ) (v : ℂ→ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ v (closedExterior R r x)
  tangent : ∀ z : ℂ, ‖z‖=R → (v z/z).re=0
  removable : ∃ E : ℂ→ℂ, AnalyticOnNhd ℂ E (ball (0:ℂ) R) ∧
    ∀ z∈ball (0:ℂ) R, z≠x → E z=deriv f z*v z

def removableSpan (R r : ℝ) (f : ℂ→ℂ) (x : ℂ) : Submodule ℝ (ℂ→ℂ) where
  carrier := {v | RemovableTangent R r f x v}
  zero_mem' := ⟨fun _ _ => analyticAt_const,fun _ _ => by simp,
    ⟨fun _ => 0,fun _ _ => analyticAt_const,fun _ _ _ => by simp⟩⟩
  add_mem' := by
    intro v w hv hw
    have A : RemovableTangent R r f x v := hv
    have B : RemovableTangent R r f x w := hw
    obtain ⟨E,e,he⟩ := A.removable
    obtain ⟨F,hF,hq⟩ := B.removable
    refine ⟨fun z hz => (A.analytic z hz).add (B.analytic z hz),?_,?_⟩
    · intro z hz
      change ((v z+w z)/z).re=0
      rw [add_div,add_re,A.tangent z hz,B.tangent z hz,add_zero]
    · refine ⟨fun z => E z+F z,fun z hz => (e z hz).add (hF z hz),?_⟩
      intro z hz hne
      change E z+F z=deriv f z*(v z+w z)
      rw [he z hz hne,hq z hz hne,mul_add]
  smul_mem' := by
    intro c v hv
    have A : RemovableTangent R r f x v := hv
    obtain ⟨E,e,he⟩ := A.removable
    refine ⟨fun z hz => analyticAt_const.mul (A.analytic z hz),?_,?_⟩
    · intro z hz
      change ((c:ℂ)*v z/z).re=0
      rw [mul_div_assoc,re_ofReal_mul,A.tangent z hz,mul_zero]
    · refine ⟨fun z => (c:ℂ)*E z,fun z hz => analyticAt_const.mul (e z hz),?_⟩
      intro z hz hne
      change (c:ℂ)*E z=deriv f z*((c:ℂ)*v z)
      rw [he z hz hne]
      ring

private theorem disk_analytic (R : ℝ) (a z : ℂ) : AnalyticAt ℂ (diskField R a) z := by
  unfold diskField
  exact analyticAt_const.sub ((analyticAt_const.mul (analyticAt_id.pow 2)).div_const)

theorem anchored_field_removable_tangent {R r : ℝ} {f v : ℂ→ℂ} {x : ℂ}
    (rp : 0<r) (xIn : x∈ball (0:ℂ) R)
    (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R)) (xCrit : deriv f x=0)
    (vmem : v∈anchoredSpan R f x) : RemovableTangent R r f x v := by
  have xn : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have Rpos : 0<R := (norm_nonneg _).trans_lt xn
  have basis : anchoredGenerators R f x ⊆ removableSpan R r f x := by
    intro w hw
    change (∃ c : ℂ, w=diskField R c) ∨ (∃ c : ℂ, w=poleField R c x) ∨
      (deriv (deriv f) x=0 ∧ ∃ c : ℂ, w=doublePoleField R c x) at hw
    change RemovableTangent R r f x w
    rcases hw with ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨multiple,c,rfl⟩
    · exact ⟨fun z _ => disk_analytic R c z,fun z hz => diskField_tangent Rpos hz,
        ⟨fun z => deriv f z*diskField R c z,
          fun z hz => (analytic z hz).deriv.mul (disk_analytic R c z),fun _ _ _ => rfl⟩⟩
    · have eq : schifferField R 1 c x=poleField R c x :=
        funext (schifferField_one R c x)
      have av := schifferField_analytic_closedExterior Rpos rp xn 1 c
      rw [eq] at av
      obtain ⟨E,e,he⟩ := exists_holomorphic_pole_product analytic xIn
        (n:=1) (first_order_at_critical (analytic x xIn) xCrit) c
      rw [eq] at he
      exact ⟨av,fun z hz => poleField_tangent Rpos hz xn,E,e,he⟩
    · have eq : schifferField R 2 c x=doublePoleField R c x :=
        funext (schifferField_two R c x)
      have av := schifferField_analytic_closedExterior Rpos rp xn 2 c
      rw [eq] at av
      obtain ⟨E,e,he⟩ := exists_holomorphic_pole_product analytic xIn
        (n:=2) (second_order_at_multiple_critical (analytic x xIn) xCrit multiple) c
      rw [eq] at he
      exact ⟨av,fun z hz => doublePoleField_tangent Rpos hz xn,E,e,he⟩
  exact (Submodule.span_le.mpr basis) vmem

end
end KiwiLean.R400.FixedSchifferAnchoredField
