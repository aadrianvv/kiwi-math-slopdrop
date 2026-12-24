import KiwiLean.R412.ChartWord

/-!
# R412: the order-free potential certificate

A projected leg list is not a walk in its stored order. Test an
endpoint potential against total variation instead. A waypoint
walk, in any permutation of the legs, suffices; alternatively use
the exact signed flow identity. Testing the clipped radial
potential proves the same LP lower bound without sorting legs.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

variable {X E Y : Type*} [MetricSpace Y] {D s : ℝ} (T : Adaptive.Host Y E)
  (A : E → Adaptive.ProjectionAxis X D)

namespace Parts
open Adaptive

def position (e : E) (x : X) := T.atPos e ((A e).t x)

def Contributions (P : Parts X E) (φ : Y → ℝ) :=
  ∑ i, |φ (position T A (P.edge i) (P.dst i)) - φ (position T A (P.edge i) (P.src i))|

def Carries (P : Parts X E) (u v : Y) :=
  ∀ φ : Y → ℝ, |φ v - φ u| ≤ P.Contributions T A φ

def Balances (P : Parts X E) (u v : Y) :=
  ∀ φ : Y → ℝ, φ v - φ u =
    ∑ i, (φ (position T A (P.edge i) (P.dst i)) - φ (position T A (P.edge i) (P.src i)))

variable {T A} {P : Parts X E} {u v : Y}

theorem Balances.carries (h : P.Balances T A u v) : P.Carries T A u v := by
  intro φ
  rw [h φ]
  exact abs_sum_le_sum_abs ..

theorem Traces.carries (h : P.Traces T A u v) : P.Carries T A u v := by
  obtain ⟨q,rfl,rfl,hq⟩ := h
  intro φ
  have he : φ (q P.n) - φ (q 0) = ∑ i : Fin P.n, (φ (q (i.val+1))-φ (q i)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => φ (q (j+1))-φ (q j))]
    exact (sum_range_sub (fun j => φ (q j)) P.n).symm
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rcases hq i with hi|⟨hi,hj⟩
  · rw [hi,sub_self,abs_zero]
    exact abs_nonneg _
  · rw [hi,hj]
    exact le_rfl

theorem Carries.dominate (h : P.Carries T A u v) (hs : 0 < s) :
    scaled s (dist u v) ≤ P.cost (fun e => (A e).metric hs) := by
  have hh := h (radial s u)
  have he : radial s u u = 0 := by simp [radial,scaled]
  rw [he,sub_zero,abs_of_nonneg (radial_bound hs u v).1,radial,dist_comm v u] at hh
  refine hh.trans (sum_le_sum fun i _ => ?_)
  let a := position T A (P.edge i) (P.src i)
  let c := position T A (P.edge i) (P.dst i)
  change |radial s u c - radial s u a| ≤ scaled s |(A (P.edge i)).t (P.src i) -
    (A (P.edge i)).t (P.dst i)|
  rw [abs_sub_comm]
  apply le_min
  · exact abs_sub_le_iff.mpr ⟨by linarith [(radial_bound hs u a).2,(radial_bound hs u c).1],
      by linarith [(radial_bound hs u c).2,(radial_bound hs u a).1]⟩
  have hl := lipschitzWith_iff_dist_le_mul.mp (T.lip (P.edge i))
    ((A (P.edge i)).t (P.src i)) ((A (P.edge i)).t (P.dst i))
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  exact (radial_lipschitz hs u a c).trans (div_le_div_of_nonneg_right hl hs.le)

end Parts

namespace ChartWord
open Parts

def variation (φ : Y → ℝ) (p : E × X × X) :=
  |φ (position T A p.1 p.2.2)-φ (position T A p.1 p.2.1)|

theorem sum_variation (w : ChartWord X E) (φ : Y → ℝ) :
    w.parts.Contributions T A φ = (w.map (variation T A φ)).sum := by
  change (∑ i, variation T A φ (w.get i)) = _
  rw [← List.sum_ofFn]
  change (List.ofFn (variation T A φ ∘ w.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem reorder {w z : ChartWord X E} (hp : w.Perm z) (u v : Y) :
    w.parts.Carries T A u v ↔ z.parts.Carries T A u v := by
  unfold Carries
  apply forall_congr'
  intro φ
  rw [sum_variation,sum_variation,(hp.map (variation T A φ)).sum_eq]

end ChartWord
end KiwiLean.R412
