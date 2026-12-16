import KiwiLean.R412.TerrainSteps

/-!
# R412: the chamber of a mixed ball

Within a mixed ball the two tags determine the common
long edge. Any other supported coordinate of two vertices
in the ball is constant at an endpoint. This is precisely
the halo extension condition, with no case split according
to whether the other edge is long or short.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

variable [Fintype E]

omit [Fintype E] in
theorem across (hx : x ∈ T.core e) (hy : y ∈ T.core e)
    (hd : gd G x y ≤ R+1) (hne : T.tag x ≠ T.tag y) :
    e ∉ S ∧ (∃ s ∈ Set.Ioo 0 (O.length e), F.send x = O.atPos e s) ∧
      ∃ s ∈ Set.Ioo 0 (O.length e), F.send y = O.atPos e s := by
  rcases T.mixed x with h|⟨f,hf,hu⟩
  · exact (hne (h y hd).symm).elim
  have h₁ := (hu x (by rw [gd_self]; linarith [T.unit,T.radius])).1
  have h₂ := (hu y hd).1
  have he : e = f := by
    obtain ⟨s,hs,hh⟩ := h₁
    obtain ⟨t,ht,hh'⟩ := h₂
    exact T.sectors.far_name hne hx hy
      (T.position _ _ _ (Set.Ioo_subset_Icc_self hs) hh)
      (T.position _ _ _ (Set.Ioo_subset_Icc_self ht) hh')
  subst e
  exact ⟨hf,h₁,h₂⟩

theorem foreign (hz : z ∉ T.core e) (hx : x ∈ T.core e) (hy : y ∈ T.core e)
    (h₁ : gd G z x ≤ R+1) (h₂ : gd G z y ≤ R+1) :
    T.axis e x = T.axis e y ∧ (T.axis e x = 0 ∨ T.axis e x = O.length e) := by
  rcases T.mixed z with h|⟨f,_,hu⟩
  · have hh : T.tag x = T.tag z := h x h₁
    exact (hz (show T.sectors.atNode (T.tag z) e from
      hh ▸ (show T.sectors.atNode (T.tag x) e from hx))).elim
  obtain ⟨s,hs,hs'⟩ := (hu x h₁).1
  obtain ⟨t,ht,ht'⟩ := (hu y h₂).1
  obtain ⟨r,hr,hr'⟩ := (hu z (by rw [gd_self]; linarith [T.unit,T.radius])).1
  have hn : f ≠ e := by
    rintro rfl
    exact hz (T.written _ (Set.Ioo_subset_Icc_self hr) hr')
  have hm : T.tag x = T.tag y := by
    by_contra ht₀
    exact hn (T.sectors.far_name ht₀
      (T.written _ (Set.Ioo_subset_Icc_self hs) hs')
      (T.written _ (Set.Ioo_subset_Icc_self ht) ht') hx hy)
  rw [T.read hx hs' (Set.Ioo_subset_Icc_self hs),
    T.read hy ht' (Set.Ioo_subset_Icc_self ht),rod,rod,ite_eq_right hn,ite_eq_right hn,hm]
  exact ⟨rfl,H.pin_pair _ _ _ _⟩

theorem joint (hx : x ∈ T.core e) (hy : y ∈ T.core e)
    (hd : gd G x y ≤ R+1) :
    T.axis e y = H.reading O (T.sectors.star (T.tag x)) e (F.send y) := by
  by_cases hn : T.tag x = T.tag y
  · rw [hn]; rfl
  obtain ⟨t,ht,hh⟩ := (T.across hx hy hd hn).2.2
  have hv := Set.Ioo_subset_Icc_self ht
  rw [T.own hh hv,hh,T.intrinsic.read_at (T.sectors.acyclic _)
    (T.sectors.mem_star.mpr hx) (T.sectors.mem_star.mpr hx) hv,rod,ite_eq_left rfl]

theorem crossing (hx : x ∈ T.core e) (hy : y ∈ T.core e)
    (hxy : G.Adj x y) (ht : T.axis e x < T.axis e y) :
    T.axis e y - T.axis e x ≤ 1 ∧
    ∀ q ∈ Set.Icc (T.axis e x) (T.axis e y), O.atPos e q ∈ F.arc x y := by
  rw [T.joint hx hy (by rw [gd_adj hxy]; linarith [T.radius,T.unit])] at ht ⊢
  have hf := T.sectors.acyclic (T.tag x)
  have he := T.sectors.mem_star.mpr (show T.sectors.atNode (T.tag x) e from hx)
  exact ⟨T.intrinsic.increasing hf he F hxy (T.contains_arc _ _) ht,
    T.intrinsic.arc_crosses hf he F hxy (T.contains_arc _ _) ht⟩

theorem varies (hx : x ∈ T.core e) (hy : y ∈ T.core e) (hxy : G.Adj x y) :
    |T.axis e x - T.axis e y| ≤ 1 := by
  rcases lt_trichotomy (T.axis e x) (T.axis e y) with h|h|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact (T.crossing hx hy hxy h).1
  · rw [h,sub_self,abs_zero]; exact zero_le_one
  rw [abs_of_pos (sub_pos.mpr h)]
  exact (T.crossing hy hx hxy.symm h).1

end Terrain
end Diagram
end KiwiLean.R412.Routing
