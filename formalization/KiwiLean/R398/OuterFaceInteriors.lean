import KiwiLean.R398.OuterFaceWinding

/-! Each strict triangular cell lies in the complement of every
induced primal trace. The exterior component is therefore locally
readable from its incident cells, even at their closed edges and
vertices. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

def strictRegion : PlaneCell → Set Plane
  | lower a b => {z | (a:ℝ) < z.1 ∧ (b:ℝ) < z.2 ∧ z.1+z.2 < (a:ℝ)+b+1}
  | upper a b => {z | z.1 < (a:ℝ)+1 ∧ z.2 < (b:ℝ)+1 ∧ (a:ℝ)+b+1 < z.1+z.2}

def barycenter : PlaneCell → Plane
  | lower a b => (a+1/3,b+1/3)
  | upper a b => (a+2/3,b+2/3)

theorem barycenter_strict (C : PlaneCell) : C.barycenter ∈ C.strictRegion := by
  cases C with
  | lower a b =>
    change (a:ℝ) < (a:ℝ)+1/3 ∧ (b:ℝ) < (b:ℝ)+1/3 ∧
      (a:ℝ)+1/3 + ((b:ℝ)+1/3) < (a:ℝ)+b+1
    exact ⟨by linarith,by linarith,by linarith⟩
  | upper a b =>
    change (a:ℝ)+2/3 < (a:ℝ)+1 ∧ (b:ℝ)+2/3 < (b:ℝ)+1 ∧
      (a:ℝ)+b+1 < (a:ℝ)+2/3 + ((b:ℝ)+2/3)
    exact ⟨by linarith,by linarith,by linarith⟩

theorem strictRegion_subset_region (C : PlaneCell) : strictRegion C ⊆ region C := by
  cases C <;> exact fun _ ⟨h₁,h₂,h₃⟩ => ⟨h₁.le,h₂.le,h₃.le⟩

private theorem not_integer_between {a : ℤ} {r : ℝ} (h₁ : (a:ℝ) < r) (h₂ : r < (a:ℝ)+1) :
    ¬∃ j : ℤ, r = j := by
  rintro ⟨i,rfl⟩
  exact (not_lt_of_ge (by exact_mod_cast (show a+1 ≤ i from Int.add_one_le_iff.mpr (by exact_mod_cast h₁)))) h₂

private theorem strict_no_integer {C : PlaneCell} {z : Plane} (hz : z ∈ C.strictRegion) :
    (¬∃ j : ℤ, z.1 = j) ∧ (¬∃ j : ℤ, z.2 = j) ∧ (¬∃ j : ℤ, z.1+z.2 = j) := by
  cases C with
  | lower a b =>
    obtain ⟨h₁,h₂,h₃⟩ := hz
    exact ⟨not_integer_between h₁ (by linarith),not_integer_between h₂ (by linarith),
      not_integer_between (a := a+b) (by push_cast; linarith) (by push_cast; linarith)⟩
  | upper a b =>
    obtain ⟨h₁,h₂,h₃⟩ := hz
    exact ⟨not_integer_between (by linarith) h₁,not_integer_between (by linarith) h₂,
      not_integer_between (a := a+b+1) (by push_cast; linarith) (by push_cast; linarith)⟩

theorem strictRegion_off_edge {C : PlaneCell} {z : Plane} (hz : z ∈ C.strictRegion)
    {a b : Site} (e : adjacent a b) : z ∉ edgeImage a b := by
  obtain ⟨hx,hy,hs⟩ := strict_no_integer hz
  rintro ⟨t,_,rfl⟩
  rcases e with h|h|h
  · have hh : (b.2:ℝ) = a.2 := by exact_mod_cast h.2
    exact hy ⟨a.2,by simp [edgePoint,hh]⟩
  · have hh : (b.1:ℝ) = a.1 := by exact_mod_cast h.1
    exact hx ⟨a.1,by simp [edgePoint,hh]⟩
  · have hh : (b.1:ℝ)+b.2=(a.1:ℝ)+a.2 := by exact_mod_cast h.1
    refine hs ⟨a.1+a.2,?_⟩
    simp only [edgePoint,Int.cast_add]
    linear_combination t * hh

theorem strictRegion_off_trace (C : PlaneCell) (U : Set Site) :
    C.strictRegion ⊆ (latticeGraphTrace U)ᶜ := by
  intro z hz h
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  exact strictRegion_off_edge hz e.property.2.2 he

def approach (C : PlaneCell) (z : Plane) (t : ℝ) : Plane :=
  (1-t) • z + t • C.barycenter

theorem approach_zero (C : PlaneCell) (z : Plane) : approach C z 0 = z := by simp [approach]
theorem approach_one (C : PlaneCell) (z : Plane) : approach C z 1 = C.barycenter := by simp [approach]

theorem continuous_approach (C : PlaneCell) (z : Plane) : Continuous (approach C z) := by
  unfold approach
  fun_prop

theorem approach_strict {C : PlaneCell} {z : Plane} (hz : z ∈ C.region)
    {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) : approach C z t ∈ C.strictRegion := by
  have hh (u v a : ℝ) (hu : a ≤ u) (hv : a < v) : a < (1-t)*u+t*v := by
    have H := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu)
    have G := mul_pos ht (sub_pos.mpr hv)
    nlinarith
  have gg (u v a : ℝ) (hu : u ≤ a) (hv : v < a) : (1-t)*u+t*v < a := by
    have H := hh (-u) (-v) (-a) (by linarith) (by linarith)
    linarith
  have bc := barycenter_strict C
  cases C with
  | lower a b =>
    obtain ⟨hza,hzb,hzc⟩ := hz
    obtain ⟨hca,hcb,hcc⟩ := bc
    change (a:ℝ) < (1-t)*z.1+t*(barycenter (lower a b)).1 ∧
      (b:ℝ) < (1-t)*z.2+t*(barycenter (lower a b)).2 ∧ _
    refine ⟨hh _ _ _ hza hca,hh _ _ _ hzb hcb,?_⟩
    have H := gg _ _ _ hzc hcc
    change (1-t)*z.1+t*(barycenter (lower a b)).1 +
      ((1-t)*z.2+t*(barycenter (lower a b)).2) < (a:ℝ)+b+1
    linarith
  | upper a b =>
    obtain ⟨hza,hzb,hzc⟩ := hz
    obtain ⟨hca,hcb,hcc⟩ := bc
    change (1-t)*z.1+t*(barycenter (upper a b)).1 < (a:ℝ)+1 ∧
      (1-t)*z.2+t*(barycenter (upper a b)).2 < (b:ℝ)+1 ∧ _
    refine ⟨gg _ _ _ hza hca,gg _ _ _ hzb hcb,?_⟩
    have H := hh _ _ _ hzc hcc
    change (a:ℝ)+b+1 < (1-t)*z.1+t*(barycenter (upper a b)).1 +
      ((1-t)*z.2+t*(barycenter (upper a b)).2)
    linarith

theorem joined_to_barycenter {C : PlaneCell} {z : Plane} {U : Set Site}
    (hz : z ∈ C.region) (hn : z ∉ latticeGraphTrace U) :
    JoinedIn (latticeGraphTrace U)ᶜ z C.barycenter := by
  apply JoinedIn.ofLine (continuous_approach C z).continuousOn (approach_zero C z) (approach_one C z)
  rintro x ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,approach_zero]; exact hn
  · exact strictRegion_off_trace C U (approach_strict hz h ht.2)

def exteriorCell (U : Set Site) (z : Site) (r : ℕ) (C : PlaneCell) : Prop :=
  C.barycenter ∈ latticeOuterFace U z r

theorem exteriorCell_of_region {C : PlaneCell} {p : Plane} {U : Set Site} {z : Site} {r : ℕ}
    (hp : p ∈ C.region) (he : p ∈ latticeOuterFace U z r) : exteriorCell U z r C :=
  he.trans (joined_to_barycenter hp (JoinedIn.target_mem he))

theorem exteriorCell_region_off_trace {C : PlaneCell} {p : Plane} {U : Set Site} {z : Site} {r : ℕ}
    (hp : p ∈ C.region) (hn : p ∉ latticeGraphTrace U) (he : exteriorCell U z r C) :
    p ∈ latticeOuterFace U z r :=
  he.trans (joined_to_barycenter hp hn).symm

theorem exteriorCell_region_subset_closure {C : PlaneCell} {U : Set Site} {z : Site} {r : ℕ}
    (he : exteriorCell U z r C) : C.region ⊆ closure (latticeOuterFace U z r) := by
  intro p hp
  have hm : MapsTo (approach C p) (Ioc 0 1) (latticeOuterFace U z r) := fun t ht =>
    let ht' := approach_strict hp ht.1 ht.2
    exteriorCell_region_off_trace (strictRegion_subset_region C ht') (strictRegion_off_trace C U ht') he
  have hc : (0:ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc (by norm_num)]; norm_num
  have H := hm.closure (continuous_approach C p) hc
  rwa [approach_zero] at H

theorem exterior_closure_iff_incident {p : Plane} {U : Set Site} {z : Site} {r : ℕ} :
    p ∈ closure (latticeOuterFace U z r) ↔ ∃ C : PlaneCell, p ∈ C.region ∧ exteriorCell U z r C := by
  constructor
  · intro hp
    obtain ⟨w,hw,hnear⟩ := mem_closure_iff_frequently.mp hp |>.and_eventually (eventually_incident p) |>.exists
    obtain ⟨C,hC⟩ := exists_region w
    exact ⟨C,hnear C hC,exteriorCell_of_region hC hw⟩
  · rintro ⟨C,hC,h⟩
    exact exteriorCell_region_subset_closure h hC

end PlaneCell

end
end KiwiLean.R404.Triangular
