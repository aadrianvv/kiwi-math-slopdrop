import KiwiLean.R404.TriangularContourNesting
import KiwiLean.R404.TriangularArmTranslation

/-! R404: two distinct edges incident to a common vertex have no
second point of intersection. Two lattice contours that share at
most one site therefore share at most that single point of the
actual plane traces. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem adjacent_ne {x y : Site} (h : adjacent x y) : x ≠ y := by
  intro he
  subst y
  simp [adjacent] at h

theorem adjacent_latticeDist_eq_one {x y : Site} (h : adjacent x y) : latticeDist x y = 1 := by
  have h₁ := adjacent_latticeDist_le_one h
  have h₂ := latticeDist_pos_of_ne (adjacent_ne h)
  omega

theorem adjacent_real_coord_max_eq_one {x y : Site} (h : adjacent x y) :
    max |(y.1 : ℝ)-x.1| |(y.2 : ℝ)-x.2| = 1 := by
  rw [← Int.cast_sub,← Int.cast_sub,← Int.cast_abs,← Int.cast_abs,
    ← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast (adjacent_latticeDist_eq_one h)

theorem edgePoint_injective {x y : Site} (h : x ≠ y) : Injective (edgePoint x y) := by
  intro t s he
  by_cases hx : x.1 = y.1
  · have hy : x.2 ≠ y.2 := fun hh => h (Prod.ext hx hh)
    have hne : (y.2 : ℝ)-x.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
    have hh := congrArg Prod.snd he
    change (x.2 : ℝ)+t*((y.2 : ℝ)-x.2) = (x.2 : ℝ)+s*((y.2 : ℝ)-x.2) at hh
    exact mul_right_cancel₀ hne (add_left_cancel hh)
  · have hne : (y.1 : ℝ)-x.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hx))
    have hh := congrArg Prod.fst he
    change (x.1 : ℝ)+t*((y.1 : ℝ)-x.1) = (x.1 : ℝ)+s*((y.1 : ℝ)-x.1) at hh
    exact mul_right_cancel₀ hne (add_left_cancel hh)

theorem edgePoint_zero (a b : Site) : edgePoint a b 0 = sitePoint a := by
  apply Prod.ext <;> simp [edgePoint,sitePoint]

theorem edgePoint_one (a b : Site) : edgePoint a b 1 = sitePoint b := by
  apply Prod.ext <;> simp [edgePoint,sitePoint]

theorem edgePoint_max_displacement {x y : Site} (h : adjacent x y) {t : ℝ} (ht : 0 ≤ t) :
    max |(edgePoint x y t).1 - (x.1 : ℝ)| |(edgePoint x y t).2 - (x.2 : ℝ)| = t := by
  have h₁ : (edgePoint x y t).1 - (x.1 : ℝ) = t*((y.1 : ℝ)-x.1) := by simp only [edgePoint]; ring
  have h₂ : (edgePoint x y t).2 - (x.2 : ℝ) = t*((y.2 : ℝ)-x.2) := by simp only [edgePoint]; ring
  rw [h₁,h₂,abs_mul,abs_mul,abs_of_nonneg ht,
    ← mul_max_of_nonneg _ _ ht,adjacent_real_coord_max_eq_one h,mul_one]

theorem edgeImage_common_source_inter_subset {x a b : Site}
    (ha : adjacent x a) (hb : adjacent x b) (h : a ≠ b) :
    edgeImage x a ∩ edgeImage x b ⊆ {sitePoint x} := by
  rintro z ⟨⟨t,ht,htz⟩,⟨s,hs,hsz⟩⟩
  have hh := htz.symm.trans hsz
  have he : t = s := by
    have H := congrArg (fun z : Plane => max |z.1-(x.1 : ℝ)| |z.2-(x.2 : ℝ)|) hh
    simpa only [edgePoint_max_displacement ha ht.1,edgePoint_max_displacement hb hs.1] using H
  subst s
  by_cases ht₀ : t = 0
  · exact htz.trans (ht₀ ▸ edgePoint_zero x a)
  · have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change (x.1 : ℝ)+t*((a.1 : ℝ)-x.1) = (x.1 : ℝ)+t*((b.1 : ℝ)-x.1) at h₁
    change (x.2 : ℝ)+t*((a.2 : ℝ)-x.2) = (x.2 : ℝ)+t*((b.2 : ℝ)-x.2) at h₂
    have h₁' : (a.1 : ℝ)-x.1 = (b.1 : ℝ)-x.1 := mul_left_cancel₀ ht₀ (add_left_cancel h₁)
    have h₂' : (a.2 : ℝ)-x.2 = (b.2 : ℝ)-x.2 := mul_left_cancel₀ ht₀ (add_left_cancel h₂)
    have ha₁ : (a.1 : ℝ) = b.1 := by linarith
    have ha₂ : (a.2 : ℝ) = b.2 := by linarith
    exact (h (Prod.ext (by exact_mod_cast ha₁) (by exact_mod_cast ha₂))).elim

theorem edgeImage_with_common_source {x y q : Site} (h : adjacent x y)
    (hq : q ∈ ({x,y} : Set Site)) :
    ∃ b ∈ ({x,y} : Set Site), q ≠ b ∧ adjacent q b ∧ edgeImage x y = edgeImage q b := by
  simp only [mem_insert_iff,mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · exact ⟨y,by simp,adjacent_ne h,h,rfl⟩
  · exact ⟨x,by simp,(adjacent_ne h).symm,adjacent_symm h,edgeImage_symm _ _⟩

theorem LatticeCycle.trace_inter_subset_singleton {C D : LatticeCycle} (q : Site)
    (hq : C.vertices ∩ D.vertices ⊆ {q}) :
    C.trace ∩ D.trace ⊆ {sitePoint q} := by
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  obtain ⟨b,hb⟩ := mem_iUnion.mp hz'
  have haA := C.adjacent_of_mem_edges a.property
  have hbB := D.adjacent_of_mem_edges b.property
  obtain ⟨v,hva,hvb⟩ := adjacent_edge_images_nonempty_implies_common_site haA hbB ⟨z,ha,hb⟩
  have hmemC : ({a.val.1,a.val.2} : Set Site) ⊆ C.vertices := by
    obtain ⟨h₁,h₂⟩ := C.edge_endpoints_mem_vertices a.property
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  have hmemD : ({b.val.1,b.val.2} : Set Site) ⊆ D.vertices := by
    obtain ⟨h₁,h₂⟩ := D.edge_endpoints_mem_vertices b.property
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  have hv : v = q := hq ⟨hmemC hva,hmemD hvb⟩
  subst v
  obtain ⟨x,hx,hxq,hxa,hea⟩ := edgeImage_with_common_source haA hva
  obtain ⟨y,hy,_,hyb,heb⟩ := edgeImage_with_common_source hbB hvb
  have hxy : x ≠ y := by
    intro hh
    exact hxq (show x = q from hq ⟨hmemC hx,hmemD (hh.symm ▸ hy)⟩).symm
  rw [hea] at ha
  rw [heb] at hb
  exact edgeImage_common_source_inter_subset hxa hyb hxy ⟨ha,hb⟩

#print axioms LatticeCycle.trace_inter_subset_singleton

end KiwiLean.R404.Triangular
