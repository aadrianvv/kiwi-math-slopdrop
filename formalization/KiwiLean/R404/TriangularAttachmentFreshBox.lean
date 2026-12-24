import KiwiLean.R404.TriangularAttachmentCrossing
import KiwiLean.R404.TriangularPlanarEdges

/-! R404: FISHER §2's placement of a fresh grid box above a
deterministic crossing. A highest vertex in the wider column strip
gives a center on the 3t grid and an actual upward ray avoiding all
crossing edges, not just its vertices. No RSW success probability is
assumed or proved in this deterministic file. -/

noncomputable section

open Set Relation
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

theorem Walk.visits_coordinate {U : Set Site} {x y : Site} (h : Walk U x y) {a : ℤ}
    (hx : x.1 ≤ a) (hy : a ≤ y.1) : ∃ z ∈ U, z.1 = a := by
  by_cases hya : y.1 = a
  · exact ⟨y,h.target_mem,hya⟩
  · obtain ⟨u,_,hu,_,hw⟩ := h.crosses_coordinate_slab (b := a+1) (by omega) hx (by omega)
    exact ⟨u,hw.1.1,hu⟩

/-- A finite crossing has a peak in the wide strip centered at any
column it passes, even if it is not monotone in that coordinate. -/
theorem exists_strip_peak {n : ℕ} (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    {column : ℤ} (hleft : (u 0).1 ≤ column) (hright : column ≤ (u (Fin.last n)).1)
    (t : ℕ) :
    ∃ a ∈ Set.range u, |a.1-column| ≤ 2*(t : ℤ) ∧
      ∀ v ∈ Set.range u, |v.1-column| ≤ 2*(t : ℤ) → v.2 ≤ a.2 := by
  have hw := Walk.of_path u hu (U := Set.range u) (fun i => ⟨i,rfl⟩)
  obtain ⟨x,⟨j,rfl⟩,hj⟩ := hw.visits_coordinate hleft hright
  let F := Finset.univ.filter fun i : Fin (n+1) => |(u i).1-column| ≤ 2*(t : ℤ)
  have hF : F.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hj]⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image F (fun i => (u i).2) hF
  refine ⟨u k,⟨k,rfl⟩,(Finset.mem_filter.mp hk).2,?_⟩
  rintro v ⟨i,rfl⟩ hv
  exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

def aboveGridIndex (t : ℕ) (y : ℤ) : ℤ :=
  (y+2*(t : ℤ)-1)/(3*(t : ℤ))+1

theorem aboveGridIndex_bounds {t : ℕ} (ht : 0 < t) (y : ℤ) :
    y+2*(t : ℤ) ≤ (3*(t : ℤ))*aboveGridIndex t y ∧
      (3*(t : ℤ))*aboveGridIndex t y < y+5*(t : ℤ) := by
  let a := y+2*(t : ℤ)-1
  let d := 3*(t : ℤ)
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < 3*t by omega)
  have hrem₁ := Int.emod_nonneg a hd.ne'
  have hrem₂ := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  change y+2*(t : ℤ) ≤ d*(a/d+1) ∧ d*(a/d+1) < y+5*(t : ℤ)
  rw [mul_add,mul_one]
  dsimp only [a,d] at he hrem₁ hrem₂ ⊢
  omega

theorem adjacent_abs_first_sub_le_one {a b : Site} (h : adjacent a b) :
    |b.1-a.1| ≤ 1 := by
  have hu := adjacent_first_le h
  have hv := adjacent_first_le (adjacent_symm h)
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem edgePoint_first_near_endpoints {a b : Site} (h : adjacent a b)
    {qf : ℝ} (hqf : qf ∈ Icc (0 : ℝ) 1) :
    |(edgePoint a b qf).1-(a.1 : ℝ)| ≤ 1 ∧ |(edgePoint a b qf).1-(b.1 : ℝ)| ≤ 1 := by
  have h₀ : |(b.1 : ℝ)-a.1| ≤ 1 := by exact_mod_cast adjacent_abs_first_sub_le_one h
  have h₁ : |(a.1 : ℝ)-b.1| ≤ 1 := by simpa only [abs_sub_comm] using h₀
  have he₁ : (edgePoint a b qf).1-(a.1 : ℝ) = qf * ((b.1 : ℝ)-a.1) := by
    simp only [edgePoint]
    ring
  have he₂ : (edgePoint a b qf).1-(b.1 : ℝ) = (1-qf) * ((a.1 : ℝ)-b.1) := by
    simp only [edgePoint]
    ring
  rw [he₁,he₂,abs_mul,abs_mul,abs_of_nonneg hqf.1,abs_of_nonneg (sub_nonneg.mpr hqf.2)]
  exact ⟨(mul_le_mul_of_nonneg_left h₀ hqf.1).trans (by simpa using hqf.2),
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hqf.2)).trans (by simpa using hqf.1)⟩

def finitePathTrace {n : ℕ} (u : Fin (n+1) → Site) : Set Plane :=
  ⋃ i : Fin n, edgeImage (u i.castSucc) (u i.succ)

/-- Every trace point in the narrow box columns is no higher than the
peak in the wider vertex strip. Thus an upward ray from the selected
box never meets even the interior of a triangular edge of the crossing. -/
theorem trace_height_le_strip_peak {n : ℕ} (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    {t : ℕ} (ht : 0 < t) (column height : ℤ)
    (hpeak : ∀ v ∈ Set.range u, |v.1-column| ≤ 2*(t : ℤ) → v.2 ≤ height)
    {P : Plane} (hP : P ∈ finitePathTrace u) (hcol : |P.1-(column : ℝ)| ≤ t) :
    P.2 ≤ (height : ℝ) := by
  obtain ⟨i,qf,hqf,rfl⟩ := mem_iUnion.mp hP
  let a := u i.castSucc
  let b := u i.succ
  have hnear := edgePoint_first_near_endpoints (hu i) hqf
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hstrip (x : Site) (hx : |(edgePoint a b qf).1-(x.1 : ℝ)| ≤ 1) :
      |x.1-column| ≤ 2*(t : ℤ) := by
    have hh : |(x.1 : ℝ)-column| ≤ 2*(t : ℝ) := by
      calc
        _ = |((x.1 : ℝ)-(edgePoint a b qf).1)+((edgePoint a b qf).1-column)| := by
          congr 1
          ring
        _ ≤ |(x.1 : ℝ)-(edgePoint a b qf).1| + |(edgePoint a b qf).1-column| := abs_add_le _ _
        _ ≤ 1+(t : ℝ) := add_le_add (by simpa only [abs_sub_comm] using hx) hcol
        _ ≤ _ := by linarith
    exact_mod_cast hh
  have hpa : a.2 ≤ height := hpeak a ⟨i.castSucc,rfl⟩ (hstrip a hnear.1)
  have hpb : b.2 ≤ height := hpeak b ⟨i.succ,rfl⟩ (hstrip b hnear.2)
  change (edgePoint a b qf).2 ≤ height
  calc
    _ = (1-qf)*(a.2 : ℝ)+qf*(b.2 : ℝ) := by simp only [edgePoint]; ring
    _ ≤ (1-qf)*(height : ℝ)+qf*(height : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hpa) (sub_nonneg.mpr hqf.2))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hpb) hqf.1)
    _ = _ := by ring

/-- Pick the genuine FISHER grid box above a deterministic rectangle
crossing. The generous integer scale condition leaves all offsets in
the annular grid and is harmless in the many-box regime. -/
theorem exists_grid_box_above_crossing {s t n : ℕ} (ht : 0 < t) (hst : 12*t ≤ s)
    (u : Fin (n+1) → Site) (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    (hQ : ∀ i, u i ∈ attachmentRectangle s)
    (hL : (u 0).1 = (s : ℤ)) (hR : (u (Fin.last n)).1 = 2*(s : ℤ))
    (columnIndex : ℤ)
    (hcol₁ : (s : ℤ) ≤ (3*(t : ℤ))*columnIndex)
    (hcol₂ : (3*(t : ℤ))*columnIndex ≤ 2*(s : ℤ)) :
    ∃ (a : Site) (j : Site), a ∈ Set.range u ∧ j.1 = columnIndex ∧ GridEligible (4*s) t j ∧
      (∀ P : Plane, |P.1-((gridCenter t j).1 : ℝ)| ≤ t →
        ((gridCenter t j).2 : ℝ)-t ≤ P.2 → P ∉ finitePathTrace u) := by
  let col := (3*(t : ℤ))*columnIndex
  obtain ⟨a,ha,_,hpeak⟩ := exists_strip_peak u hu (column := col) (hL.symm ▸ hcol₁) (hR.symm ▸ hcol₂) t
  let j : Site := (columnIndex,aboveGridIndex t a.2)
  have haQ : a ∈ attachmentRectangle s := by obtain ⟨i,rfl⟩ := ha; exact hQ i
  have hp := aboveGridIndex_bounds ht a.2
  have hj₁ : (gridCenter t j).1 = col := rfl
  have hjlo : a.2+2*(t : ℤ) ≤ (gridCenter t j).2 := hp.1
  have hjhi : (gridCenter t j).2 < a.2+5*(t : ℤ) := hp.2
  refine ⟨a,j,ha,rfl,?_,?_⟩
  · intro x hx
    rw [boxAround_eq_prod] at hx
    have hxh : (gridCenter t j).1-(t : ℤ) ≤ x.1 ∧ x.1 ≤ (gridCenter t j).1+t := hx.1
    have hxv : (gridCenter t j).2-(t : ℤ) ≤ x.2 ∧ x.2 ≤ (gridCenter t j).2+t := hx.2
    have hav : -(3*(s : ℤ)) ≤ a.2 ∧ a.2 ≤ 3*(s : ℤ) := haQ.2
    have hx₀ : (s : ℤ)-t ≤ x.1 := by unfold col at hj₁; omega
    have hxu : x.1 ≤ 2*(s : ℤ)+t := by unfold col at hj₁; omega
    have hxv₀ : -(3*(s : ℤ)) ≤ x.2 := by omega
    have hxvu : x.2 ≤ 3*(s : ℤ)+6*(t : ℤ) := by omega
    change 4*s ≤ 8*max x.1.natAbs x.2.natAbs ∧ 8*max x.1.natAbs x.2.natAbs ≤ 7*(4*s)
    omega
  · intro P hP₁ hP₂ hP
    rw [hj₁] at hP₁
    have hle := trace_height_le_strip_peak u hu ht col a.2 hpeak hP hP₁
    have hY : (a.2 : ℝ)+2*(t : ℝ) ≤ (gridCenter t j).2 := by exact_mod_cast hjlo
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    linarith

#print axioms exists_strip_peak
#print axioms trace_height_le_strip_peak
#print axioms exists_grid_box_above_crossing

end KiwiLean.R404.Triangular
