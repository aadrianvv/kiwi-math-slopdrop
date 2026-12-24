import KiwiLean.R404.TriangularAttachmentFreshBox

/-! R404: quantitative deterministic strip allocation in FISHER §2.
For R=4s and s≥480t, pick Ω(R/t) 3t-grid columns in the middle half of
the crossing rectangle, with disjoint width-40t strips, and a genuine
box above the crossing in each strip. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404.Triangular

def stripColumn (t : ℕ) (index : ℤ) : ℤ := (3*(t : ℤ))*index

def wideStrip (t : ℕ) (column : ℤ) : Set Site :=
  {x | |x.1-column| ≤ 20*(t : ℤ)}

structure StripColumns (s t : ℕ) where
  size : ℕ
  index : Fin size → ℤ
  lower_count : s ≤ size*(480*t)
  middle : ∀ i, 5*(s : ℤ) ≤ 4*stripColumn t (index i) ∧ 4*stripColumn t (index i) ≤ 7*(s : ℤ)
  spacing : ∀ ⦃i j⦄, i ≠ j →
    60*(t : ℤ) ≤ |stripColumn t (index i) - stripColumn t (index j)|

/-- Count floor(s/(240t)) columns spaced 60t apart. The first is the
first 60t-grid position strictly after the start of the middle half. -/
def spacedStripColumns {s t : ℕ} (ht : 0 < t) (hlarge : 480*t ≤ s) : StripColumns s t := by
  let D := 60*t
  let P := 4*D
  let m := s/P
  let q := (5*s)/P
  let c := D*(q+1)
  let ind (i : Fin m) : ℤ := 20*((q : ℤ)+1+(i.val : ℤ))
  have hD : 0 < D := by unfold D; omega
  have hP : 0 < P := by unfold P; omega
  have hlarge' : 2*P ≤ s := by unfold P D; omega
  have hdiv : s < m*P+P := Nat.lt_div_mul_add hP
  have hm : 1 ≤ m := by
    by_contra hn
    have hz : m = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz,zero_mul,zero_add] at hdiv
    omega
  have hnc : s ≤ m*(480*t) := by
    have h := Nat.mul_le_mul_right P (show m+1 ≤ 2*m by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have he : 2*m*P = m*(480*t) := by unfold P D; ring
    exact hdiv.le.trans (h.trans_eq he)
  have hc : 4*c = q*P+P := by unfold c P; ring
  have hcL : 5*s < 4*c := hc.symm ▸ (Nat.lt_div_mul_add hP)
  have hcU : 4*c ≤ 5*s+P := by
    rw [hc]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hx (i : Fin m) : stripColumn t (ind i) = ((c+D*i.val : ℕ) : ℤ) := by
    unfold ind stripColumn c D
    push_cast
    ring
  refine ⟨m,ind,hnc,?_,?_⟩
  · intro i
    have hi : P*i.val ≤ s := (Nat.mul_le_mul_left P i.isLt.le).trans
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self s P)
    have he : 4*(c+D*i.val) = 4*c+P*i.val := by unfold P; ring
    rw [hx]
    constructor
    · exact_mod_cast (show 5*s ≤ 4*(c+D*i.val) by rw [he]; omega)
    · exact_mod_cast (show 4*(c+D*i.val) ≤ 7*s by rw [he]; omega)
  · intro i j hij
    rw [hx,hx]
    have he : ((c+D*i.val : ℕ) : ℤ)-((c+D*j.val : ℕ) : ℤ) =
        (D : ℤ)*((i.val : ℤ)-j.val) := by push_cast; ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D : ℤ))]
    have hne : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
      intro h
      exact hij (Fin.ext (by omega))
    have hpos : (1 : ℤ) ≤ |(i.val : ℤ)-(j.val : ℤ)| := by
      have hh := abs_pos.mpr hne
      omega
    have h := mul_le_mul_of_nonneg_left hpos (by positivity : 0 ≤ (D : ℤ))
    norm_num [D] at h ⊢
    exact h

theorem wideStrip_disjoint {t : ℕ} (ht : 0 < t) {c c' : ℤ}
    (h : 60*(t : ℤ) ≤ |c-c'|) : Disjoint (wideStrip t c) (wideStrip t c') := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have he : |c-c'| ≤ |x.1-c|+|x.1-c'| := by
    calc
      _ = |(c-x.1)+(x.1-c')| := by congr 1; ring
      _ ≤ |c-x.1|+|x.1-c'| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm c x.1]
  change |x.1-c| ≤ 20*(t : ℤ) at hx
  change |x.1-c'| ≤ 20*(t : ℤ) at hx'
  omega

theorem StripColumns.pairwise_wideStrip {s t : ℕ} (C : StripColumns s t) (ht : 0 < t) :
    Pairwise (fun i j => Disjoint (wideStrip t (stripColumn t (C.index i)))
      (wideStrip t (stripColumn t (C.index j)))) :=
  fun _ _ h => wideStrip_disjoint ht (C.spacing h)

/-- The chosen wide strips do not reach the crossing rectangle sides
and are entirely outside the small inner radius R/10. -/
theorem wideStrip_between_sides_and_outside_inner {s t : ℕ} {column : ℤ}
    (ht : 0 < t) (hlarge : 480*t ≤ s)
    (h₁ : 5*(s : ℤ) ≤ 4*column) (h₂ : 4*column ≤ 7*(s : ℤ))
    {x : Site} (hx : x ∈ wideStrip t column) :
    (s : ℤ) < x.1 ∧ x.1 < 2*(s : ℤ) ∧ 4*s < 10*siteRadius x := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp (show |x.1-column| ≤ 20*(t : ℤ) from hx)
  change _ ∧ _ ∧ 4*s < 10*max x.1.natAbs x.2.natAbs
  omega

/-- From a deterministic left-right crossing, obtain the many distinct
literal grid boxes with upward rays in pairwise disjoint fresh strips.
The RSW attachment tests will be imposed in those strips separately. -/
theorem exists_many_fresh_grid_boxes {s t n : ℕ} (ht : 0 < t) (hlarge : 480*t ≤ s)
    (u : Fin (n+1) → Site) (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    (hQ : ∀ i, u i ∈ attachmentRectangle s)
    (hL : (u 0).1 = (s : ℤ)) (hR : (u (Fin.last n)).1 = 2*(s : ℤ)) :
    ∃ (C : StripColumns s t) (box : Fin C.size → GridBox (4*s) t), Injective box ∧
      ∀ i, (box i).val.1 = C.index i ∧
        ∀ P : Plane, |P.1-((gridCenter t (box i).val).1 : ℝ)| ≤ t →
          ((gridCenter t (box i).val).2 : ℝ)-t ≤ P.2 → P ∉ finitePathTrace u := by
  let C := spacedStripColumns ht hlarge
  have hboxes (i : Fin C.size) := exists_grid_box_above_crossing ht
    (by omega : 12*t ≤ s) u hu hQ hL hR (C.index i)
    (by have h := (C.middle i).1; unfold stripColumn at h; omega)
    (by have h := (C.middle i).2; unfold stripColumn at h; omega)
  choose a j ha hj helig hfresh using hboxes
  let box (i : Fin C.size) : GridBox (4*s) t := ⟨j i,helig i⟩
  refine ⟨C,box,?_,fun i => ⟨hj i,hfresh i⟩⟩
  intro i l he
  by_contra hn
  have hh := C.spacing hn
  have he' : (j i).1 = (j l).1 := congrArg (fun x : GridBox (4*s) t => x.val.1) he
  rw [hj i,hj l] at he'
  rw [he',sub_self,abs_zero] at hh
  omega

#print axioms spacedStripColumns
#print axioms exists_many_fresh_grid_boxes

end KiwiLean.R404.Triangular
