import KiwiLean.R404.TriangularReservoirStripHeight

/-! A literal lowest positive boundary point for each central strip of an
arbitrary prescribed annular circuit. The small box below the peak is
entirely fresh interior, including for nonconvex circuits. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate

theorem exists_column_positive_vertex {l : ℕ} (C : AnnularCandidate 0 l) (hl : 20 ≤ l)
    (col : ℤ) (hc : |col| ≤ ((l/4:ℕ):ℤ)) :
    ∃ b ∈ C.boundary, b.1 = col ∧ 0 < b.2 := by
  have h0 : (col,0) ∈ C.inside := by
    apply C.inner_box_inside hl
    rw [boxAround_eq_prod]
    have hi : 0 ≤ ((l/4:ℕ):ℤ) := by positivity
    simpa only [Set.mem_prod,Set.mem_Icc,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] using
      (show (-((l/4:ℕ):ℤ) ≤ col ∧ col ≤ ((l/4:ℕ):ℤ)) ∧
        (-((l/4:ℕ):ℤ) ≤ 0 ∧ 0 ≤ ((l/4:ℕ):ℤ)) from
        ⟨abs_le.mp hc,neg_nonpos.mpr hi,hi⟩)
  by_contra! h
  have hNo (y : ℤ) : 0 < y → y < (l:ℤ)+2 → (col,y) ∉ C.boundary :=
    fun hy _ hmem => not_lt_of_ge (h _ hmem rfl) hy
  have hInside := C.val.vertical_inside_below_first 0 col h0 hNo ((l:ℤ)+1)
    (by positivity) (by linarith)
  have hout := C.inside_subset_box hInside
  rw [boxAround_eq_prod] at hout
  have hh : (l:ℤ)+1 ≤ (l:ℤ) := by simpa only [Prod.snd_zero,zero_add] using hout.2.2
  omega

theorem exists_lowest_central_strip_peak {l t : ℕ} (C : AnnularCandidate 0 l)
    (hl : 20 ≤ l) (ht : 0 < t) (hwide : 8*t ≤ l/2)
    (col : ℤ) (hc : |col| + 2*(t:ℤ) ≤ ((l/4:ℕ):ℤ)) :
    ∃ b ∈ C.boundary, |b.1-col| ≤ 2*(t:ℤ) ∧ ((l/2:ℕ):ℤ) ≤ b.2 ∧
      (∀ x y : ℤ, |x-col| ≤ 2*(t:ℤ) → 0 < y → y < b.2 → (x,y) ∉ C.boundary) ∧
      boxAround (col,b.2-3*(t:ℤ)) t ⊆ C.inside := by
  classical
  have hc' : |col| ≤ ((l/4:ℕ):ℤ) := by linarith [show 0 ≤ (t:ℤ) by positivity]
  obtain ⟨b₀,hb₀,hbc,hBy⟩ := C.exists_column_positive_vertex hl col hc'
  let T : Finset Site := ((finite_boxAround 0 l).toFinset).filter
    (fun b => b ∈ C.boundary ∧ |b.1-col| ≤ 2*(t:ℤ) ∧ 0 < b.2)
  have hT (b : Site) : b ∈ T ↔ b ∈ C.boundary ∧ |b.1-col| ≤ 2*(t:ℤ) ∧ 0 < b.2 := by
    unfold T
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro h
      exact ⟨by simpa using C.boundary_subset_box h.1,h⟩
  have hT₀ : b₀ ∈ T := (hT b₀).2 ⟨hb₀,by simp [hbc],hBy⟩
  obtain ⟨b,hb,hMin⟩ := Finset.exists_min_image T Prod.snd ⟨b₀,hT₀⟩
  obtain ⟨hbC,hbx,hby⟩ := (hT b).1 hb
  have hBounds₁ (x : ℤ) (hx : |x-col| ≤ 2*(t:ℤ)) : |x| ≤ ((l/4:ℕ):ℤ) := by
    calc
      _ = |(x-col)+col| := by rw [sub_add_cancel]
      _ ≤ |x-col| + |col| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hY : ((l/2:ℕ):ℤ) ≤ b.2 := by
    have hu : l/2 ≤ latticeDist 0 b := C.boundary_lower hbC
    rw [latticeDist,sub_zero] at hu
    change l/2 ≤ max b.1.natAbs b.2.natAbs at hu
    have hbXL : b.1.natAbs ≤ l/4 := by
      have H := hBounds₁ b.1 hbx
      rw [← Int.natCast_natAbs] at H
      exact_mod_cast H
    have hu₂ : l/2 ≤ b.2.natAbs := by omega
    have H : ((l/2:ℕ):ℤ) ≤ (b.2.natAbs:ℤ) := by exact_mod_cast hu₂
    simpa only [Int.natCast_natAbs,abs_of_pos hby] using H
  have hMin' (x y : ℤ) (hx : |x-col| ≤ 2*(t:ℤ)) (hy : 0 < y) (hrt : y < b.2) :
      (x,y) ∉ C.boundary := fun hmem => not_lt_of_ge (hMin _ ((hT _).2 ⟨hmem,hx,hy⟩)) hrt
  have hAxis (x : ℤ) (hx : |x-col| ≤ 2*(t:ℤ)) : (x,0) ∈ C.inside := by
    apply C.inner_box_inside hl
    rw [boxAround_eq_prod]
    have hi : 0 ≤ ((l/4:ℕ):ℤ) := by positivity
    simpa only [Set.mem_prod,Set.mem_Icc,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] using
      (show (-((l/4:ℕ):ℤ) ≤ x ∧ x ≤ ((l/4:ℕ):ℤ)) ∧
        (-((l/4:ℕ):ℤ) ≤ 0 ∧ 0 ≤ ((l/4:ℕ):ℤ)) from
        ⟨abs_le.mp (hBounds₁ x hx),neg_nonpos.mpr hi,hi⟩)
  exact ⟨b,hbC,hbx,hY,hMin',C.val.inside_box_under_column_minimum 0 col b.2
    (by omega) ht hAxis hMin'⟩

#print axioms exists_lowest_central_strip_peak
end AnnularCandidate
end KiwiLean.R404.Triangular
