import KiwiLean.R404.TriangularReservoirStripProbability

/-! A selected peak, fresh box, and far boundary point for each member
of the literal disjoint strip family. No probabilistic input is needed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate

theorem exists_nonpositive_boundary {l : ℕ} (C : AnnularCandidate 0 l) :
    ∃ b ∈ C.boundary, b.2 ≤ 0 := by
  by_contra! h
  let B : Set Site := ({0} : Set ℤ) ×ˢ Set.Icc (-(l:ℤ)-1) 0
  have hw : Walk B 0 (0,-(l:ℤ)-1) :=
    walk_integer_column (l := -(l:ℤ)-1) (u := 0) (a := 0) (b := 0) (d := -(l:ℤ)-1)
      (T := ({0} : Set ℤ)) (by simp) (by constructor <;> omega) (by constructor <;> omega)
  have he : Disjoint B C.boundary := Set.disjoint_left.mpr
    (fun z hz hc => not_lt_of_ge hz.2.2 (h _ hc))
  have hi := C.val.inside_of_walk_disjoint_vertices (C.val.center_mem_inside C.property.1.1) hw he
  have hbox := C.inside_subset_box hi
  rw [boxAround_eq_prod] at hbox
  have hh : -(l:ℤ) ≤ -(l:ℤ)-1 := by simpa only [Prod.snd_zero,zero_sub] using hbox.2.1
  omega

theorem reservoirStripCenter_central {l t : ℕ} (ht : 0 < t) (h : 1200*t ≤ l)
    (j : Fin (reservoirStripCount l t)) :
    |reservoirStripCenter j| + 2*(t:ℤ) ≤ ((l/4:ℕ):ℤ) := by
  have h1 : (600*t) * j.val ≤ l :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt j.isLt)).trans (Nat.mul_div_le _ _)
  have h2 : (600:ℤ)*(t:ℤ)*(j.val:ℤ) ≤ (l:ℤ) := by exact_mod_cast h1
  have ht' : 0 ≤ (t:ℤ) := by positivity
  have h3 : (1200:ℤ)*(t:ℤ) ≤ l := by exact_mod_cast h
  have hj : 0 ≤ (j.val:ℤ) := by positivity
  have h4 : 0 ≤ reservoirStripCenter j := by unfold reservoirStripCenter; positivity
  rw [abs_of_nonneg h4]
  unfold reservoirStripCenter
  have hcast : ((l/4:ℕ):ℤ) = (l:ℤ)/4 := by omega
  rw [hcast]
  have H : 4*(60*(t:ℤ)*(j.val:ℤ) + 2*(t:ℤ)) ≤ (l:ℤ) := by
    nlinarith only [h2,h3,ht',mul_nonneg ht' hj]
  omega

structure ChosenReservoirStrip {l t : ℕ} (C : AnnularCandidate 0 l)
    (j : Fin (reservoirStripCount l t)) where
  peak : Site
  center : Site
  onBoundary : peak ∈ C.boundary
  peakInColumn : |peak.1-reservoirStripCenter j| ≤ 2*(t:ℤ)
  centerClose : latticeDist peak center ≤ 5*t
  farPoint : ∃ a ∈ C.boundary, a ∉ boxAround peak (11*t)
  boxFresh : boxAround center t ⊆ C.val.wiredStripCore 0 t (reservoirStripCenter j)

theorem exists_chosenReservoirStrip {l t : ℕ} (C : AnnularCandidate 0 l)
    (ht : 0 < t) (h : 1200*t ≤ l) (j : Fin (reservoirStripCount l t)) :
    Nonempty (ChosenReservoirStrip C j) := by
  have hl : 20 ≤ l := by omega
  have hwide : 8*t ≤ l/2 := by omega
  let c := reservoirStripCenter j
  obtain ⟨b,hb,hbCol,hY,_,hFresh⟩ :=
    C.exists_lowest_central_strip_peak hl ht hwide c (reservoirStripCenter_central ht h j)
  let z : Site := (c,b.2-3*(t:ℤ))
  refine ⟨⟨b,z,hb,hbCol,?_,?_,?_⟩⟩
  · have H : (z.1-b.1).natAbs ≤ 2*t := by
      have hh := hbCol
      rw [← Int.natCast_natAbs] at hh
      change ((b.1-c).natAbs:ℤ) ≤ _ at hh
      have h' : (b.1-c).natAbs ≤ 2*t := by exact_mod_cast hh
      change (c-b.1).natAbs ≤ _
      rwa [show c-b.1 = -(b.1-c) by ring,Int.natAbs_neg]
    have H' : (z.2-b.2).natAbs ≤ 3*t := by
      change (b.2-3*(t:ℤ)-b.2).natAbs ≤ _
      rw [show b.2-3*(t:ℤ)-b.2 = -(3*(t:ℤ)) by ring,Int.natAbs_neg,
        Int.natAbs_mul,Int.natAbs_natCast]
      rfl
    change max (z.1-b.1).natAbs (z.2-b.2).natAbs ≤ _
    exact max_le (H.trans (by omega)) (H'.trans (by omega))
  · obtain ⟨a,ha,hYa⟩ := C.exists_nonpositive_boundary
    refine ⟨a,ha,?_⟩
    rw [boxAround_eq_prod]
    intro H
    have H₂ := H.2.1
    omega
  · intro x hx
    refine ⟨hFresh hx,?_⟩
    rw [boxAround_eq_prod] at hx
    change |x.1-c| ≤ 20*(t:ℤ)
    have h₁ : c-(t:ℤ) ≤ x.1 := hx.1.1
    have h₂ : x.1 ≤ c+(t:ℤ) := hx.1.2
    exact abs_le.mpr ⟨by omega,by omega⟩

#print axioms exists_chosenReservoirStrip
end AnnularCandidate
end KiwiLean.R404.Triangular
