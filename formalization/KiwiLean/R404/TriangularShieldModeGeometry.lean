import KiwiLean.R404.TriangularCanonicalGoodRecords
import KiwiLean.R404.TriangularBoundedReservoirSelection
import KiwiLean.R404.TriangularAttachmentReplacement
import KiwiLean.R404.TriangularContourBoxes
import KiwiLean.R404.TriangularArmIndependence

/-! R404 §8, geometry and stable modes of the k literal separated
reservoir boxes. This is separate from the open-joining and the
closed-shield confinement statements. -/

noncomputable section

open Set Finset Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def ShieldMode (k l : ℕ) := ∀ j : Fin k, AnnularCandidate (shieldCenter l ((j.val:ℤ)+1)) l

instance (k l : ℕ) : Fintype (ShieldMode k l) := by
  unfold ShieldMode
  infer_instance

abbrev shieldReservoirBox {k : ℕ} (l : ℕ) (j : Fin k) : Set Site :=
  boxAround (shieldCenter l ((j.val:ℤ)+1)) l

theorem shieldCenters_dist (l : ℕ) (i j : ℤ) :
    latticeDist (shieldCenter l i) (shieldCenter l j) = 8*(j-i).natAbs*l := by
  change max (8*j*(l:ℤ)-8*i*(l:ℤ)).natAbs (0-0:ℤ).natAbs = _
  rw [show 8*j*(l:ℤ)-8*i*(l:ℤ) = 8*(j-i)*(l:ℤ) by ring]
  simp [Int.natAbs_mul]

theorem shieldReservoirBox_pairwise {k l : ℕ} (hl : 0 < l) :
    Pairwise (Disjoint on (shieldReservoirBox (k := k) l)) := by
  intro i j hij
  apply boxAround_disjoint_of_radius_lt
  rw [shieldCenters_dist]
  have H : 0 < (((j.val:ℤ)+1)-((i.val:ℤ)+1)).natAbs := by
    apply Int.natAbs_pos.mpr
    intro he
    apply hij
    apply Fin.ext
    omega
  have h := mul_le_mul_of_nonneg_right (show 8 ≤ 8*(((j.val:ℤ)+1)-((i.val:ℤ)+1)).natAbs by omega)
    (show 0 ≤ l from Nat.zero_le _)
  omega

theorem origin_notMem_shieldReservoirBox {k l : ℕ} (hl : 0 < l) (j : Fin k) :
    (0:Site) ∉ shieldReservoirBox l j := by
  intro h
  have H : shieldCenter l 0 = (0:Site) := by
    change ((8:ℤ)*0*(l:ℤ), (0:ℤ)) = ((0:ℤ),(0:ℤ))
    simp
  have dist : latticeDist (shieldCenter l 0) (shieldCenter l ((j.val:ℤ)+1)) ≤ l := by
    rw [H,latticeDist_comm]
    exact h
  rw [shieldCenters_dist] at dist
  have hN : 0 < (((j.val:ℤ)+1)-0).natAbs := Int.natAbs_pos.mpr (by omega)
  have hc := mul_le_mul_of_nonneg_right (show 8 ≤ 8*(((j.val:ℤ)+1)-0).natAbs by omega) (Nat.zero_le l)
  omega

def ShieldMode.layout {k l : ℕ} (m : ShieldMode k l) (hl : 0 < l) : ReservoirGeometry (Fin k) :=
  contourReservoirGeometry
    (fun j => (m j).val) (fun j => shieldCenter l ((j.val:ℤ)+1))
    (shieldReservoirBox l) (shieldReservoirBox_pairwise hl)
    (fun j => (m j).inside_subset_box) (fun j => (m j).boundary_subset_box)
    (origin_notMem_shieldReservoirBox hl)

theorem ShieldMode.interior_eq {k l : ℕ} (m : ShieldMode k l) (hl : 0 < l) (j : Fin k) :
    (m.layout hl).interior j = (m j).inside := rfl

theorem ShieldMode.boundary_eq {k l : ℕ} (m : ShieldMode k l) (hl : 0 < l) (j : Fin k) :
    (m.layout hl).boundary j = (m j).boundary := rfl

def shieldExtent (k l : ℕ) : ℕ := (8*k+6)*l

theorem shieldRectangle_subset_extent (k l : ℕ) :
    reservoirShieldRectangle k l ⊆ {x | siteRadius x ≤ shieldExtent k l} := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  have hP : 0 ≤ (k:ℤ)*(l:ℤ) := by positivity
  have h₁' : |z.1| ≤ (8*(k:ℤ)+6)*(l:ℤ) := abs_le.mpr ⟨by linarith only [h₁,hP],h₂⟩
  have h₂' : |z.2| ≤ (8*(k:ℤ)+6)*(l:ℤ) := abs_le.mpr ⟨by linarith only [h₃,hP],by linarith only [h₄,hP]⟩
  change max z.1.natAbs z.2.natAbs ≤ shieldExtent k l
  apply max_le
  · rw [← Int.natCast_natAbs] at h₁'
    exact_mod_cast h₁'
  · rw [← Int.natCast_natAbs] at h₂'
    exact_mod_cast h₂'

theorem shieldWindow_subset_rectangle {k l : ℕ} {a b c d : ℤ}
    (ha : -6 ≤ a) (hb : b ≤ 8*(k:ℤ)+6) (hc : -6 ≤ c) (hd : d ≤ 6) :
    shieldWindow l a b c d ⊆ reservoirShieldRectangle k l := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  have H : 0 ≤ (l:ℤ) := by positivity
  have h₁' := (mul_le_mul_of_nonneg_right ha H).trans h₁
  have h₃' := (mul_le_mul_of_nonneg_right hc H).trans h₃
  exact ⟨by linarith only [h₁'],h₂.trans (mul_le_mul_of_nonneg_right hb H),
    by linarith only [h₃'],h₄.trans (mul_le_mul_of_nonneg_right hd H)⟩

theorem shieldCentralWindow_subset_rectangle (k l : ℕ) :
    shieldCentralWindow k l ⊆ reservoirShieldRectangle k l :=
  shieldWindow_subset_rectangle (by omega) (by omega) (by omega) (by omega)

theorem shieldReservoirBox_subset_central {k l : ℕ} (j : Fin k) :
    shieldReservoirBox l j ⊆ shieldCentralWindow k l := by
  let i : ShieldOpenIndex := (0,(j.val:ℤ)+1)
  have hi : i ∈ shieldOpenIndices k :=
    Finset.mem_union.mpr (.inl (Finset.mem_product.mpr ⟨by simp [i],
      Finset.mem_Icc.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩⟩))
  exact (shieldOpenWindow_contains_circuit_box l i).trans (shieldOpenWindow_subset_central hi)

theorem shieldReservoirBox_subset_extent {k l : ℕ} (j : Fin k) :
    shieldReservoirBox l j ⊆ {x | siteRadius x ≤ shieldExtent k l} :=
  (shieldReservoirBox_subset_central j).trans
    ((shieldCentralWindow_subset_rectangle k l).trans (shieldRectangle_subset_extent k l))

namespace ShieldMode

variable {k l : ℕ} (m : ShieldMode k l)

def Selected (ω : Config) : Prop :=
  ∀ j, AnnularCandidate.select (shieldCenter l ((j.val:ℤ)+1)) l ω = some (m j)

theorem selected_unique {ω : Config} {m' : ShieldMode k l}
    (hm : m.Selected ω) (hm' : m'.Selected ω) : m = m' :=
  funext fun j => Option.some.inj ((hm j).symm.trans (hm' j))

theorem boundariesOpen_of_selected {ω : Config} (h : m.Selected ω) (hl : 0 < l) :
    (m.layout hl).BoundariesOpen ω :=
  fun j => (AnnularCandidate.select_some_spec (h j)).1

theorem selected_exists_of_shieldEvent {ω : Config} (h : ω ∈ canonicalShieldEvent k l) :
    ∃ m : ShieldMode k l, m.Selected ω := by
  have H (j : Fin k) :
      ∃ C : AnnularCandidate (shieldCenter l ((j.val:ℤ)+1)) l,
        AnnularCandidate.select (shieldCenter l ((j.val:ℤ)+1)) l ω = some C := by
    let i : ShieldOpenIndex := (0,(j.val:ℤ)+1)
    have hi : i ∈ shieldOpenIndices k :=
      Finset.mem_union.mpr (.inl (Finset.mem_product.mpr ⟨by simp [i],
        Finset.mem_Icc.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩⟩))
    have h₁ := Set.mem_iInter.mp (Set.mem_iInter.mp h.1.2 i) hi
    have H₀ : i.1 = 0 := rfl
    rw [literalShieldOpenTest,ite_eq_left H₀] at h₁
    obtain ⟨C,hC⟩ := h₁
    cases he : AnnularCandidate.select (shieldCenter l ((j.val:ℤ)+1)) l ω with
    | none => exact ((AnnularCandidate.select_none_iff.mp he) C hC).elim
    | some D => exact ⟨D,rfl⟩
  exact ⟨fun j => Classical.choose (H j),fun j => Classical.choose_spec (H j)⟩

/-- The selected mode depends only on the visible sites at the
actual shield horizon once each annulus has its planar envelope
theorem. -/
theorem selected_stable {ω ω' : Config} (hm : m.Selected ω) (hl : 0 < l)
    (hEnv : ∀ j : Fin k, AnnularCandidate.ExteriorEnvelope (shieldCenter l ((j.val:ℤ)+1)) l)
    (h : Set.EqOn ω ω' ((m.layout hl).visibleBox (shieldExtent k l))) :
    m.Selected ω' := by
  intro j
  have hBox : Set.EqOn ω ω'
      (AnnularCandidate.exposed (shieldCenter l ((j.val:ℤ)+1)) l (some (m j))) := by
    intro x hx
    refine h ⟨?_,shieldReservoirBox_subset_extent j hx.1⟩
    intro i hi
    by_cases he : i = j
    · subst i
      exact hx.2 hi
    · exact Set.disjoint_left.mp (shieldReservoirBox_pairwise hl he) ((m i).inside_subset_box hi) hx.1
  have H := AnnularCandidate.select_stable_of_exteriorEnvelope (hEnv j) (by rwa [hm j])
  exact H.trans (hm j)

end ShieldMode

#print axioms ShieldMode.layout
#print axioms ShieldMode.selected_stable

end KiwiLean.R404.Triangular

