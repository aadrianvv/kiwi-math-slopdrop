import KiwiLean.R404.TriangularReservoirGrid
import KiwiLean.R404.TriangularReservoirLargeScale

/-! A literal array of m² small circuits contained in the central square
of a rough outer circuit. Spacing is exactly six inner radii. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

def reservoirArrayIndex {m : ℕ} (a : Fin m × Fin m) : Site :=
  ⟨(a.1.val:ℤ)+1,(a.2.val:ℤ)+1⟩

theorem reservoirArrayIndex_injective (m : ℕ) :
    Function.Injective (reservoirArrayIndex : Fin m × Fin m → Site) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have H := congrArg Prod.fst h
    change (a.1.val:ℤ)+1 = (b.1.val:ℤ)+1 at H
    omega
  · have H := congrArg Prod.snd h
    change (a.2.val:ℤ)+1 = (b.2.val:ℤ)+1 at H
    omega

def reservoirArrayCenter {m : ℕ} (t : ℕ) (a : Fin m × Fin m) : Site :=
  gridCenter (2*t) (reservoirArrayIndex a)

theorem reservoirArrayCenter_fst {m : ℕ} (t : ℕ) (a : Fin m × Fin m) :
    (reservoirArrayCenter t a).1 = 6*(t:ℤ)*((a.1.val:ℤ)+1) := by
  simp only [reservoirArrayCenter,gridCenter,Nat.cast_mul,Nat.cast_ofNat,reservoirArrayIndex]
  ring

theorem reservoirArrayCenter_snd {m : ℕ} (t : ℕ) (a : Fin m × Fin m) :
    (reservoirArrayCenter t a).2 = 6*(t:ℤ)*((a.2.val:ℤ)+1) := by
  simp only [reservoirArrayCenter,gridCenter,Nat.cast_mul,Nat.cast_ofNat,reservoirArrayIndex]
  ring

theorem reservoirArrayCenter_disjoint {m t : ℕ} (ht : 0 < t) :
    Pairwise (fun a b : Fin m × Fin m => Disjoint (boxAround (reservoirArrayCenter t a) t) (boxAround (reservoirArrayCenter t b) t)) := by
  intro a b hab
  have H := gridBox_disjoint (t := 2*t) (by omega) ((reservoirArrayIndex_injective m).ne hab)
  exact H.mono (by intro x hx; exact (show latticeDist _ _ ≤ t from hx).trans (by omega))
    (by intro x hx; exact (show latticeDist _ _ ≤ t from hx).trans (by omega))

theorem origin_notMem_reservoirArrayBox {m t : ℕ} (ht : 0 < t) (a : Fin m × Fin m) :
    (0:Site) ∉ boxAround (reservoirArrayCenter t a) t := by
  rw [boxAround_eq_prod]
  intro H
  have hh : (reservoirArrayCenter t a).1-(t:ℤ) ≤ 0 := H.1.1
  rw [reservoirArrayCenter_fst] at hh
  have hi : (1:ℤ) ≤ (a.1.val:ℤ)+1 := by omega
  have ht' : 0 < (t:ℤ) := by exact_mod_cast ht
  have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ 6*(t:ℤ) by positivity)
  linarith

theorem reservoirArrayBox_subset_central {m t l : ℕ} (h : 100*m*t ≤ l)
    (a : Fin m × Fin m) :
    boxAround (reservoirArrayCenter t a) t ⊆ boxAround 0 (l/10) := by
  simp only [boxAround_eq_prod, Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
  intro x hx
  obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩ := hx
  simp only [reservoirArrayCenter_fst,reservoirArrayCenter_snd] at hx₁ hx₂ hy₁ hy₂
  have ht : 0 ≤ (t:ℤ) := Int.natCast_nonneg _
  have hx0 : (1:ℤ) ≤ (a.1.val:ℤ)+1 := by omega
  have hy0 : (1:ℤ) ≤ (a.2.val:ℤ)+1 := by omega
  have hxM : (a.1.val:ℤ)+1 ≤ (m:ℤ) := by omega
  have hyM : (a.2.val:ℤ)+1 ≤ (m:ℤ) := by omega
  have hm : 1 ≤ m := by have := a.1.isLt; omega
  have hl : 10*(m*t) ≤ l/10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).2
    exact (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
  have hl' : 10*((m:ℤ)*t) ≤ ((l/10:ℕ):ℤ) := by exact_mod_cast hl
  have htx : (t:ℤ) ≤ (m:ℤ)*t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (1:ℤ) ≤ m) ht
  have h1 := mul_le_mul_of_nonneg_left hx0 (show 0 ≤ 6*(t:ℤ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy0 (show 0 ≤ 6*(t:ℤ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hxM (show 0 ≤ 6*(t:ℤ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hyM (show 0 ≤ 6*(t:ℤ) by positivity)
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

def reservoirArrayGeometry {m t : ℕ} (ht : 0 < t)
    (C : (a : Fin m × Fin m) → AnnularCandidate (reservoirArrayCenter t a) t) :
    ReservoirGeometry (Fin m × Fin m) :=
  contourReservoirGeometry (fun a => (C a).val) (reservoirArrayCenter t)
    (fun a => boxAround (reservoirArrayCenter t a) t) (reservoirArrayCenter_disjoint ht)
    (fun a => (C a).inside_subset_box) (fun a => (C a).boundary_subset_box)
    (fun a h => origin_notMem_reservoirArrayBox ht a h)

#print axioms reservoirArrayBox_subset_central
#print axioms reservoirArrayGeometry

end KiwiLean.R404.Triangular
