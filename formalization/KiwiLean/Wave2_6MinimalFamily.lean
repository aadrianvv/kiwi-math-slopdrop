module

public import KiwiLean.Wave2_6Helly
public import KiwiLean.Wave2_6Parity
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! Minimal families, private lattice witnesses, and a finite midpoint-closed box. -/

public section
namespace KiwiLean.Wave2_6

open Finset

/-- A minimal subfamily with the same finite common set has a point restored
by removing each of its members. Convexity is unnecessary for this step. -/
theorem exists_minimal_lattice_family {ι Z E : Type*} [Fintype ι]
    (f : Z → E) (A : ι → Set E) {k : ℕ}
    (h : {z | ∀ i, f z ∈ A i}.encard = k) :
    ∃ (X : Finset Z) (S : Finset ι) (w : S → Z),
      X.card = k ∧ {z | ∀ i ∈ S, f z ∈ A i} = (X : Set Z) ∧
      (∀ T : Finset ι, T ⊂ S → {z | ∀ i ∈ T, f z ∈ A i} ≠ (X : Set Z)) ∧
      ∀ i : S, f (w i) ∉ A i.val ∧ ∀ j ∈ S, j ≠ i.val → f (w i) ∈ A j := by
  classical
  let full : Set Z := {z | ∀ i, f z ∈ A i}
  have hfull : full.encard = k := h
  have hfinite : full.Finite := Set.finite_of_encard_eq_coe hfull
  let X : Finset Z := hfinite.toFinset
  have hX : (X : Set Z) = full := hfinite.coe_toFinset
  have hcard : X.card = k := by
    have he := hfinite.encard_eq_coe_toFinset_card
    exact_mod_cast he.symm.trans hfull
  let meet (S : Finset ι) : Set Z := {z | ∀ i ∈ S, f z ∈ A i}
  let candidates : Finset (Finset ι) := (univ : Finset ι).powerset.filter fun S => meet S = ↑X
  have huniv : (univ : Finset ι) ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    ext z
    rw [hX]
    simp [meet,full]
  obtain ⟨S,hS,hmin⟩ := exists_min_image candidates Finset.card ⟨univ,huniv⟩
  have hmeet : meet S = ↑X := (mem_filter.mp hS).2
  have hminimal (T : Finset ι) (hT : T ⊂ S) : meet T ≠ ↑X := by
    intro he
    have hmem : T ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),he⟩
    exact (not_le_of_gt (card_lt_card hT)) (hmin T hmem)
  have hprivate (i : S) : ∃ z : Z, f z ∉ A i.val ∧ ∀ j ∈ S, j ≠ i.val → f z ∈ A j := by
    let R := S.erase i.val
    have hsub : (X : Set Z) ⊆ meet R := by
      intro z hz j hj
      have hs : z ∈ meet S := hmeet.symm ▸ hz
      exact hs j (erase_subset _ _ hj)
    have hnot : ¬ meet R ⊆ (X : Set Z) :=
      fun ht => hminimal R (erase_ssubset i.property) (Set.Subset.antisymm ht hsub)
    obtain ⟨z,hz,hnotX⟩ := Set.not_subset.mp hnot
    refine ⟨z, ?_, fun j hj hji => hz j (mem_erase.mpr ⟨hji,hj⟩)⟩
    intro hi
    apply hnotX
    rw [← hmeet]
    intro j hj
    by_cases he : j = i.val
    · exact he.symm ▸ hi
    · exact hz j (mem_erase.mpr ⟨he,hj⟩)
  choose w hw using hprivate
  exact ⟨X,S,w,hcard,hmeet,hminimal,hw⟩

/-- Different constraints have different private witnesses. -/
theorem private_witnesses_injective {ι Z E : Type*} {f : Z → E} {A : ι → Set E}
    {S : Finset ι} {w : S → Z}
    (hw : ∀ i : S, f (w i) ∉ A i.val ∧ ∀ j ∈ S, j ≠ i.val → f (w i) ∈ A j) :
    Function.Injective w := by
  intro i j he
  by_contra hn
  have hv : i.val ≠ j.val := fun hh => hn (Subtype.ext hh)
  have h := (hw j).2 i.val i.property hv
  exact (hw i).1 (he.symm ▸ h)

/-- Every finite set of lattice points lies in a finite box closed under
coordinatewise integer midpoints. -/
theorem exists_lattice_midpoint_box {d : ℕ} (F : Finset (LatticePoint d)) :
    ∃ B : Finset (LatticePoint d), F ⊆ B ∧
      ∀ a ∈ B, ∀ b ∈ B, latticeMidpoint a b ∈ B := by
  let M := ∑ p ∈ F, ∑ i : Fin d, (p i).natAbs
  let B : Finset (LatticePoint d) :=
    Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) (M : ℤ))
  have hmem (p : LatticePoint d) : p ∈ B ↔ ∀ i, -(M : ℤ) ≤ p i ∧ p i ≤ (M : ℤ) := by
    simp [B, Fintype.mem_piFinset]
  refine ⟨B,?_,?_⟩
  · intro p hp
    apply (hmem p).mpr
    intro i
    have hbound : (p i).natAbs ≤ M := calc
      _ ≤ ∑ j : Fin d, (p j).natAbs :=
        single_le_sum (f := fun j : Fin d => (p j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      _ ≤ M := single_le_sum (f := fun q : LatticePoint d => ∑ j : Fin d, (q j).natAbs)
        (fun _ _ => Nat.zero_le _) hp
    have hnorm : |p i| ≤ (M : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hbound
    exact abs_le.mp hnorm
  · intro a ha b hb
    apply (hmem _).mpr
    intro i
    have h₁ := (hmem a).mp ha i
    have h₂ := (hmem b).mp hb i
    change -(M : ℤ) ≤ (a i+b i)/2 ∧ (a i+b i)/2 ≤ (M : ℤ)
    omega

#print axioms exists_minimal_lattice_family
#print axioms exists_lattice_midpoint_box

end KiwiLean.Wave2_6
