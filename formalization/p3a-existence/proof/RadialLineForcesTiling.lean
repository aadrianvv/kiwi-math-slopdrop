import KiwiLean.P3aCoverPeriod
import Mathlib.Tactic

namespace KiwiLean.P3a

/-- A nonnegative integral radial profile with positive total everywhere
and eventual unit total provides a cyclic tiling by the exponent set. -/
theorem tiles_of_radial_nat_profile (B : Finset ℕ) (hzero : 0 ∈ B)
    (g : ℕ → ℕ) (hg : g 0 = 0)
    (hpos : ∀ j, 0 < ∑ i ∈ B, g (j+1-i))
    (hfinal : ∃ N, ∀ j ≥ N, (∑ i ∈ B, g (j+1-i)) = 1) :
    TilesFiniteCyclic B := by
  classical
  let T : Set ℕ := {j | 0 < g (j+1)}
  apply tilesFiniteCyclic_of_finiteExcessCover (T := T) hzero
  constructor
  · intro j
    have hex : ∃ i ∈ B, 0 < g (j+1-i) := by
      by_contra! h
      exact (Nat.ne_of_gt (hpos j)) (Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi))
    obtain ⟨i,hi,hgi⟩ := hex
    have hij : i ≤ j := by
      by_contra hn
      have hz : j+1-i = 0 := by omega
      simp [hz,hg] at hgi
    refine ⟨⟨i,hi,hij,?_⟩⟩
    change 0 < g (j-i+1)
    rw [show j-i+1 = j+1-i by omega]
    exact hgi
  · obtain ⟨N,hN⟩ := hfinal
    refine ⟨N, fun j hj => ⟨fun x y => ?_⟩⟩
    apply Subtype.ext
    by_contra hn
    have hx : 0 < g (j+1-x.val) := by
      have hh := x.property.2.1
      rw [show j+1-x.val = j-x.val+1 by omega]
      exact x.property.2.2
    have hy : 0 < g (j+1-y.val) := by
      have hh := y.property.2.1
      rw [show j+1-y.val = j-y.val+1 by omega]
      exact y.property.2.2
    have hh : ({x.val,y.val} : Finset ℕ) ⊆ B := by
      exact Finset.insert_subset_iff.mpr ⟨x.property.1, Finset.singleton_subset_iff.mpr y.property.1⟩
    have hxy := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => g (j+1-i))
      hh (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,hN j hj] at hxy
    omega

theorem radial_nat_eventual_unit_forces_distinct {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (g : ℕ → ℕ)
    (h : ∃ N, ∀ n ≥ N, (∑ i, g (n-k i)) = 1) :
    Function.Injective k := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨N,hN⟩ := h
  have hz (t : ℕ) (ht : N ≤ t) : g t = 0 := by
    let n := t + k i
    have H := hN n (ht.trans (Nat.le_add_right _ _))
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => g (n-k a))
      (s := ({i,j} : Finset ι)) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,H,←hij] at hsum
    have he : n - k i = t := Nat.add_sub_cancel _ _
    rw [he] at hsum
    omega
  let L : ℕ := Finset.univ.sup k
  have hg (a : ι) : g (N+L-k a) = 0 :=
    hz _ (by have ha : k a ≤ L := Finset.le_sup (Finset.mem_univ _); omega)
  have he := hN (N+L) (Nat.le_add_right _ _)
  simp [hg] at he

#print axioms radial_nat_eventual_unit_forces_distinct
#print axioms tiles_of_radial_nat_profile
end KiwiLean.P3a
