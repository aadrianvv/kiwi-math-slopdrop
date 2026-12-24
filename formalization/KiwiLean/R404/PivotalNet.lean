import KiwiLean.R404.GateRimMetric

/-! A sparse deterministic grid on the square rim. For two distant
contacts one grid point falls strictly between their keys, with room
to spare on each side. One of the two ends of the key interval then
gives a separated grid point on the complementary arc. -/
namespace KiwiLean.R404.Triangular.PivotalAngle
open Nolin Nolin.Gates Finset
set_option autoImplicit false

theorem rim_net {R m n : ℕ} (hn : 32 ≤ n) (hm : 32 ≤ m) (lo : m*n ≤ R) (hi : R < m*n+n) :
    ∃ Z : Finset Site, Z.card ≤ 1000*n ∧ (∀ z ∈ Z, latticeDist 0 z = R) ∧
      ∀ x y, latticeDist 0 x = R → latticeDist 0 y = R → 2*m < latticeDist x y →
        rimKey R x < rimKey R y → ∃ u ∈ Z, ∃ v ∈ Z,
          rimKey R x < rimKey R u ∧ rimKey R u < rimKey R y ∧
          (rimKey R v < rimKey R x ∨ rimKey R y < rimKey R v) ∧ 1 < latticeDist u v := by
  have hn' : 32*n ≤ m*n := Nat.mul_le_mul_right _ hm
  have rp : 2 ≤ R := by omega
  let G := ((range (16*n)).image (fun i => (↑(m*i) : ℤ))).filter (fun j => j < 8*(R:ℤ))
  let J := insert (0:ℤ) (insert (8*(R:ℤ)-1) G)
  refine ⟨J.image (rimAt R),card_image_le.trans ?_,?_,?_⟩
  · have c : G.card ≤ 16*n := card_filter_le .. |>.trans (card_image_le.trans (card_range _).le)
    exact (card_insert_le ..).trans (by have := card_insert_le (8*(R:ℤ)-1) G; omega)
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have h : 0 ≤ j ∧ j < 8*(R:ℤ) := by
      simp only [J,G,mem_insert,mem_filter,mem_image] at hj
      rcases hj with rfl|rfl|⟨⟨i,_,rfl⟩,_⟩ <;> omega
    exact_mod_cast rimAt_dist (r := R) h.1 (by omega)
  intro x y hx hy far lt
  obtain ⟨x₀,x₁⟩ := rim_bounds rp hx
  obtain ⟨y₀,y₁⟩ := rim_bounds rp hy
  obtain ⟨l,r⟩ := rimKey_gap hx hy far lt.le
  let a := (rimKey R x).toNat + 5
  let i := a / m + 1
  let j := (↑(m*i) : ℤ)
  have room : rimKey R x + 5 < j ∧ j + 5 < rimKey R y := by
    have e := Nat.mod_add_div a m
    have f := Nat.mod_lt a (by omega : 0 < m)
    dsimp only [j,i]
    rw [Nat.mul_add,Nat.mul_one]
    dsimp only [a] at e f ⊢
    omega
  have inum : i < 16*n := by
    by_contra! h
    have bound := Nat.mul_le_mul_left m h
    rw [show m*(16*n) = 16*(m*n) by ring] at bound
    unfold j at room
    omega
  have hj : j ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image.mpr ⟨i,mem_range.mpr inum,rfl⟩,by omega⟩))
  have kj := key_rimAt (R := R) (j := j) (by omega) (by omega)
  refine ⟨rimAt R j,mem_image_of_mem _ hj,?_⟩
  by_cases h : 0 < rimKey R x
  · refine ⟨rimAt R 0,mem_image_of_mem _ (mem_insert_self ..),?_⟩
    rw [kj,key_rimAt (by omega) (by omega),latticeDist_comm]
    exact ⟨by omega,by omega,.inl h,rimAt_gap (m := 2) le_rfl (by omega) (by omega) (by omega)⟩
  refine ⟨rimAt R (8*(R:ℤ)-1),mem_image_of_mem _
    (mem_insert_of_mem (mem_insert_self ..)),?_⟩
  rw [kj,key_rimAt (by omega) (by omega)]
  exact ⟨by omega,by omega,.inr (by omega),
    rimAt_gap (m := 2) (by omega) (by omega) (by omega) (by omega)⟩

#print axioms rim_net
end KiwiLean.R404.Triangular.PivotalAngle
