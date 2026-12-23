module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace KiwiLean.S0125

variable {V G : Type*} [DecidableEq V]

def ZeroSumFlow [Fintype V] [AddCommMonoid G]
    (blocks : Finset (Finset V)) (f : Finset V → G) : Prop :=
  ∀ v, (∑ B ∈ blocks, if v ∈ B then f B else 0) = 0

theorem sum_intersections_nsmul [Fintype V] [AddCommMonoid G]
    {blocks : Finset (Finset V)} {f : Finset V → G}
    (hf : ZeroSumFlow blocks f) (A : Finset V) :
    (∑ B ∈ blocks, (A ∩ B).card • f B) = 0 := by
  classical
  have h : (∑ v ∈ A, ∑ B ∈ blocks, if v ∈ B then f B else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact hf v
  rw [Finset.sum_comm] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const]
  congr 1

theorem zmod_flow_of_int {V : Type*} [DecidableEq V] [Fintype V] {blocks : Finset (Finset V)}
    {f : Finset V → ℤ} (hf : ZeroSumFlow blocks f) (m : ℕ) :
    ZeroSumFlow blocks (fun B => (f B : ZMod m)) := by
  intro v
  have h := congrArg (Int.castAddHom (ZMod m)) (hf v)
  rw [map_sum] at h
  simpa only [Int.coe_castAddHom, Int.cast_ite, Int.cast_zero, AddMonoidHom.map_zero] using h

theorem eq_zero_of_intersections_dvd {V : Type*} [DecidableEq V] [Fintype V]
    {blocks : Finset (Finset V)} {f : Finset V → ℤ} {A : Finset V} {m : ℕ}
    (hf : ZeroSumFlow blocks f) (hA : A ∈ blocks)
    (hcard : (A.card : ZMod m) = 1)
    (hinter : ∀ B ∈ blocks, B ≠ A → m ∣ (A ∩ B).card) :
    (f A : ZMod m) = 0 := by
  classical
  have hsum := sum_intersections_nsmul (zmod_flow_of_int hf m) A
  have hsingle : ∑ B ∈ blocks, (A ∩ B).card • (f B : ZMod m) =
      (A.card : ZMod m) * f A := by
    calc
      _ = (A ∩ A).card • (f A : ZMod m) := by
        apply Finset.sum_eq_single A
        · intro B hB hne
          have hd := hinter B hB hne
          obtain ⟨k, hk⟩ := hd
          rw [hk]
          simp [nsmul_eq_mul]
        · intro hnot
          exact (hnot hA).elim
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsingle, hcard, one_mul] at hsum
  exact hsum

theorem dvd_flow_of_intersections_dvd {V : Type*} [DecidableEq V] [Fintype V]
    {blocks : Finset (Finset V)} {f : Finset V → ℤ} {A : Finset V} {m : ℕ}
    (hf : ZeroSumFlow blocks f) (hA : A ∈ blocks)
    (hcard : A.card % m = 1 % m)
    (hinter : ∀ B ∈ blocks, B ≠ A → m ∣ (A ∩ B).card) :
    (m : ℤ) ∣ f A := by
  have hcardZ : (A.card : ZMod m) = 1 := by
    rw [← ZMod.natCast_mod A.card m, hcard, ZMod.natCast_mod]
    norm_num
  have hz := eq_zero_of_intersections_dvd hf hA hcardZ hinter
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f A) m).mp hz

theorem eq_zero_of_intersections_dvd_group {V G : Type*} [DecidableEq V] [Fintype V]
    [AddCommGroup G] {blocks : Finset (Finset V)} {f : Finset V → G} {A : Finset V} {m : ℕ}
    (hf : ZeroSumFlow blocks f) (hA : A ∈ blocks) (hg : ∀ x : G, m • x = 0)
    (hcard : ∃ k : ℕ, A.card = m * k + 1)
    (hinter : ∀ B ∈ blocks, B ≠ A → m ∣ (A ∩ B).card) :
    f A = 0 := by
  classical
  have hsum := sum_intersections_nsmul hf A
  have hsingle : ∑ B ∈ blocks, (A ∩ B).card • f B = A.card • f A := by
    calc
      _ = (A ∩ A).card • f A := by
        apply Finset.sum_eq_single A
        · intro B hB hne
          obtain ⟨k, hk⟩ := hinter B hB hne
          rw [hk, mul_nsmul, smul_comm k m]
          exact hg _
        · intro hnot
          exact (hnot hA).elim
      _ = _ := by rw [Finset.inter_self]
  rw [hsingle] at hsum
  obtain ⟨k, hk⟩ := hcard
  rw [hk, add_nsmul, mul_nsmul, smul_comm k m, hg, zero_add, one_nsmul] at hsum
  exact hsum

end KiwiLean.S0125
