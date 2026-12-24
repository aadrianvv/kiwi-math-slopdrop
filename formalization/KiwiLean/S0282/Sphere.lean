module

public import KiwiLean.S0282.Pairs
public import KiwiLean.S0282.Progressions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def boxVec {m d : ℕ} (x : Fin d → Fin (2 * m + 1)) : Fin d → ℤ :=
  fun j ↦ ((x j).val : ℤ) - (m : ℤ)

lemma boxVec_injective {m d : ℕ} : Function.Injective (boxVec (m := m) (d := d)) := by
  intro x y hxy
  funext j
  apply Fin.ext
  have hj := congrFun hxy j
  dsimp [boxVec] at hj
  have hval : ((x j).val : ℤ) = ((y j).val : ℤ) := by linarith
  exact_mod_cast hval

lemma abs_boxVec_le {m d : ℕ} (x : Fin d → Fin (2 * m + 1)) (j : Fin d) :
    |boxVec x j| ≤ (m : ℤ) := by
  have hx : (x j).val ≤ 2 * m := by
    have := (x j).isLt
    omega
  have hxZ : ((x j).val : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast hx
  have hxnonneg : (0 : ℤ) ≤ ((x j).val : ℤ) := by positivity
  dsimp [boxVec]
  rw [abs_le]
  constructor <;> linarith

def box (m d : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact Finset.univ.image (boxVec (m := m) (d := d))

lemma boxVec_mem_box {m d : ℕ} (x : Fin d → Fin (2 * m + 1)) : boxVec x ∈ box m d := by
  classical
  simp [box]

lemma card_box (m d : ℕ) : (box m d).card = (2 * m + 1) ^ d := by
  classical
  rw [box, Finset.card_image_of_injective _ boxVec_injective]
  simp

def energy {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ j, (x j).natAbs ^ 2

lemma energy_le_of_mem_box {m d : ℕ} {x : Fin d → ℤ} (hx : x ∈ box m d) :
    energy x ≤ d * m ^ 2 := by
  classical
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  dsimp [energy]
  calc
    _ ≤ ∑ _j : Fin d, m ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have habs := abs_boxVec_le y j
      have hnat : (boxVec y j).natAbs ≤ m := by
        have hcast : ((boxVec y j).natAbs : ℤ) ≤ (m : ℤ) := by
          rw [Int.natCast_natAbs]
          exact habs
        exact_mod_cast hcast
      exact Nat.pow_le_pow_left hnat 2
    _ = d * m ^ 2 := by simp

def sphere (m d R : ℕ) : Finset (Fin d → ℤ) :=
  (box m d).filter fun x ↦ energy x = R

lemma card_box_eq_sum_sphere (m d : ℕ) :
    (box m d).card = ∑ R ∈ Finset.range (d * m ^ 2 + 1), (sphere m d R).card := by
  classical
  simpa [sphere] using
    (Finset.card_eq_sum_card_fiberwise (s := box m d)
      (t := Finset.range (d * m ^ 2 + 1)) (f := energy) (by
        intro x hx
        apply Finset.mem_range.mpr
        have h := energy_le_of_mem_box hx
        omega))

lemma exists_large_sphere (m d : ℕ) :
    ∃ R ∈ Finset.range (d * m ^ 2 + 1),
      (box m d).card ≤ (d * m ^ 2 + 1) * (sphere m d R).card := by
  classical
  by_contra h
  have hall : ∀ R ∈ Finset.range (d * m ^ 2 + 1),
      (d * m ^ 2 + 1) * (sphere m d R).card < (box m d).card := by
    intro R hR
    by_contra hnot
    exact h ⟨R, hR, Nat.le_of_not_gt hnot⟩
  have hsum := Finset.sum_lt_sum_of_nonempty
    (s := Finset.range (d * m ^ 2 + 1))
    (f := fun R ↦ (d * m ^ 2 + 1) * (sphere m d R).card)
    (g := fun _ ↦ (box m d).card)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ hall
  have hleft : ∑ R ∈ Finset.range (d * m ^ 2 + 1),
      (d * m ^ 2 + 1) * (sphere m d R).card =
      (d * m ^ 2 + 1) * (box m d).card := by
    calc
      _ = (d * m ^ 2 + 1) * ∑ R ∈ Finset.range (d * m ^ 2 + 1), (sphere m d R).card := by
        rw [Finset.mul_sum]
      _ = (d * m ^ 2 + 1) * (box m d).card := by rw [card_box_eq_sum_sphere]
  have hright : ∑ _R ∈ Finset.range (d * m ^ 2 + 1), (box m d).card =
      (d * m ^ 2 + 1) * (box m d).card := by
    simp
  rw [hleft, hright] at hsum
  exact (lt_irrefl _ hsum)

lemma exists_large_sphere_real (m d : ℕ) :
    ∃ R ∈ Finset.range (d * m ^ 2 + 1),
      ((box m d).card : ℝ) / (d * m ^ 2 + 1 : ℕ) ≤ (sphere m d R).card := by
  classical
  obtain ⟨R, hR, hcard⟩ := exists_large_sphere m d
  refine ⟨R, hR, ?_⟩
  have hden : (0 : ℝ) < (d * m ^ 2 + 1 : ℕ) := by positivity
  apply (div_le_iff₀ hden).2
  exact_mod_cast (show (box m d).card ≤ (sphere m d R).card * (d * m ^ 2 + 1) by
    simpa [Nat.mul_comm] using hcard)

lemma abs_le_of_mem_box {m d : ℕ} {x : Fin d → ℤ} (hx : x ∈ box m d) (j : Fin d) :
    |x j| ≤ (m : ℤ) := by
  classical
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact abs_boxVec_le y j

lemma mem_box_of_abs_le {m d : ℕ} {x : Fin d → ℤ}
    (hx : ∀ j, |x j| ≤ (m : ℤ)) : x ∈ box m d := by
  classical
  let y : Fin d → Fin (2 * m + 1) := fun j ↦
    ⟨(x j + (m : ℤ)).toNat, by
      have h := abs_le.mp (hx j)
      omega⟩
  apply Finset.mem_image.mpr
  refine ⟨y, Finset.mem_univ _, ?_⟩
  funext j
  have h := abs_le.mp (hx j)
  have hnonneg : 0 ≤ x j + (m : ℤ) := by linarith
  dsimp [boxVec, y]
  rw [Int.toNat_of_nonneg hnonneg]
  ring

lemma mem_box_iff_abs_le {m d : ℕ} {x : Fin d → ℤ} :
    x ∈ box m d ↔ ∀ j, |x j| ≤ (m : ℤ) := by
  exact ⟨abs_le_of_mem_box, mem_box_of_abs_le⟩

lemma abs_sub_lt_of_mem_sphere {q m d R : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ sphere m d R) (hy : y ∈ sphere m d R)
    (hq : 2 * (m : ℤ) < (q : ℤ)) (j : Fin d) : |x j - y j| < (q : ℤ) := by
  have hx' := abs_le_of_mem_box (Finset.mem_filter.mp hx).1 j
  have hy' := abs_le_of_mem_box (Finset.mem_filter.mp hy).1 j
  have hsub := abs_sub_le (x j) 0 (y j)
  simp only [sub_zero, zero_sub, abs_neg] at hsub
  linarith

lemma sumBox_of_mem_sphere {m d R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ sphere m d R) : SumBox m x := by
  intro j
  have h := abs_le_of_mem_box (Finset.mem_filter.mp hx).1 j
  have hm : (0 : ℤ) ≤ m := by positivity
  linarith

lemma norm_sq_vec_eq_energy {d : ℕ} (x : Fin d → ℤ) :
    ‖vec x‖ ^ 2 = (energy x : ℝ) := by
  rw [norm_sq_vec]
  simp [energy, sq_abs]

lemma vec_injective {d : ℕ} : Function.Injective (vec (d := d)) := by
  intro x y hxy
  funext j
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hxy
  rw [vec_apply, vec_apply] at h
  exact Int.cast_injective h

lemma constant_of_integer_sphere_threeAP {m d R : ℕ} {x z u : Fin d → ℤ}
    (hx : x ∈ sphere m d R) (hz : z ∈ sphere m d R) (hu : u ∈ sphere m d R)
    (he : x + z = (2 : ℤ) • u) : x = u ∧ u = z := by
  have hxnorm : ‖vec x‖ ^ 2 = (R : ℝ) := by
    rw [norm_sq_vec_eq_energy, (Finset.mem_filter.mp hx).2]
  have hznorm : ‖vec z‖ ^ 2 = (R : ℝ) := by
    rw [norm_sq_vec_eq_energy, (Finset.mem_filter.mp hz).2]
  have hunorm : ‖vec u‖ ^ 2 = (R : ℝ) := by
    rw [norm_sq_vec_eq_energy, (Finset.mem_filter.mp hu).2]
  have hvec : vec x + vec z = (2 : ℝ) • vec u := by
    rw [← vec_add, he]
    ext j
    simp [vec_apply, two_smul]
  obtain ⟨hxu, huz⟩ := constant_of_sphere_threeAP hxnorm hunorm hznorm hvec
  exact ⟨vec_injective hxu, vec_injective huz⟩

end

end KiwiLean.S0282
