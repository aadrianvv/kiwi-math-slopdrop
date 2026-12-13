module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Splitting a finite support into its two largest positions and a padded tail. -/

@[expose] public section
namespace KiwiLean.P16a.Profile
open Finset
noncomputable section

def weight (n p : ℕ) := Real.log p / Real.log n

variable {n : ℕ} {P : Finset ℕ} {b : ℝ}

@[simp] lemma weight_one (n : ℕ) : weight n 1 = 0 := by simp [weight]

lemma weight_nonneg (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p) : 0 ≤ weight n p := by
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp))
    (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))

lemma weight_le_iff (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p) :
    weight n p ≤ b ↔ (p:ℝ) ≤ (n:ℝ)^b := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [weight, div_le_iff₀ (Real.log_pos hn'), Real.le_rpow_iff_log_le
    (Nat.cast_pos.mpr hp) (zero_lt_one.trans hn')]

lemma weight_mono (hn : 2 ≤ n) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    weight n x ≤ weight n y :=
  div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy))
    (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))

lemma weight_sum (hn : 2 ≤ n) (hp : ∀ z ∈ P, 1 ≤ z) (hprod : ∏ z ∈ P, z ≤ n) :
    ∑ z ∈ P, weight n z ≤ 1 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hz : ∀ z ∈ P, 0 < (z:ℝ) := fun z h => Nat.cast_pos.mpr (hp z h)
  simp only [weight, div_eq_mul_inv, ← sum_mul, ← Real.log_prod (fun z h => (hz z h).ne')]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.log_pos hn'), one_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr hprod
  rw [Nat.cast_prod] at h
  exact Real.log_le_log (prod_pos hz) h

/-- Split off one maximum, returning a dummy 1 on an empty support. -/
private lemma peel (P : Finset ℕ) (n : ℕ) :
    ∃ x : ℕ, (x = 1 ∨ x ∈ P) ∧ (∀ z ∈ P, z ≤ x) ∧
      weight n x + ∑ z ∈ P.erase x, weight n z = ∑ z ∈ P, weight n z := by
  rcases P.eq_empty_or_nonempty with h | h
  · exact ⟨1, Or.inl rfl, by simp [h], by simp [h]⟩
  exact ⟨P.max' h, Or.inr (P.max'_mem h), fun z hz => P.le_max' z hz,
    add_sum_erase _ _ (P.max'_mem h)⟩

/-- Embedding in the first J slots with a default value of one preserves
the logarithmic sum since the default has weight zero. -/
private lemma pad {J : ℕ} (hP : P.card ≤ J) (n : ℕ) :
    ∃ p : Fin J → ℕ, (∀ j, p j = 1 ∨ p j ∈ P) ∧ P ⊆ univ.image p ∧
      ∑ j, weight n (p j) = ∑ z ∈ P, weight n z := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := P) (β := Fin J) (by simpa using hP)
  let p := Function.extend e Subtype.val (fun _ => 1)
  have he (z : P) : p (e z) = z.val := e.injective.extend_apply _ _ _
  have hz (j : Fin J) (hj : j ∉ Set.range e) : p j = 1 := Function.extend_apply' _ _ j hj
  refine ⟨p, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨z,rfl⟩ := hj
      exact Or.inr ((he z).symm ▸ z.property)
    exact Or.inl (hz j hj)
  · intro z hz'
    exact mem_image.mpr ⟨e ⟨z,hz'⟩, mem_univ _, he _⟩
  · rw [← sum_attach P]
    symm
    exact Fintype.sum_of_injective e e.injective _ _
      (fun j hj => by rw [hz j hj, weight_one]) (fun z => by rw [he])

/-- A support profile, with its actual entries and their logarithmic costs. -/
structure Pieces (n : ℕ) (b u : ℝ) (P : Finset ℕ) (x y : ℕ)
    {J : ℕ} (p : Fin J → ℕ) : Prop where
  x_pos : 1 ≤ x
  y_pos : 1 ≤ y
  p_pos : ∀ j, 1 ≤ p j
  x_le : weight n x ≤ u
  y_le : weight n y ≤ weight n x
  p_le : ∀ j, weight n (p j) ≤ weight n y
  total : weight n x + weight n y + ∑ j, weight n (p j) ≤ ∑ z ∈ P, weight n z
  distinct : ∀ j, p j = 1 ∨ (x ∈ P ∧ y ∈ P ∧ p j ∈ P ∧ x ≠ y ∧ x ≠ p j ∧ y ≠ p j)
  cover : P ⊆ {x,y} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image p

lemma decompose {u B : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hu : 0 ≤ u)
    (hp : ∀ z ∈ P, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^u)
    (hbudget : ∑ z ∈ P, weight n z ≤ B) :
    ∃ (x y : ℕ) (p : Fin ⌈B/b⌉₊ → ℕ), Pieces n b u P x y p := by
  obtain ⟨x,hx,hxm,hxs⟩ := peel P n
  obtain ⟨y,hy,hym,hys⟩ := peel (P.erase x) n
  have hx₀ : 1 ≤ x := hx.elim (fun h => h.ge) (fun h => (hp x h).1)
  have hy₀ : 1 ≤ y := hy.elim (fun h => h.ge) (fun h => (hp y (mem_erase.mp h).2).1)
  have hxy : y ≤ x := hy.elim (fun h => h.le.trans hx₀) (fun h => hxm y (mem_erase.mp h).2)
  have hxu : weight n x ≤ u := by
    rcases hx with rfl | hx
    · rwa [weight_one]
    exact (weight_le_iff hn hx₀).mpr (hp x hx).2
  let T := (P.erase x).erase y
  let U := T.filter (fun z => b < weight n z)
  have hT : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hU : U ⊆ T := filter_subset _ _
  have hw : weight n x + weight n y + ∑ z ∈ U, weight n z ≤ ∑ z ∈ P, weight n z := by
    have hsum : ∑ z ∈ U, weight n z ≤ ∑ z ∈ T, weight n z :=
      sum_le_sum_of_subset_of_nonneg hU (fun z hz _ => weight_nonneg hn (hp z (hT hz)).1)
    dsimp [T] at hsum
    linarith only [hsum,hxs,hys]
  have hcard : U.card ≤ ⌈B/b⌉₊ := by
    have hsum : ∑ _z ∈ U, b ≤ ∑ z ∈ U, weight n z :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2.le
    rw [sum_const, nsmul_eq_mul] at hsum
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ((le_div_iff₀ hb).mpr ?_) (Nat.le_ceil _)
    linarith only [hsum, hw, hbudget, weight_nonneg hn hx₀, weight_nonneg hn hy₀]
  obtain ⟨p,hp₀,hpU,hps⟩ := pad hcard n
  have hpos (j) : 1 ≤ p j := (hp₀ j).elim (fun h => h.ge) (fun h => (hp _ (hT (hU h))).1)
  refine ⟨x,y,p,hx₀,hy₀,hpos,hxu,weight_mono hn hy₀ hxy,?_,by rwa [hps],?_,?_⟩
  · intro j
    apply weight_mono hn (hpos j)
    exact (hp₀ j).elim (fun h => h.le.trans hy₀)
      (fun h => hym _ (mem_erase.mp (hU h)).2)
  · intro j
    by_cases he : p j = 1
    · exact Or.inl he
    have hj := hU ((hp₀ j).resolve_left he)
    obtain ⟨hjy, hje⟩ := mem_erase.mp hj
    obtain ⟨hjx,hjp⟩ := mem_erase.mp hje
    have hpy := hym _ hje
    have hpj := hpos j
    have hxp := hx.resolve_left (by omega)
    have hyp := hy.resolve_left (by omega)
    exact Or.inr ⟨hxp, (mem_erase.mp hyp).2, hjp, (mem_erase.mp hyp).1.symm, hjx.symm, hjy.symm⟩
  · intro z hz
    by_cases hzx : z = x ∨ z = y
    · exact mem_union_left _ (mem_union_left _ (by simpa using hzx))
    by_cases hbz : b < weight n z
    · exact mem_union_right _ (hpU (mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun h => hzx (.inr h), mem_erase.mpr ⟨fun h => hzx (.inl h),hz⟩⟩,hbz⟩))
    have hz₀ := (hp z hz).1
    exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr
      ⟨hz₀,Nat.le_floor ((weight_le_iff hn hz₀).mp (le_of_not_gt hbz))⟩))

end
end KiwiLean.P16a.Profile
