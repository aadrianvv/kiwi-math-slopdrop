module

public import KiwiLean.Wave56_7Parity
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Fin.Tuple

/-! The root enumerations of consecutive Cayley Eulerian polynomials by Rolle's theorem. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial Finset

/-- The ordered real roots of a Cayley Eulerian polynomial, with the degree's full
number of distinct witnesses. -/
structure IsEulerRootEnum {k : ℕ} (a : Fin k → ℝ) : Prop where
  strictMono : StrictMono a
  interior : ∀ i, -1 < a i ∧ a i < 1
  zero : ∀ i, (eulerC k).eval (a i) = 0

private theorem strictMono_snoc_one {k : ℕ} {a : Fin k → ℝ} (ha : IsEulerRootEnum a) :
    StrictMono (Fin.snoc a 1) := by
  intro i j hij
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last <;>
    obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · simpa only [Fin.snoc_castSucc] using ha.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (ha.interior i).2
  · exact ((Fin.le_last _).not_gt hij).elim
  · exact ((lt_irrefl _) hij).elim

/-- Rolle gives one next root in every gap, including the two endpoint gaps. -/
theorem IsEulerRootEnum.exists_next {k : ℕ} {a : Fin k → ℝ} (ha : IsEulerRootEnum a) :
    ∃ b : Fin (k+1) → ℝ, IsEulerRootEnum b ∧
      ∀ i : Fin k, b i.castSucc < a i ∧ a i < b i.succ := by
  let ends : Fin (k+2) → ℝ := Fin.cons (-1) (Fin.snoc a 1)
  have hmono : StrictMono ends := by
    apply Fin.strictMono_cons.mpr
    refine ⟨?_, strictMono_snoc_one ha⟩
    intro i
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa only [Fin.snoc_castSucc] using (ha.interior i).1
    · simp only [Fin.snoc_last]
      norm_num
  have hbound (i : Fin (k+2)) : -1 ≤ ends i ∧ ends i ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [ends]
    · simp only [ends, Fin.cons_succ]
      obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa only [Fin.snoc_castSucc] using ⟨(ha.interior j).1.le, (ha.interior j).2.le⟩
      · norm_num
  let P := ((X : ℝ[X])^2-1)*eulerC k
  have hroot (i : Fin (k+2)) : P.eval (ends i) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [P, ends]
    · simp only [ends, Fin.cons_succ]
      obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simp [P, Fin.snoc_castSucc, ha.zero j]
      · simp [P, Fin.snoc_last]
  have hrol (i : Fin (k+1)) :
      ∃ x, ends i.castSucc < x ∧ x < ends i.succ ∧ (eulerC (k+1)).eval x = 0 := by
    obtain ⟨x, hx, hdx⟩ :=
      exists_hasDerivAt_eq_zero (hmono i.castSucc_lt_succ) P.continuous.continuousOn
        ((hroot i.castSucc).trans (hroot i.succ).symm) (fun x _ => P.hasDerivAt x)
    refine ⟨x, hx.1, hx.2, ?_⟩
    rw [eulerC, eulerStep_derivative]
    exact hdx
  choose b hb using hrol
  refine ⟨b, ⟨?_, ?_, fun i => (hb i).2.2⟩, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hb i.castSucc).2.1.trans (Fin.succ_castSucc i ▸ (hb i.succ).1)
  · intro i
    exact ⟨(hbound i.castSucc).1.trans_lt (hb i).1, (hb i).2.1.trans_le (hbound i.succ).2⟩
  · intro i
    have hmid : ends i.castSucc.succ = a i := by simp [ends]
    exact ⟨hmid ▸ (hb i.castSucc).2.1, hmid ▸ (Fin.succ_castSucc i ▸ (hb i.succ).1)⟩

theorem exists_eulerC_roots (k : ℕ) : ∃ a : Fin k → ℝ, IsEulerRootEnum a := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ⟨?_, ?_, ?_⟩⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨_, ha⟩ := ih
    obtain ⟨b, hb, _⟩ := ha.exists_next
    exact ⟨b, hb⟩

theorem IsEulerRootEnum.roots_eq {k : ℕ} {a : Fin k → ℝ} (ha : IsEulerRootEnum a) :
    (eulerC k).roots = (univ.image a).val := by
  classical
  have hs : (univ.image a).val ≤ (eulerC k).roots := (Multiset.le_iff_subset (univ.image a).nodup).mpr
    fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      exact mem_roots'.mpr ⟨eulerC_ne_zero k, ha.zero i⟩
  symm
  apply Multiset.eq_of_le_of_card_le hs
  change (eulerC k).roots.card ≤ (univ.image a).card
  rw [card_image_of_injective _ ha.strictMono.injective, card_univ, Fintype.card_fin]
  simpa only [eulerC_natDegree] using card_roots' (eulerC k)

/-- Every root is one of the ordered witnesses, including multiplicities. -/
theorem IsEulerRootEnum.mem_roots_iff {k : ℕ} {a : Fin k → ℝ} (ha : IsEulerRootEnum a) {x : ℝ} :
    x ∈ (eulerC k).roots ↔ x ∈ Set.range a := by
  classical
  rw [ha.roots_eq]
  simp

theorem IsEulerRootEnum.eq_nodal {k : ℕ} {a : Fin k → ℝ} (ha : IsEulerRootEnum a) :
    eulerC k = C ((k+1).factorial : ℝ) * Lagrange.nodal univ a := by
  classical
  have hc : ((k+1).factorial : ℝ) ≠ 0 := by positivity
  have hd : (C ((k+1).factorial : ℝ) * Lagrange.nodal univ a).natDegree = k := by
    rw [natDegree_C_mul hc, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hmon : (Lagrange.nodal univ a).Monic := Lagrange.nodal_monic
  have hNz : C ((k+1).factorial : ℝ) * Lagrange.nodal univ a ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) hmon.ne_zero
  apply Polynomial.eq_of_degree_le_of_eval_index_eq _ ha.strictMono.injective.injOn
  · rw [degree_eq_natDegree (eulerC_ne_zero k), eulerC_natDegree, card_univ, Fintype.card_fin]
  · rw [degree_eq_natDegree (eulerC_ne_zero k), degree_eq_natDegree hNz, hd, eulerC_natDegree]
  · rw [eulerC_leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  · intro i hi
    rw [ha.zero i, eval_mul, eval_C, Lagrange.eval_nodal]
    rw [Finset.prod_eq_zero hi (sub_self _), mul_zero]

/-- The increasing list of Cayley Eulerian roots, indexed by its degree. -/
noncomputable def eulerRoot (k : ℕ) : Fin k → ℝ := (exists_eulerC_roots k).choose

theorem isEulerRootEnum_eulerRoot (k : ℕ) : IsEulerRootEnum (eulerRoot k) :=
  (exists_eulerC_roots k).choose_spec

private theorem IsEulerRootEnum.eq {k : ℕ} {a b : Fin k → ℝ}
    (ha : IsEulerRootEnum a) (hb : IsEulerRootEnum b) : a = b := by
  apply (ha.strictMono.range_inj_of_wellFoundedLT hb.strictMono).mp
  ext x
  rw [← ha.mem_roots_iff, ← hb.mem_roots_iff]

/-- Consecutive Cayley Eulerian root lists strictly interlace. -/
theorem eulerRoot_interlaces (k : ℕ) (i : Fin k) :
    eulerRoot (k+1) i.castSucc < eulerRoot k i ∧ eulerRoot k i < eulerRoot (k+1) i.succ := by
  obtain ⟨b, hb, hgap⟩ := (isEulerRootEnum_eulerRoot k).exists_next
  rw [← hb.eq (isEulerRootEnum_eulerRoot (k+1))]
  exact hgap i

#print axioms IsEulerRootEnum.exists_next
#print axioms IsEulerRootEnum.eq_nodal
#print axioms eulerRoot_interlaces

end KiwiLean.Wave56_7
