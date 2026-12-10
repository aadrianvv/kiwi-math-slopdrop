module

public import Mathlib.Algebra.Polynomial.Div
public import KiwiLean.AuditA3Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Multiplicity

/-! Split-root domination over integers by a finite ordering of the roots. -/

@[expose] public section
namespace KiwiLean.AuditA3

open Polynomial

/-- The monic polynomial with the listed integer roots, with repetitions allowed. -/
noncomputable def splitPolynomial (L : List ℤ) : Polynomial ℤ :=
  (L.map (fun a => X - C a)).prod

@[simp] theorem splitPolynomial_nil : splitPolynomial [] = 1 := rfl

@[simp] theorem splitPolynomial_cons (a : ℤ) (L : List ℤ) :
    splitPolynomial (a::L) = (X - C a) * splitPolynomial L := rfl

theorem monic_splitPolynomial (L : List ℤ) : (splitPolynomial L).Monic := by
  induction L with
  | nil => exact monic_one
  | cons a L ih => exact (monic_X_sub_C a).mul ih

@[simp] theorem natDegree_splitPolynomial (L : List ℤ) :
    (splitPolynomial L).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [splitPolynomial_cons, (monic_X_sub_C a).natDegree_mul (monic_splitPolynomial L),
        natDegree_X_sub_C, ih, List.length_cons, Nat.add_comm]

@[simp] theorem eval_splitPolynomial (x : ℤ) (L : List ℤ) :
    (splitPolynomial L).eval x = (L.map (fun a => x-a)).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [splitPolynomial_cons, eval_mul, eval_sub, eval_X, eval_C,
      ih, List.map_cons, List.prod_cons]

private theorem quotient_eval (f : Polynomial ℤ) (x a : ℤ) :
    f.eval a + (x-a)*(f /ₘ (X-C a)).eval x = f.eval x := by
  have he := congrArg (Polynomial.eval x) (modByMonic_add_div f (X-C a))
  simpa only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X] using he

private theorem weighted_split_domination {p k : ℕ} (hp : p.Prime)
    (S : Finset ℤ) (hS : S.Nonempty) :
    ∀ d (f : Polynomial ℤ), f.natDegree = d → f.Monic →
      ∀ w : ℤ → ℤ, (∀ x ∈ S, (p:ℤ)^k ∣ w x * f.eval x) →
        ∃ L : List ℤ, L.length = d ∧
          ∀ x ∈ S, (p:ℤ)^k ∣ w x * (splitPolynomial L).eval x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hdeg hf w hroots
    by_cases hd : d = 0
    · have h1 := eq_one_of_monic_natDegree_zero hf (hdeg.trans hd)
      exact ⟨[],hd.symm,by simpa only [splitPolynomial_nil,h1] using hroots⟩
    · have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
      obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun x => emultiplicity (p:ℤ) (w x)) hS
      let q := f /ₘ (X - C a)
      have hdegQ : q.natDegree = d-1 := by
        change (f /ₘ (X-C a)).natDegree = d-1
        rw [natDegree_divByMonic f (monic_X_sub_C a),natDegree_X_sub_C,hdeg]
      have hdegree : (X - C a : Polynomial ℤ).degree ≤ f.degree := by
        rw [degree_X_sub_C, degree_eq_natDegree hf.ne_zero, hdeg]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      have hq : q.Monic := by
        change (f /ₘ (X - C a)).leadingCoeff = 1
        rw [leadingCoeff_divByMonic_of_monic (monic_X_sub_C a) hdegree, hf.leadingCoeff]
      let u (x : ℤ) := w x * (x - a)
      have hqroots : ∀ x ∈ S, (p:ℤ)^k ∣ u x * q.eval x := by
        intro x hx
        have hconst : (p:ℤ)^k ∣ w x * f.eval a := by
          have he := pow_dvd_iff_le_emultiplicity.mp (hroots a ha)
          apply pow_dvd_iff_le_emultiplicity.mpr
          rw [emultiplicity_mul hp'] at he ⊢
          exact he.trans (add_le_add_left (hmin x hx) _)
        have hdiff := dvd_sub (hroots x hx) hconst
        have hval : f.eval a + (x-a)*q.eval x = f.eval x := quotient_eval f x a
        rwa [← hval, mul_add, add_sub_cancel_left, ← mul_assoc] at hdiff
      obtain ⟨L,hL,hrootL⟩ := ih (d-1) (by omega) q hdegQ hq u hqroots
      refine ⟨a::L,by rw [List.length_cons,hL]; omega, fun x hx => ?_⟩
      simpa only [splitPolynomial_cons, eval_mul, eval_sub, eval_X, eval_C, u, mul_assoc] using
        hrootL x hx

/-- Every monic integer polynomial's root set on a finite sample is
contained in that of a split monic polynomial of the same degree. -/
theorem exists_split_domination_finset {p k : ℕ} (hp : p.Prime)
    (S : Finset ℤ) (f : Polynomial ℤ) (hf : f.Monic)
    (hroots : ∀ x ∈ S, (p:ℤ)^k ∣ f.eval x) :
    ∃ L : List ℤ, L.length = f.natDegree ∧
      ∀ x ∈ S, (p:ℤ)^k ∣ (splitPolynomial L).eval x := by
  by_cases hS : S.Nonempty
  · obtain ⟨L,hl,h⟩ := weighted_split_domination hp S hS _ f rfl hf (fun _ => 1)
      (fun x hx => by simpa only [one_mul] using hroots x hx)
    exact ⟨L,hl,fun x hx => by simpa only [one_mul] using h x hx⟩
  · refine ⟨List.replicate f.natDegree 0,List.length_replicate, fun x hx => ?_⟩
    exact (hS ⟨x,hx⟩).elim

#print axioms exists_split_domination_finset

/-- The same-degree split polynomial contains all roots modulo the prime power. -/
theorem split_rootsMod_dominate {p k : ℕ} (hp : p.Prime) (f : Polynomial ℤ)
    (hf : f.Monic) :
    ∃ L : List ℤ, L.length = f.natDegree ∧
      rootsMod p k f ⊆ rootsMod p k (splitPolynomial L) := by
  let S := (rootsMod p k f).image Int.ofNat
  have hS : ∀ x ∈ S, (p:ℤ)^k ∣ f.eval x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨L,hL,h⟩ := exists_split_domination_finset hp S f hf hS
  refine ⟨L,hL,fun i hi => ?_⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    h (i : ℤ) (Finset.mem_image_of_mem _ hi)⟩

/-- The exact maximum root count is achieved by an integer split polynomial. -/
theorem maxRoots_attained_split {p : ℕ} (hp : p.Prime) (d k : ℕ) :
    ∃ L : List ℤ, L.length = d ∧
      rootCount p k (splitPolynomial L) = maxRoots p d k := by
  obtain ⟨f,hf,hd,hmax⟩ := maxRoots_attained p d k
  obtain ⟨L,hL,hdom⟩ := split_rootsMod_dominate (k := k) hp f hf
  have hlen := hL.trans hd
  have hdeg : (splitPolynomial L).natDegree = d := (natDegree_splitPolynomial L).trans hlen
  refine ⟨L, hlen, le_antisymm
    (rootCount_le_maxRoots p d k _ (monic_splitPolynomial L) hdeg) ?_⟩
  rw [← hmax]
  exact Finset.card_le_card hdom

private theorem eval_dvd_iff_of_dvd_sub (f : Polynomial ℤ) {m x y : ℤ}
    (h : m ∣ x-y) : (m ∣ f.eval x) ↔ (m ∣ f.eval y) := by
  have hdiff := h.trans (sub_dvd_eval_sub x y f)
  exact ⟨fun hx => by simpa only [sub_sub_cancel] using dvd_sub hx hdiff,
    fun hy => by simpa only [sub_add_cancel] using dvd_add hdiff hy⟩

/-- Split domination also holds for every integer input, through its
canonical representative modulo the prime power. -/
theorem exists_split_domination {p k : ℕ} (hp : p.Prime) (f : Polynomial ℤ)
    (hf : f.Monic) :
    ∃ L : List ℤ, L.length = f.natDegree ∧ ∀ x : ℤ,
      (p:ℤ)^k ∣ f.eval x → (p:ℤ)^k ∣ (splitPolynomial L).eval x := by
  obtain ⟨L,hL,h⟩ := split_rootsMod_dominate (k := k) hp f hf
  refine ⟨L,hL,fun x hx => ?_⟩
  let m := (p:ℤ)^k
  have hm : 0 < m := pow_pos (by exact_mod_cast hp.pos) _
  let i := x % m
  have hi : 0 ≤ i := Int.emod_nonneg x hm.ne'
  have hic : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  have hib : i.toNat < p^k := by
    rw [Int.toNat_lt hi, Nat.cast_pow]
    exact Int.emod_lt_of_pos x hm
  have hdx : (p:ℤ)^k ∣ x-(i.toNat : ℤ) := by
    rw [hic]
    exact Int.dvd_self_sub_emod
  have hiRoot : i.toNat ∈ rootsMod p k f :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hib,(eval_dvd_iff_of_dvd_sub f hdx).mp hx⟩
  exact (eval_dvd_iff_of_dvd_sub (splitPolynomial L) hdx).mpr
    (Finset.mem_filter.mp (h hiRoot)).2

#print axioms split_rootsMod_dominate
#print axioms maxRoots_attained_split
#print axioms exists_split_domination

end KiwiLean.AuditA3
