module

public import KiwiLean.AuditA3Lift
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite translation averaging for monic root sets. -/

@[expose] public section
namespace KiwiLean.AuditA3

open Finset

section Translation

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

private def translated (T : Finset G) (t : G) : Finset G := T.image (· + t)

omit [Fintype G] in
private theorem outsideTranslate_card (S T : Finset G) (t : G) :
    ((translated T t) \ S).card = ∑ a ∈ T, if a+t ∉ S then 1 else 0 := by
  have he : translated T t \ S = (T.filter fun a => a+t ∉ S).image (· + t) := by
    ext x
    simp only [translated, mem_sdiff, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hnot⟩
      exact ⟨a,⟨ha,hnot⟩,rfl⟩
    · rintro ⟨a,⟨ha,hnot⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hnot⟩
  have hinj : Function.Injective (fun a : G => a + t) := (Equiv.addRight t).injective
  rw [he, card_image_of_injective _ hinj, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- An average over translations counts each ordered pair of points once. -/
theorem sum_outsideTranslate_card (S T : Finset G) :
    (∑ t : G, ((T.image (· + t)) \ S).card) = T.card * (Fintype.card G - S.card) := by
  change (∑ t : G, ((translated T t) \ S).card) = _
  simp_rw [outsideTranslate_card]
  rw [sum_comm]
  have h (b : G) : (∑ t : G, if b+t ∉ S then 1 else 0) = Fintype.card G - S.card := by
    calc
      _ = ∑ x : G, if x ∉ S then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)
      _ = (univ \ S).card := by
        rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul, mul_one]
        rfl
      _ = _ := by rw [card_sdiff_of_subset (subset_univ S), card_univ]
  simp_rw [h, sum_const, nsmul_eq_mul]
  rfl

/-- A translate of (T) increases (S) by at least the average number of new points. -/
theorem exists_translate_union_card (S T : Finset G) :
    ∃ t : G, Fintype.card G * S.card + (Fintype.card G-S.card)*T.card ≤
      Fintype.card G * (S ∪ T.image (· + t)).card := by
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset G)
    (fun x => ((T.image (· + x)) \ S).card) ⟨0,mem_univ _⟩
  have havg : T.card*(Fintype.card G-S.card) ≤ Fintype.card G * ((T.image (· + t)) \ S).card := by
    rw [← sum_outsideTranslate_card]
    calc
      _ ≤ ∑ _ : G, ((T.image (· + t)) \ S).card := sum_le_sum ht
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; rfl
  have hcard : (S ∪ T.image (· + t)).card = S.card + ((T.image (· + t)) \ S).card := by
    have he : S ∪ T.image (· + t) = S ∪ ((T.image (· + t)) \ S) := by
      ext x
      simp only [mem_union, mem_sdiff]
      tauto
    rw [he, card_union_of_disjoint disjoint_sdiff]
  refine ⟨t,?_⟩
  rw [hcard, mul_add, Nat.mul_comm (Fintype.card G-S.card) T.card]
  exact Nat.add_le_add_left havg _

end Translation

#print axioms sum_outsideTranslate_card
#print axioms exists_translate_union_card


section Polynomials

open Polynomial

/-- The same finite root set, indexed by residues instead of natural representatives. -/
def rootsResidues (N : ℕ) [NeZero N] (f : ℤ[X]) : Finset (ZMod N) :=
  univ.filter fun x => f.eval₂ (Int.castRingHom (ZMod N)) x = 0

private theorem eval₂_residue_val {N : ℕ} [NeZero N] (f : ℤ[X]) (x : ZMod N) :
    f.eval₂ (Int.castRingHom (ZMod N)) x = ((f.eval (x.val : ℤ) : ℤ) : ZMod N) := by
  have he := Polynomial.eval₂_at_intCast (p := f) (Int.castRingHom (ZMod N)) (x.val : ℤ)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.coe_castRingHom] using he

theorem rootsResidues_card (p k : ℕ) [NeZero (p^k)] (f : ℤ[X]) :
    (rootsResidues (p^k) f).card = rootCount p k f := by
  have he : (rootsResidues (p^k) f).image ZMod.val = rootsMod p k f := by
    ext x
    rw [mem_image, rootsMod, mem_filter, mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have he := (mem_filter.mp ha).2
      rw [eval₂_residue_val, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at he
      exact ⟨ZMod.val_lt a,he⟩
    · rintro ⟨hx,hf⟩
      let a := (x : ZMod (p^k))
      have haval : a.val = x := ZMod.val_natCast_of_lt hx
      refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,haval⟩
      rw [eval₂_residue_val, haval, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      exact hf
  rw [rootCount, ← he, card_image_of_injective _ (ZMod.val_injective (p^k))]

private theorem translate_product_roots {N : ℕ} [NeZero N] (f g : ℤ[X]) (t : ZMod N) :
    rootsResidues N f ∪ (rootsResidues N g).image (· + t) ⊆
      rootsResidues N (f * g.comp (X - C (t.val : ℤ))) := by
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp hx with hx | hx
  · exact eval₂_mul_eq_zero_of_left _ _ _ (mem_filter.mp hx).2
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply eval₂_mul_eq_zero_of_right _ _ _
    rw [eval₂_comp, eval₂_sub, eval₂_X, eval₂_C]
    change g.eval₂ (Int.castRingHom (ZMod N)) (y + t - ((t.val : ℤ) : ZMod N)) = 0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel_right]
    exact (mem_filter.mp hy).2

/-- Division-free product bound for multiplication after one root set is translated. -/
theorem product_count_bound (p k : ℕ) (hp : 0 < p) {f g : ℤ[X]}
    (hf : f.Monic) (hg : g.Monic) :
    p^k * rootCount p k f + (p^k - rootCount p k f) * rootCount p k g ≤
      p^k * maxRoots p (f.natDegree + g.natDegree) k := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne'⟩
  obtain ⟨t,h⟩ := exists_translate_union_card (rootsResidues (p^k) f) (rootsResidues (p^k) g)
  rw [ZMod.card, rootsResidues_card p k f, rootsResidues_card p k g] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply (card_le_card (translate_product_roots f g t)).trans
  rw [rootsResidues_card p k]
  apply rootCount_le_maxRoots
  · exact hf.mul (hg.comp_X_sub_C _)
  · rw [hf.natDegree_mul (hg.comp_X_sub_C _), natDegree_comp, natDegree_X_sub_C, mul_one]

end Polynomials

#print axioms product_count_bound


section Mass

open Polynomial

theorem mass_at_zero (p d : ℕ) : mass p d 0 = 1 := by
  obtain ⟨f,_,_,hf⟩ := maxRoots_attained p d 0
  rw [mass, ← hf]
  simp [rootCount, rootsMod, range_one]

/-- Extend the mass to negative precisions by evaluating at precision zero. -/
noncomputable def clippedMass (p d : ℕ) (t : ℤ) : ℚ := mass p d t.toNat

theorem clippedMass_nonpos (p d : ℕ) {t : ℤ} (ht : t ≤ 0) :
    clippedMass p d t = 1 := by
  rw [clippedMass, show t.toNat = 0 by omega, mass_at_zero]

theorem clippedMass_sub_nat (p d t a : ℕ) :
    clippedMass p d ((t : ℤ) - a) = mass p d (t-a) := by
  rw [clippedMass, show ((t : ℤ) - a).toNat = t-a by omega]

theorem mass_positive (p d k : ℕ) (hp : 0 < p) (hd : 0 < d) :
    0 < mass p d k := by
  have h0 : 0 ∈ rootsMod p k (X^d) := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (pow_pos hp _), by simp [Nat.ne_of_gt hd]⟩
  have hcount : 0 < rootCount p k (X^d) := card_pos.mpr ⟨0,h0⟩
  have hm := hcount.trans_le (rootCount_le_maxRoots p d k (X^d) (monic_X_pow _) (natDegree_X_pow _))
  rw [mass]
  exact div_pos (by exact_mod_cast hm) (pow_pos (by exact_mod_cast hp) _)

theorem mass_antitone (p d : ℕ) (hp : 0 < p) : Antitone (mass p d) := by
  intro s t hst
  obtain ⟨f,hfm,hfd,hf⟩ := maxRoots_attained p d t
  have hcount : maxRoots p d t ≤ p^(t-s) * maxRoots p d s := by
    rw [← hf]
    calc
      rootCount p t f ≤ ((range (p^t)).filter fun x : ℕ => (p:ℤ)^s ∣ f.eval (x:ℤ)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hroot⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, (pow_dvd_pow _ hst).trans hroot⟩
      _ = p^(t-s) * rootCount p s f := count_lift p s t hst hp f
      _ ≤ p^(t-s) * maxRoots p d s := Nat.mul_le_mul_left _ (rootCount_le_maxRoots p d s f hfm hfd)
  have hpq : 0 < (p:ℚ) := by exact_mod_cast hp
  have hcountQ : (maxRoots p d t : ℚ) ≤ (p:ℚ)^(t-s) * (maxRoots p d s : ℚ) := by
    exact_mod_cast hcount
  rw [mass, mass]
  apply (div_le_div_iff₀ (pow_pos hpq _) (pow_pos hpq _)).mpr
  calc
    _ ≤ ((p:ℚ)^(t-s) * maxRoots p d s) * (p:ℚ)^s := mul_le_mul_of_nonneg_right hcountQ (by positivity)
    _ = (maxRoots p d s : ℚ) * (p:ℚ)^t := by rw [mul_comm ((p:ℚ)^(t-s)), mul_assoc, ← pow_add, Nat.sub_add_cancel hst]

theorem clippedMass_antitone (p d : ℕ) (hp : 0 < p) : Antitone (clippedMass p d) :=
  fun _ _ hst => mass_antitone p d hp (Int.toNat_le_toNat hst)

/-- Fraction form of the translated-product bound at a common precision. -/
theorem mass_product_same (p e q k : ℕ) (hp : 0 < p) :
    mass p e k + (1 - mass p e k) * mass p q k ≤ mass p (e+q) k := by
  obtain ⟨f,hfm,hfe,hf⟩ := maxRoots_attained p e k
  obtain ⟨g,hgm,hgq,hg⟩ := maxRoots_attained p q k
  have h := product_count_bound p k hp hfm hgm
  rw [hfe,hgq,hf,hg] at h
  have hN : rootCount p k f ≤ p^k := rootCount_le _ _ _
  rw [hf] at hN
  let N : ℚ := (p:ℚ)^k
  have hNpos : 0 < N := pow_pos (by exact_mod_cast hp) _
  have hc : N * (maxRoots p e k : ℚ) +
      (N-(maxRoots p e k : ℚ))*(maxRoots p q k : ℚ) ≤ N * (maxRoots p (e+q) k : ℚ) := by
    have hcast := Nat.cast_le (α := ℚ).mpr h
    push_cast [Nat.cast_sub hN] at hcast
    exact hcast
  unfold mass
  change (maxRoots p e k : ℚ)/N +
      (1-(maxRoots p e k : ℚ)/N)*((maxRoots p q k : ℚ)/N) ≤ (maxRoots p (e+q) k : ℚ)/N
  have he : (maxRoots p e k : ℚ)/N +
      (1-(maxRoots p e k : ℚ)/N)*((maxRoots p q k : ℚ)/N) =
        (N * (maxRoots p e k : ℚ) + (N-maxRoots p e k)*(maxRoots p q k : ℚ))/(N*N) := by
    field_simp [hNpos.ne']
  have he' : (maxRoots p (e+q) k : ℚ)/N =
      (N*(maxRoots p (e+q) k : ℚ))/(N*N) := by
    field_simp [hNpos.ne']
  rw [he,he']
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- Translation also gives the mixed-precision product bound. -/
theorem mass_product (p : ℕ) (hp : 0 < p) {e q k t : ℕ} (hkt : k ≤ t) :
    mass p e t + (1 - mass p e t) * mass p q k ≤ mass p (e+q) k := by
  have he := mass_antitone p e hp hkt
  have hq := mass_le_one p q k hp
  calc
    _ ≤ mass p e k + (1-mass p e k)*mass p q k := by
      have h := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hq)
      linarith
    _ ≤ _ := mass_product_same p e q k hp

end Mass

#print axioms mass_at_zero
#print axioms mass_antitone
#print axioms mass_product

end KiwiLean.AuditA3
