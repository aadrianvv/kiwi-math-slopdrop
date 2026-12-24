module

public import KiwiLean.P16a.QuantileManyDensity

/-! Lift a rectangle of two selected primes to a prime-support witness. -/
@[expose] public section
namespace KiwiLean.P16a.DenseMany
open Finset Real Filter QuantileMany

variable {s n R v : ℕ} {A B : Finset ℕ} {X U : ℝ} {p : ℕ → Fin 2 → ℕ}

theorem witness (hA : A ⊆ Icc 1 n) (hBA : B ⊆ A)
    (ht : ∀ x ∈ B, Record x v (p x) X)
    (hc : ∀ x ∈ A, x.primeFactors.card + s + R/s + 1 ≤ R)
    (hs : 2 ≤ s) {T : Fin 2 → Finset ℕ}
    (h₀ : (T 0).card = s) (h₁ : (T 1).card = R/s+1)
    (hsub : Fintype.piFinset T ⊆ B.image p) :
    Witness A R := by
  let C := B.filter fun x => p x ∈ Fintype.piFinset T
  have hh : Fintype.piFinset T ⊆ C.image p := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hz)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hcard : R+1 ≤ C.card := by
    have hu := (card_le_card hh).trans card_image_le
    rw [Fintype.card_piFinset,Fin.prod_univ_two,h₀,h₁] at hu
    exact (Nat.lt_mul_div_succ R (by omega : 0 < s)).trans_le hu
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < C.card by omega)
  have hCB : C ⊆ B := filter_subset _ _
  have hx₀ (x) (hx : x ∈ C) : x ≠ 0 :=
    (show 0 < x from (mem_Icc.mp (hA (hBA (hCB hx)))).1).ne'
  have hu : v.primeFactors.card ≤ r.primeFactors.card := by
    rw [(ht r (hCB hr)).factors (hx₀ r hr)]
    exact card_le_card subset_union_left
  have hsmall : C.biUnion Nat.primeFactors ⊆ v.primeFactors ∪ (T 0 ∪ T 1) := by
    refine biUnion_subset.mpr fun x hx => ?_
    rw [(ht x (hCB hx)).factors (hx₀ x hx)]
    refine union_subset_union Subset.rfl ?_
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi := Fintype.mem_piFinset.mp (mem_filter.mp hx).2 i
    fin_cases i
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hcard
  refine witness_iff.mpr ⟨Z,hZ.trans (hCB.trans hBA),hz,?_⟩
  apply le_trans (card_le_card ((biUnion_subset_biUnion_of_subset_left _ hZ).trans hsmall))
  have := card_union_le v.primeFactors (T 0 ∪ T 1)
  have := card_union_le (T 0) (T 1)
  have := hc r (hBA (hCB hr))
  omega

lemma density_cost {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hL : 1 ≤ log n) (hJ : 64 ≤ log (log n))
    (hu : U = log ((n:ℝ)/t)) (hl : 4*log (log n) ≤ U) :
    exp (-2*U) * (4*log n)^2 * n ≤ (t:ℝ)/4 := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht.trans htn)
  have h₁ : 64 * (log n)^2 ≤ exp U := by
    have hc : log 64 ≤ 63 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]
    rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith
  have he : exp U * (t:ℝ) = n := by
    rw [hu,exp_log (by positivity),div_mul_cancel₀ _ ht'.ne']
  have hh := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ exp (-2*U) * (n:ℝ))
  have he' : exp (-2*U) * (n:ℝ) * exp U = t := by
    calc
      _ = exp (-2*U) * (exp U * t) * exp U := by rw [he]
      _ = exp (-2*U+U+U)*t := by rw [exp_add,exp_add]; ring
      _ = t := by rw [show -2*U+U+U = 0 by ring,exp_zero,one_mul]
  linarith only [hh,he']

lemma rectangle_cost (hs : 2 ≤ s) (hu : 1 ≤ U) (hR : (R:ℝ) ≤ 10*U)
    {S : Fin 2 → Finset ℕ} (hl : ∀ i, exp (10*(s:ℝ)*U)/2 ≤ (S i).card) :
    (s:ℝ)^2 / (S 0).card + ((R/s+1:ℕ):ℝ) / (S 1).card < exp (-2*U)^s := by
  have hp : 0 < exp (10*(s:ℝ)*U)/2 := by positivity
  apply lt_of_le_of_lt (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) hp (hl 0))
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (hl 1)))
  rw [← add_div,div_lt_iff₀ hp,← exp_nat_mul,← mul_div_assoc,← exp_add]
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hu' : 1 ≤ U^2 := one_le_pow₀ hu
  have hc : ((R/s+1:ℕ):ℝ) ≤ 10*U+1 := by
    rw [Nat.cast_add_one]
    exact add_le_add_left (((Nat.cast_le (α := ℝ)).mpr (Nat.div_le_self R s)).trans hR) _
  let a := 4*(s:ℝ)*U
  have ha : 0 < a := by unfold a; positivity
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ a+1) (add_one_le_exp a) 2
  rw [show (s:ℝ)*(-2*U)+10*s*U = a+a by unfold a; ring,exp_add,← sq]
  have h₁ : (s:ℝ)^2 ≤ (s:ℝ)^2*U^2 := le_mul_of_one_le_right (sq_nonneg _) hu'
  have h₂ : 4*U ≤ (s:ℝ)^2*U^2 :=
    mul_le_mul (by nlinarith) (by nlinarith) (by linarith) (sq_nonneg _)
  unfold a at *
  linarith only [hc,he,h₁,h₂,hu,ha]

end KiwiLean.P16a.DenseMany
