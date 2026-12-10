module

public import KiwiLean.Wave50_8ExactReindex
public import KiwiLean.Wave50_8TurnCases
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-! Exact Möbius cancellation for descent sets supported at the two ends. -/

@[expose] public section
namespace KiwiLean.Wave50_8

open Equiv Finset Wave50_8DivisorLimit
open scoped ArithmeticFunction.Moebius

/-- Sign of the class of a permutation having only cycles of length d. -/
def classSign (n d : ℕ) : ℤ := (-1) ^ (n + n / d)

private theorem moebius_sum {n : ℕ} (hn : n ≠ 1) : ∑ d ∈ n.divisors, μ d = 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  simp [hn]

private theorem even_divisors_mul_two (m : ℕ) :
    ((2*m).divisors.filter Even) = m.divisors.image (fun d => 2*d) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨⟨hd, hm⟩, ⟨q, hq⟩⟩
    have he : d = 2*q := by omega
    refine ⟨q, ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_, by omega⟩, he.symm⟩
    rwa [← he]
  · rintro ⟨q, ⟨hq, hm⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left 2 hq, by omega⟩, ⟨q, by omega⟩⟩

private theorem moebius_even_divisors {m : ℕ} (hm : Odd m) (hm1 : m ≠ 1) :
    ∑ d ∈ (2*m).divisors.filter Even, μ d = 0 := by
  rw [even_divisors_mul_two, sum_image (fun x _ y _ he => by omega)]
  have he : ∑ d ∈ m.divisors, μ (2*d) = ∑ d ∈ m.divisors, -(μ d) := by
    apply sum_congr rfl
    intro d hd
    have hodd : Odd d := hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hodd.coprime_two_left,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
  rw [he, sum_neg_distrib, moebius_sum hm1, neg_zero]

private theorem even_of_mul_even_of_odd_right {a b : ℕ} (h : Even (a*b)) (hb : Odd b) : Even a := by
  rcases Nat.even_or_odd a with ha | ha
  · exact ha
  · exact (Nat.not_even_iff_odd.mpr (ha.mul hb) h).elim

private theorem four_dvd_mul_of_even {a b : ℕ} (ha : Even a) (hb : Even b) : 4 ∣ a*b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x*y, by rw [hx,hy]; ring⟩

private theorem sum_signed_of_odd {n : ℕ} (hn : Odd n) :
    ∑ d ∈ n.divisors, μ d * classSign n d = ∑ d ∈ n.divisors, μ d := by
  apply sum_congr rfl
  intro d hd
  have hq : Odd (n/d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [classSign, (hn.add_odd hq).neg_one_pow, mul_one]

private theorem sum_signed_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    ∑ d ∈ n.divisors, μ d * classSign n d = ∑ d ∈ n.divisors, μ d := by
  apply sum_congr rfl
  intro d hd
  by_cases hfree : Squarefree d
  · have hn2 : Even n := even_iff_two_dvd.mpr ((by decide : (2:ℕ) ∣ 4).trans hn)
    have hq : Even (n/d) := by
      rcases Nat.even_or_odd (n/d) with he | ho
      · exact he
      · have hc : Nat.Coprime 4 (n/d) := by
          simpa using ho.coprime_two_left.pow_left 2
        have hd4 : 4 ∣ d := hc.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)])
        exact ((Nat.squarefree_iff_prime_squarefree.mp hfree) 2 Nat.prime_two hd4).elim
    rw [classSign, (hn2.add hq).neg_one_pow, mul_one]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hfree, zero_mul]

private theorem sign_twice_odd {m d : ℕ} (hm : Odd m) (hd : d ∣ 2*m) :
    classSign (2*m) d = if Even d then -1 else 1 := by
  have hn : Even (2*m) := even_iff_two_dvd.mpr (dvd_mul_right 2 m)
  have hprod : d*((2*m)/d) = 2*m := Nat.mul_div_cancel' hd
  by_cases he : Even d
  · have hq : Odd ((2*m)/d) := by
      rcases Nat.even_or_odd ((2*m)/d) with hqe | hqo
      · have h4 := four_dvd_mul_of_even he hqe
        rw [hprod] at h4
        obtain ⟨a,ha⟩ := h4
        exact (Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr ⟨a, by omega⟩)).elim
      · exact hqo
    rw [classSign, ite_eq_left he, (hn.add_odd hq).neg_one_pow]
  · have hq : Even ((2*m)/d) := even_of_mul_even_of_odd_right
      (by rw [mul_comm, hprod]; exact hn) (Nat.not_even_iff_odd.mp he)
    rw [classSign, ite_eq_right he, (hn.add hq).neg_one_pow]

/-- Möbius cancellation on the full divisor sum for the sign-twisted class values. -/
theorem signed_moebius_sum {n : ℕ} (hn : 2 < n) :
    ∑ d ∈ n.divisors, μ d * classSign n d = 0 := by
  rcases Nat.even_or_odd n with hEven | hOdd
  · obtain ⟨m, hm⟩ := hEven
    obtain rfl : n = 2*m := by omega
    rcases Nat.even_or_odd m with hme | hmo
    · rw [sum_signed_of_four_dvd, moebius_sum (by omega)]
      obtain ⟨k,hk⟩ := hme
      exact ⟨k, by omega⟩
    · let D := (2*m).divisors
      have hcombine := sum_filter_add_sum_filter_not D Even (fun d => μ d)
      have hzero : ∑ d ∈ D.filter Even, μ d = 0 := moebius_even_divisors hmo (by omega)
      have hoddzero : ∑ d ∈ D.filter (fun x => ¬Even x), μ d = 0 := by
        rw [hzero, zero_add, moebius_sum (by omega)] at hcombine
        exact hcombine
      rw [← sum_filter_add_sum_filter_not D Even (fun d => μ d * classSign (2*m) d)]
      have hE : ∑ d ∈ D.filter Even, μ d * classSign (2*m) d = 0 := by
        trans ∑ d ∈ D.filter Even, -(μ d)
        · apply sum_congr rfl
          intro d hd
          obtain ⟨hd, hE⟩ := mem_filter.mp hd
          rw [sign_twice_odd hmo (Nat.dvd_of_mem_divisors hd), ite_eq_left hE, mul_neg_one]
        · rw [sum_neg_distrib, hzero, neg_zero]
      have hO : ∑ d ∈ D.filter (fun x => ¬Even x), μ d * classSign (2*m) d = 0 := by
        trans ∑ d ∈ D.filter (fun x => ¬Even x), μ d
        · apply sum_congr rfl
          intro d hd
          obtain ⟨hd, hO⟩ := mem_filter.mp hd
          rw [sign_twice_odd hmo (Nat.dvd_of_mem_divisors hd), ite_eq_right hO, mul_one]
        · exact hoddzero
      rw [hE, hO, zero_add]
  · rw [sum_signed_of_odd hOdd, moebius_sum (by omega)]

/-- The signed Möbius weight with optional tensor by the sign character. -/
def weight (transpose : Bool) (n d : ℕ) : ℤ :=
  μ d * (if transpose then classSign n d else 1)

theorem sum_weight_nontrivial (transpose : Bool) {n : ℕ} (hn : 2 < n) :
    ∑ d ∈ n.divisors.erase 1, weight transpose n d = -1 := by
  have hs : ∑ d ∈ n.divisors, weight transpose n d = 0 := by
    cases transpose
    · simpa [weight] using moebius_sum (n := n) (by omega)
    · simpa only [weight, ite_true] using signed_moebius_sum hn
  have h1 : weight transpose n 1 = 1 := by
    cases transpose <;> simp [weight, classSign]
  rw [sum_erase_eq_sub (Nat.one_mem_divisors.mpr (by omega)), hs, h1, zero_sub]

theorem abs_weight_two (transpose : Bool) (n : ℕ) : |weight transpose n 2| = 1 := by
  cases transpose <;>
    simp [weight, classSign, ArithmeticFunction.moebius_apply_prime Nat.prime_two, abs_pow]

/-- A fringe cut set or its complement among the legal internal cut positions. -/
def orientedCuts (flip : Bool) (n : ℕ) (D : Finset ℕ) : Finset ℕ :=
  if flip then Ico 1 n \ D else D

theorem orientedCuts_subset {flip : Bool} {n : ℕ} {D : Finset ℕ} (hD : D ⊆ Ico 1 n) :
    orientedCuts flip n D ⊆ Ico 1 n := by
  cases flip <;> simp [orientedCuts, hD, sdiff_subset]

theorem beta_orientedCuts (flip : Bool) (n : ℕ) (D : Finset ℕ)
    (hD : D ⊆ Ico 1 n) : beta n (orientedCuts flip n D) = beta n D := by
  cases flip with
  | false => rfl
  | true => exact beta_cutComplement hD

/-- Only the identity has no descents. -/
theorem beta_empty (n : ℕ) : beta n ∅ = 1 := by
  have hstrict (p : Perm (Fin n)) (hp : HasCuts (· ∈ (∅ : Finset ℕ)) p) :
      StrictMono p := by
    cases n with
    | zero => exact fun x => Fin.elim0 x
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have he : ¬ p i.succ < p i.castSucc := fun hh => by
        have hm := (hp i.castSucc i.succ rfl).mp hh
        simp at hm
      apply lt_of_le_of_ne (le_of_not_gt he)
      intro hh
      have heq := congrArg Fin.val (p.injective hh)
      simp at heq
  have hid : HasCuts (· ∈ (∅ : Finset ℕ)) (Equiv.refl (Fin n)) := by
    intro i j hij
    simp only [Equiv.refl_apply, notMem_empty, iff_false]
    change ¬ j.val < i.val
    omega
  unfold beta
  let : Unique {p : Perm (Fin n) // HasCuts (· ∈ (∅ : Finset ℕ)) p} :=
    { default := ⟨Equiv.refl _, hid⟩
      uniq p := Subtype.ext (Equiv.ext (congrFun (hstrict p.val p.property).eq_id)) }
  exact Nat.card_unique

theorem beta_full (n : ℕ) : beta n (Ico 1 n) = 1 := by
  have h := beta_cutComplement (m := n) (I := ∅) (empty_subset (Ico 1 n))
  simpa [cutComplement, beta_empty] using h

/-- The unnormalized, signed cycle-count error. -/
noncomputable def signedError (n : ℕ) (I : Finset ℕ) : ℤ :=
  (n : ℤ) * (betaCycle n I : ℤ) - (beta n I : ℤ)

private theorem signedError_divisors {n : ℕ} (hn : 0 < n) {I : Finset ℕ}
    (hI : I ⊆ Ico 1 n) :
    signedError n I = ∑ d ∈ n.divisors.erase 1,
      μ d * (-1 : ℤ) ^ (I.card - (scaledCuts d I).card) * (beta (n / d) (scaledCuts d I) : ℤ) := by
  have h := Wave50_8ExactReindex.exact_cut_error_identity hn I fun J hJ =>
    Wave50_8Necklace.contained_Cycle_identity hn J fun x hx => by
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hI (hJ hx))
      exact ⟨by omega, hhi⟩
  rw [Wave50_8ExactReindex.exactCycleCount_eq_betaCycle hI,
    Wave50_8ExactReindex.exactCount_eq_beta hI] at h
  rw [signedError, h]
  apply sum_congr rfl
  intro d hd
  have hdn := mem_of_mem_erase hd
  have hsmall : scaledCuts d I ⊆ Ico 1 (n/d) := by
    rw [scaledCuts_eq_filter hI (Nat.pos_of_mem_divisors hdn).ne' (Nat.dvd_of_mem_divisors hdn)]
    exact filter_subset _ _
  rw [Wave50_8ExactReindex.discardedSign,
    show Wave50_8ExactReindex.scaledCuts d I = scaledCuts d I from rfl,
    Wave50_8ExactReindex.exactCount_eq_beta hsmall]

private theorem scaledCuts_oriented (flip : Bool) {n d : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Ico 1 n) (hd : d ≠ 0) (hdvd : d ∣ n) :
    scaledCuts d (orientedCuts flip n D) = orientedCuts flip (n/d) (scaledCuts d D) := by
  cases flip with
  | false => rfl
  | true => exact scaledCuts_cutComplement hD hd hdvd

private theorem scaledCuts_card_le_card (d : ℕ) (I : Finset ℕ) :
    (scaledCuts d I).card ≤ I.card :=
  card_image_le.trans (card_filter_le _ _)

private theorem oriented_sign (flip : Bool) {n d : ℕ} {D : Finset ℕ} (hn : 0 < n)
    (hD : D ⊆ Ico 1 n) (hd : d ≠ 0) (hdvd : d ∣ n) :
    (-1 : ℤ) ^ ((orientedCuts flip n D).card - (scaledCuts d (orientedCuts flip n D)).card) =
      (if flip then classSign n d else 1) * (-1 : ℤ) ^ (D.card - (scaledCuts d D).card) := by
  cases flip with
  | false => simp [orientedCuts]
  | true =>
    let K := scaledCuts d D
    have hK : K ⊆ Ico 1 (n/d) := by
      rw [show K = scaledCuts d D from rfl, scaledCuts_eq_filter hD hd hdvd]
      exact filter_subset _ _
    have hcard₁ : (Ico 1 n \ D).card = n - 1 - D.card := by
      rw [card_sdiff_of_subset hD, Nat.card_Ico]
    have hcard₂ : (Ico 1 (n/d) \ K).card = n/d - 1 - K.card := by
      rw [card_sdiff_of_subset hK, Nat.card_Ico]
    have hle₁ : K.card ≤ D.card := scaledCuts_card_le_card d D
    have hle₂ : (Ico 1 (n/d) \ K).card ≤ (Ico 1 n \ D).card := by
      have h := scaledCuts_card_le_card d (orientedCuts true n D)
      rw [scaledCuts_oriented true hD hd hdvd] at h
      exact h
    have hle₃ : D.card ≤ n-1 := by
      simpa only [Nat.card_Ico] using card_le_card hD
    have hle₄ : K.card ≤ n/d-1 := by
      simpa only [Nat.card_Ico] using card_le_card hK
    have hq : 1 ≤ n/d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd)
    have hexponent :
        n + n/d + (D.card - K.card) =
          ((Ico 1 n \ D).card - (Ico 1 (n/d) \ K).card) + 2 * (n/d + (D.card - K.card)) := by
      omega
    rw [scaledCuts_oriented true hD hd hdvd]
    change (-1 : ℤ)^((Ico 1 n \ D).card - (Ico 1 (n/d) \ K).card) =
      (-1 : ℤ)^(n+n/d) * (-1 : ℤ)^(D.card - K.card)
    rw [← pow_add, hexponent, pow_add, pow_mul]
    norm_num

private theorem split_sign {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a-b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  rw [← pow_add, show a+b = (a-b)+2*b by omega, pow_add, pow_mul]
  norm_num

private theorem signedError_oriented (flip : Bool) {n : ℕ} (hn : 0 < n) {D : Finset ℕ}
    (hD : D ⊆ Ico 1 n) :
    signedError n (orientedCuts flip n D) =
      (-1 : ℤ)^D.card * ∑ d ∈ n.divisors.erase 1,
        weight flip n d * ((-1 : ℤ)^(scaledCuts d D).card * (beta (n/d) (scaledCuts d D) : ℤ)) := by
  rw [signedError_divisors hn (orientedCuts_subset hD), mul_sum]
  apply sum_congr rfl
  intro d hd
  have hm := mem_of_mem_erase hd
  have hdn := Nat.dvd_of_mem_divisors hm
  have hd0 := (Nat.pos_of_mem_divisors hm).ne'
  rw [oriented_sign flip hn hD hd0 hdn, scaledCuts_oriented flip hD hd0 hdn,
    beta_orientedCuts flip _ _ (by
      rw [scaledCuts_eq_filter hD hd0 hdn]
      exact filter_subset _ _), split_sign (scaledCuts_card_le_card d D), weight]
  ring

/-- The four possible fringe cuts, within distance two of an endpoint. -/
abbrev fringeCuts (n : ℕ) : Finset ℕ := boundaryEdges n

/-- The two cuts immediately adjacent to an endpoint. -/
def endpointCuts (n : ℕ) : Finset ℕ := {1, n-1}

theorem fringeCuts_subset {n : ℕ} (hn : 3 ≤ n) : fringeCuts n ⊆ Ico 1 n := by
  intro j hj
  simp only [fringeCuts, boundaryEdges, mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> exact mem_Ico.mpr (by omega)

theorem endpointCuts_subset_fringe (n : ℕ) : endpointCuts n ⊆ fringeCuts n := by
  intro j hj
  simp only [endpointCuts, fringeCuts, boundaryEdges, mem_insert, mem_singleton] at hj ⊢
  tauto

private theorem scaled_endpoint_empty {n d : ℕ} (hn : 0 < n) (hd : 1 < d)
    (hdn : d ∣ n) {D : Finset ℕ} (hD : D ⊆ endpointCuts n) :
    scaledCuts d D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hm := (mem_scaledCuts_iff (by omega)).mp hj
  have hdm : d ∣ d*j := dvd_mul_right _ _
  have hh := hD hm
  simp only [endpointCuts, mem_insert, mem_singleton] at hh
  rcases hh with h | h
  · rw [h] at hdm
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 1) hd) hdm
  · rw [h] at hdm
    have h₁ := Nat.dvd_sub hdn hdm
    rw [show n-(n-1) = 1 by omega] at h₁
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 1) hd) h₁

/-- At all divisors greater than two, a fringe class has the same absolute
correction as the unique monotone permutation. The entire higher-divisor sum
cancels against the baseline, leaving only the possible divisor-two adjustment. -/
theorem fringe_error_formula (flip : Bool) {n : ℕ} (hn : 3 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ fringeCuts n) :
    signedError n (orientedCuts flip n D) =
      (-1 : ℤ)^D.card * (-1 + if 2 ∣ n then
        weight flip n 2 *
          ((-1 : ℤ)^(scaledCuts 2 D).card * (beta (n/2) (scaledCuts 2 D) : ℤ) - 1)
        else 0) := by
  rw [signedError_oriented flip (by omega) (hD.trans (fringeCuts_subset hn))]
  let c : ℤ := (-1 : ℤ)^(scaledCuts 2 D).card * (beta (n/2) (scaledCuts 2 D) : ℤ)
  change _ = _ * (-1 + if 2 ∣ n then weight flip n 2 * (c - 1) else 0)
  congr 1
  have he : ∑ d ∈ n.divisors.erase 1,
      weight flip n d * ((-1 : ℤ)^(scaledCuts d D).card * (beta (n/d) (scaledCuts d D) : ℤ)) =
      ∑ d ∈ n.divisors.erase 1, (weight flip n d +
        if d = 2 then weight flip n 2 * (c - 1) else 0) := by
    apply sum_congr rfl
    intro d hd
    by_cases htwo : d = 2
    · subst d
      change weight flip n 2 * c = _
      rw [ite_eq_left rfl]
      ring
    · have hpos := Nat.pos_of_mem_divisors (mem_of_mem_erase hd)
      have hne := ne_of_mem_erase hd
      rw [scaledCuts_boundary_eq_empty hn (by omega) (Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)) hD]
      simp [htwo, beta_empty]
  rw [he, sum_add_distrib, sum_weight_nontrivial flip (by omega), sum_ite_eq']
  simp [Nat.mem_divisors, show n ≠ 0 by omega]

theorem fringe_error_odd (flip : Bool) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {D : Finset ℕ} (hD : D ⊆ fringeCuts n) :
    |signedError n (orientedCuts flip n D)| = 1 := by
  simp [fringe_error_formula flip hn hD, hodd.not_two_dvd_nat, abs_pow]

theorem fringe_error_even_le (flip : Bool) {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    {D : Finset ℕ} (hD : D ⊆ fringeCuts n) :
    |signedError n (orientedCuts flip n D)| ≤ 2 + (beta (n/2) (scaledCuts 2 D) : ℤ) := by
  rw [fringe_error_formula flip hn hD, ite_eq_left (even_iff_two_dvd.mp heven)]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let c := (-1 : ℤ)^(scaledCuts 2 D).card * (beta (n/2) (scaledCuts 2 D) : ℤ)
  calc
    |(-1 : ℤ) + weight flip n 2 * (c - 1)| ≤ |(-1 : ℤ)| + |weight flip n 2 * (c - 1)| :=
      abs_add_le _ _
    _ = 1 + |c - 1| := by rw [abs_neg, abs_one, abs_mul, abs_weight_two, one_mul]
    _ ≤ 1 + (|c| + 1) := by
      gcongr
      simpa using (abs_sub_le c 0 1)
    _ = 2 + (beta (n/2) (scaledCuts 2 D) : ℤ) := by
      have hc : |c| = (beta (n/2) (scaledCuts 2 D) : ℤ) := by
        simp [c, abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
      rw [hc]
      ring

theorem endpoint_error (flip : Bool) {n : ℕ} (hn : 3 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ endpointCuts n) :
    |signedError n (orientedCuts flip n D)| = 1 := by
  rw [signedError_oriented flip (by omega)
    (hD.trans ((endpointCuts_subset_fringe n).trans (fringeCuts_subset hn)))]
  have he : ∑ d ∈ n.divisors.erase 1,
      weight flip n d * ((-1 : ℤ)^(scaledCuts d D).card * (beta (n/d) (scaledCuts d D) : ℤ)) =
      ∑ d ∈ n.divisors.erase 1, weight flip n d := by
    apply sum_congr rfl
    intro d hd
    have hpos := Nat.pos_of_mem_divisors (mem_of_mem_erase hd)
    have hne := ne_of_mem_erase hd
    rw [scaled_endpoint_empty (by omega) (by omega) (Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)) hD]
    simp [beta_empty]
  rw [he, sum_weight_nontrivial flip (by omega)]
  simp [abs_pow]

#print axioms beta_orientedCuts
#print axioms fringe_error_formula
#print axioms fringe_error_odd
#print axioms fringe_error_even_le
#print axioms endpoint_error

end KiwiLean.Wave50_8
