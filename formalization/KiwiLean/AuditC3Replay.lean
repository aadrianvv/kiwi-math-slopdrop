module

public import KiwiLean.AuditC3Packing
public import KiwiLean.AuditC3SharperTail
public import KiwiLean.AuditC3Core
public import KiwiLean.AuditC3Low
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite integer margin checked by the source certificate for each medium profile. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset Polynomial

/-- Fixed-point scale in the exact external verifier. -/
def mediumScale : ℕ := 2^384

/-- Number of retained logarithm terms in each replay. -/
def mediumTerms : ℕ := 4

/-- The sum of the nonnegative reference polynomial coefficients. -/
noncomputable def replayPolyTotal (P : ℕ[X]) : ℕ :=
  ∑ i ∈ range (P.natDegree+1), P.coeff i

/-- The rounded scaled moment. The source evaluates this dot product by packing. -/
noncomputable def replayMomentLower (P : ℕ[X]) (D n : ℕ) : ℕ :=
  ∑ i ∈ range (P.natDegree+1), P.coeff i * (mediumScale/betaDenominator D (n+i))

/-- Lower sum of the first four rounded logarithm terms. -/
noncomputable def replayLogLower (P : ℕ[X]) (D e : ℕ) : ℕ :=
  ∑ k ∈ range mediumTerms, replayMomentLower P D (e*(k+1))/(k+1)

/-- The factor 1-x is canceled by the geometric-tail bound. -/
noncomputable def replayTailNumerator (P : ℕ[X]) (D e : ℕ) : ℕ :=
  replayMomentLower P (D-1) (e*mediumTerms) + replayPolyTotal P

def replayTailDenominator : ℕ := mediumTerms + 1

/-- Upper sum, allowing for rounding of the retained terms and the entire tail. -/
noncomputable def replayLogUpper (P : ℕ[X]) (D e : ℕ) : ℕ :=
  replayLogLower P D e + mediumTerms*(replayPolyTotal P+1) +
    (replayTailNumerator P D e + replayTailDenominator - 1)/replayTailDenominator

/-- Worst rounded log charge over the permitted neighbor alphabet. -/
noncomputable def replayCompetition (P : ℕ[X]) (D : ℕ) (cost : ℕ → ℚ) : ℤ :=
  (Icc 2 40).sup' (by simp) fun e => (replayLogUpper P D e : ℤ) - ⌊(mediumScale:ℚ)*cost e⌋

/-- The literal checker margin, after rounding the target and baseline in
opposite directions. The profile and its polynomial are finite data. -/
noncomputable def replayMediumMargin (q : ℚ) (cost : ℕ → ℚ) (d l : ℕ)
    (ref : List ℕ) (P : ℕ[X]) (D : ℕ) : ℤ :=
  ⌊(mediumScale:ℚ)*q*(l+1)⌋ -
    (⌈(mediumScale:ℚ)*((l:ℚ)/2+1)⌉ - (replayMomentLower P D 0 : ℤ) -
      (∑ e ∈ Icc 2 40, (ref.count e:ℤ)*(replayLogLower P D e:ℤ)) +
        ((d-l:ℕ):ℤ)*replayCompetition P D cost)

private theorem mediumScale_pos : 0 < mediumScale := by
  unfold mediumScale
  positivity

/-- The beta coefficients in the external replay enclose the exact reference moment. -/
theorem replayMomentLower_bounds (P : ℕ[X]) (D n : ℕ) {w : ℝ → ℝ}
    (hpoly : powerMoment w n =
      ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*(mediumBeta D (n+i):ℝ)) :
    (replayMomentLower P D n:ℝ) ≤ (mediumScale:ℝ)*powerMoment w n ∧
      (mediumScale:ℝ)*powerMoment w n ≤ (replayMomentLower P D n:ℝ)+(replayPolyTotal P:ℝ) := by
  have he :
      (scaledBetaMoment mediumScale D (P.natDegree+1) n P.coeff:ℝ) =
        (mediumScale:ℝ)*powerMoment w n := by
    rw [hpoly, mul_sum]
    unfold scaledBetaMoment
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
    apply sum_congr rfl
    intro i _
    have hq : (1:ℚ)/(betaDenominator D (n+i):ℚ) = mediumBeta D (n+i) :=
      betaDenominator_reciprocal D (n+i)
    have h : (1:ℝ)/(betaDenominator D (n+i):ℝ) = (mediumBeta D (n+i):ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
        congrArg (fun z : ℚ => (z:ℝ)) hq
    rw [← h]
    ring
  obtain ⟨hL,hU⟩ := scaledBetaMoment_enclosure mediumScale D (P.natDegree+1) n P.coeff
  change (replayMomentLower P D n:ℚ) ≤ _ at hL
  change _ ≤ ((replayMomentLower P D n+replayPolyTotal P:ℕ):ℚ) at hU
  rw [← he, ← Nat.cast_add]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hU⟩

/-- The checker likewise encloses the true logarithmic moment at every allowed degree. -/
theorem replayLog_bounds (P : ℕ[X]) (D e : ℕ) (he : 0 < e) (hD : 0 < D) {w : ℝ → ℝ}
    (hw : DampedWeight D (replayPolyTotal P:ℝ) w)
    (hform : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      w x = (1-x)^D * ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*x^i)
    (hW : ∀ n, powerMoment w n =
      ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*(mediumBeta D (n+i):ℝ)) :
    (replayLogLower P D e:ℝ) ≤ (mediumScale:ℝ)*logMoment w e ∧
      (mediumScale:ℝ)*logMoment w e ≤ (replayLogUpper P D e:ℝ) := by
  let mom (k : ℕ) := (mediumScale:ℝ)*powerMoment w (e*(k+1))
  let lo (k : ℕ) := replayMomentLower P D (e*(k+1))
  have hd : 0 < replayTailDenominator := by decide
  let W (x : ℝ) := (1-x)^(D-1) * ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*x^i
  have hw' : DampedWeight (D-1) (∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)) W :=
    dampedWeight_poly _ _ _
  have hf (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : w x = (1-x)*W x := by
    rw [hform x hx]
    dsimp [W]
    nth_rw 1 [show D = D-1+1 by omega]
    rw [pow_succ]
    ring
  have htail := hw.logMoment_sharpTail (N:=mediumTerms) hw' he hf
  have hmom := (replayMomentLower_bounds P (D-1) (e*mediumTerms)
    (powerMoment_poly _ _ _ _)).2
  have hscaled :
      (∑ k ∈ range mediumTerms, mom k/(k+1:ℕ)) =
        (mediumScale:ℝ)*∑ k ∈ range mediumTerms, logMomentTerm w e k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [mom,logMomentTerm,Nat.cast_add,Nat.cast_one,mul_div_assoc]
  have hs := hw.hasSum_logMoment he
  have hsum := hs.summable.sum_add_tsum_nat_add mediumTerms
  rw [hs.tsum_eq] at hsum
  have hL : (∑ k ∈ range mediumTerms, logMomentTerm w e k) ≤ logMoment w e := by
    rw [← hsum]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => hw.logMomentTerm_nonneg)
  have hL' : (∑ k ∈ range mediumTerms, mom k/(k+1:ℕ)) ≤ (mediumScale:ℝ)*logMoment w e := by
    rw [hscaled]
    exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
  have hU' : (mediumScale:ℝ)*logMoment w e ≤
      (∑ k ∈ range mediumTerms, mom k/(k+1:ℕ)) +
        (replayTailNumerator P D e:ℝ)/(replayTailDenominator:ℝ) := by
    calc
      _ ≤ (mediumScale:ℝ)*((∑ k ∈ range mediumTerms, logMomentTerm w e k) +
          powerMoment W (e*mediumTerms)/((mediumTerms:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
      _ = (∑ k ∈ range mediumTerms, mom k/(k+1:ℕ)) +
          (mediumScale:ℝ)*powerMoment W (e*mediumTerms)/((mediumTerms:ℝ)+1) := by
        rw [hscaled, mul_add, mul_div_assoc]
      _ ≤ _ := by
        apply add_le_add_right
        simp only [replayTailNumerator, replayTailDenominator, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_right hmom (by positivity)
  exact roundedLog_enclosure mediumTerms (replayPolyTotal P) (replayTailNumerator P D e)
    replayTailDenominator hd lo mom
    (fun k _ => replayMomentLower_bounds P D (e*(k+1)) (hW _)) hL' hU'

/-- The exact finite premise checked for all 744 medium-degree rows. -/
def MediumNumericCertificate (q : ℚ) (η : ℕ → ℕ → ℚ) : Prop :=
  ∀ d l : ℕ, 9 ≤ d → d < 40 → l < d →
    ∃ ref : List ℕ, ref.length = d-l ∧ ref.toFinset ⊆ mediumDegrees ∧
      0 < replayMediumMargin q (η d) d l ref (mediumReferencePoly d l ref) (mediumDamping l ref)

private theorem sum_count_mass (es : List ℕ) (hes : es.toFinset ⊆ mediumDegrees) :
    ∑ e ∈ mediumDegrees, es.count e = es.length := by
  rw [← List.sum_toFinset_count_eq_length es]
  apply (sum_subset hes ?_).symm
  intro e _ he
  exact List.count_eq_zero_of_not_mem (fun hm => he (List.mem_toFinset.mpr hm))

private theorem sum_count_weight (es : List ℕ) (hes : es.toFinset ⊆ mediumDegrees)
    (f : ℕ → ℝ) :
    (∑ e ∈ mediumDegrees, (es.count e:ℝ)*f e) = (es.map f).sum := by
  rw [sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply (sum_subset hes ?_).symm
  intro e _ he
  rw [List.count_eq_zero_of_not_mem (fun hm => he (List.mem_toFinset.mpr hm)),
    Nat.cast_zero, zero_mul]

/-- The medium-case group bound follows from exactly the finite replayed
margins. Only the fact that costs are constant past the cutoff is needed
from the potential; reference integrability and polynomial expansion have
already been proved. -/
theorem mediumDegree_groupValue_lt_of_certificate (q : ℚ) (η : ℕ → ℕ → ℚ)
    (cert : MediumNumericCertificate q η) {d l : ℕ} {es : List ℕ}
    (hd : 9 ≤ d) (hd' : d < 40) (hl : l < d) (hlen : es.length = d-l)
    (hes : ∀ e ∈ es, 2 ≤ e)
    (hclamp : ∀ e ∈ es, η d (min e 40) = η d e) :
    groupValue d l es < (q:ℝ)*(l+1)+((es.map (η d)).sum:ℝ) := by
  obtain ⟨ref, hrefLen, href, hmargin⟩ := cert d l hd hd' hl
  let P := mediumReferencePoly d l ref
  let D := mediumDamping l ref
  let w := mediumProfileKernel d l ref
  let ls := es.map (fun e => min e 40)
  have hsub : ls.toFinset ⊆ mediumDegrees := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact mem_Icc.mpr ⟨le_min (hes a ha) (by decide), min_le_right _ _⟩
  have hw : DampedWeight D (replayPolyTotal P:ℝ) w := by
    simpa only [replayPolyTotal,Nat.cast_sum] using
      (mediumProfileKernel_damped (d := d) (l := l) href)
  have hW (n : ℕ) :
      powerMoment w n =
        ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*(mediumBeta D (n+i):ℝ) :=
    mediumProfileKernel_moment (d := d) (l := l) href n
  have hM₀ := (replayMomentLower_bounds P D 0 (hW 0)).1
  have hD : 0 < D := by
    change 0 < mediumDamping l ref
    unfold mediumDamping
    omega
  have hform (x : ℝ) (_ : x ∈ Set.Ioo (0:ℝ) 1) :
      w x = (1-x)^D * ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*x^i := by
    change mediumProfileKernel d l ref x = _
    rw [mediumProfileKernel_eq_referencePoly href]
    have hh : P.eval₂ (Nat.castRingHom ℝ) x = ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*x^i := by
      rw [Polynomial.eval₂_eq_sum]
      change (∑ i ∈ P.support, (P.coeff i:ℝ)*x^i) = _
      apply sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le
        (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk))))
      intro k _ hk
      simp [Polynomial.notMem_support_iff.mp hk]
    exact congrArg (fun z => (1-x)^D*z) hh
  have hLog (e : ℕ) (he : e ∈ mediumDegrees) :=
    replayLog_bounds P D e (by have := (mem_Icc.mp he).1; omega) hD hw hform hW
  have hfloor (x : ℚ) : ⌊(mediumScale:ℝ)*(x:ℝ)⌋ = ⌊(mediumScale:ℚ)*x⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    simp only [Rat.cast_mul,Rat.cast_natCast]
  have hbase : ⌈(mediumScale:ℝ)*((l:ℝ)/2+1)⌉ = ⌈(mediumScale:ℚ)*((l:ℚ)/2+1)⌉ := by
    rw [← Rat.ceil_cast (α := ℝ)]
    simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  have htarget : ⌊(mediumScale:ℝ)*((q:ℝ)*(l+1))⌋ = ⌊(mediumScale:ℚ)*q*(l+1)⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,mul_assoc]
  have hcomp (e : ℕ) (he : e ∈ mediumDegrees) :
      (replayLogUpper P D e:ℤ) - ⌊(mediumScale:ℝ)*(η d e:ℝ)⌋ ≤ replayCompetition P D (η d) := by
    rw [hfloor]
    exact le_sup' (fun e : ℕ => (replayLogUpper P D e:ℤ) - ⌊(mediumScale:ℚ)*η d e⌋) he
  have hrounded :
      ⌈(mediumScale:ℝ)*((l:ℝ)/2+1)⌉ - (replayMomentLower P D 0 : ℤ) -
        (∑ e ∈ mediumDegrees, (ref.count e:ℤ)*(replayLogLower P D e:ℤ)) +
          ((d-l:ℕ):ℤ)*replayCompetition P D (η d) < ⌊(mediumScale:ℝ)*((q:ℝ)*(l+1))⌋ := by
    rw [hbase, htarget]
    exact sub_pos.mp hmargin
  have hmass : (∑ e ∈ mediumDegrees, (ls.count e:ℝ)) = (d-l:ℕ) := by
    rw [← Nat.cast_sum, sum_count_mass ls hsub]
    simp [ls,hlen]
  have hT := roundedTangent_lt_target mediumDegrees (d-l) (fun e => (ls.count e:ℝ))
    (fun e => ref.count e) (logMoment w) (fun e => (η d e:ℝ)) ((l:ℝ)/2+1)
    (powerMoment w 0) ((q:ℝ)*(l+1)) (mediumScale:ℝ)
    (by exact_mod_cast mediumScale_pos) (replayMomentLower P D 0:ℤ)
    (replayCompetition P D (η d)) (fun e => (replayLogLower P D e:ℤ))
    (fun e => (replayLogUpper P D e:ℤ)) (fun _ _ => by positivity) hmass hM₀
    (fun e he => by simpa only [Int.cast_natCast] using (hLog e he).1)
    (fun e he => by simpa only [Int.cast_natCast] using (hLog e he).2) hcomp hrounded
  have hC : (∑ e ∈ mediumDegrees, (ls.count e:ℝ)*(η d e:ℝ)) = ((es.map (η d)).sum:ℝ) := by
    rw [sum_count_weight ls hsub, Rat.cast_list_sum, List.map_map]
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun e he => congrArg (fun t : ℚ => (t:ℝ)) (hclamp e he)
  have htangent := groupValue_le_mediumTangent_clamped d l es ref hes href
  change groupValue d l es ≤
    (l:ℝ)/2+1-powerMoment w 0 - (∑ e ∈ mediumDegrees, (ref.count e:ℝ)*logMoment w e) +
      ∑ e ∈ mediumDegrees, (ls.count e:ℝ)*logMoment w e at htangent
  simp_rw [mul_sub, sum_sub_distrib, hC] at hT
  linarith only [hT, htangent]

/-- Finite numerical medium-degree condition on the common potential table. -/
def MediumProfileCertificate (table : ℕ → ℕ → ℚ) : Prop :=
  MediumNumericCertificate sharpRat (degreePotential table)

/-- The actual strict medium-degree group inequality for every list of
non-leaf neighbors, including neighbors beyond the certificate cutoff. -/
theorem mediumDegree_groupValue_lt (table : ℕ → ℕ → ℚ) (cert : MediumProfileCertificate table)
    {d l : ℕ} {es : List ℕ} (hd : 9 ≤ d) (hd' : d < 40) (hl : l < d)
    (hlen : es.length = d-l) (hes : ∀ e ∈ es, 2 ≤ e) :
    groupValue d l es < sharp*(l+1)+((es.map (degreePotential table d)).sum:ℝ) := by
  rw [← sharpRat_cast]
  apply mediumDegree_groupValue_lt_of_certificate sharpRat (degreePotential table)
    cert hd hd' hl hlen hes
  intro e _
  by_cases h : e ≤ 40
  · rw [min_eq_left h]
  · have he : 40 ≤ e := by omega
    rw [min_eq_right he]
    simp [degreePotential, not_le_of_gt hd', he]

/-- Equality of the replay's packed implementation and the direct
integer dot product, at the stated width and allocation. -/
theorem replayMomentLower_eq_packed (P : ℕ[X]) (D n : ℕ)
    (hn : n ≤ 40*256) (hlen : P.natDegree+1 ≤ 40*40+1) (hC : replayPolyTotal P ≤ 40^40) :
    replayMomentLower P D n =
      ((packCoeffs (2^640) (P.natDegree+1)
        (fun i => P.coeff (P.natDegree+1-1-i)) *
          packCoeffs (2^640) (40*256+40*40+1) (fun i => mediumScale/betaDenominator D i)) /
        (2^640)^(P.natDegree+1-1+n)) % (2^640) := by
  symm
  apply packedMoments_digit (M := mediumScale) (by positivity) (by omega)
  · exact replay_beta_slots hn hlen
  · intro i _
    exact Nat.div_le_self _ _
  · exact replay_carry_bound hC

/-- The one-step rolling sum implemented by the verifier's geometric
polynomial update, including the endpoint truncations. -/
theorem geometricMultiply_step (P : ℕ[X]) (e i : ℕ) :
    (P*geometricPolynomial e).coeff i =
      (if 1 ≤ i then (P*geometricPolynomial e).coeff (i-1) else 0) + P.coeff i -
        (if e ≤ i then P.coeff (i-e) else 0) := by
  have he : geometricPolynomial e + X^e = 1 + geometricPolynomial e*X := by
    unfold geometricPolynomial
    rw [← sum_range_succ, sum_range_succ', sum_mul]
    simp only [pow_zero, pow_succ]
    rw [add_comm]
  have hh := congrArg (fun Q : ℕ[X] => (P*Q).coeff i) he
  simp only [mul_add,mul_one,← mul_assoc,coeff_add,coeff_mul_X_pow'] at hh
  have hX : ((P*geometricPolynomial e)*X).coeff i =
      if 1 ≤ i then (P*geometricPolynomial e).coeff (i-1) else 0 := by
    rw [← pow_one (X:ℕ[X]), coeff_mul_X_pow']
  rw [hX] at hh
  omega

/-- The reference factors are the verifier's neighbor factors with one
additional degree-`d` factor exactly when there are no leaves. -/
theorem mediumReferencePoly_eq_replayProd (d l : ℕ) (ref : List ℕ) :
    mediumReferencePoly d l ref =
      ((ref ++ (if l=0 then [d] else [])).map geometricPolynomial).prod := by
  simp only [mediumReferencePoly,List.map_append,List.prod_append]
  split_ifs <;> simp [mul_comm]

/-- All supported reference profiles fit the source's packing and beta arrays. -/
theorem referencePoly_fits (d l : ℕ) (ref : List ℕ)
    (hd : d < 40) (hlen : ref.length = d-l) (href : ref.toFinset ⊆ mediumDegrees) :
    let P := mediumReferencePoly d l ref
    P.natDegree+1 ≤ 40*40+1 ∧ replayPolyTotal P ≤ 40^40 := by
  let degrees := ref ++ (if l=0 then [d] else [])
  have hlen' : degrees.length ≤ 40 := by
    have hh : ref.length ≤ 39 := by omega
    unfold degrees
    rw [List.length_append]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  have hmax : ∀ e ∈ degrees, e ≤ 40 := by
    intro e he
    obtain he | he := List.mem_append.mp he
    · exact (mem_Icc.mp (href (List.mem_toFinset.mpr he))).2
    · split_ifs at he
      · have hh : e = d := List.mem_singleton.mp he
        omega
      · exact (List.not_mem_nil he).elim
  have hdeg (e : ℕ) (he : e ≤ 40) : (geometricPolynomial e).natDegree ≤ 39 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [geometricPolynomial, finsetSum_coeff]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have hpdeg (ds : List ℕ) (hs : ∀ e ∈ ds, e ≤ 40) :
      (ds.map geometricPolynomial).prod.natDegree ≤ 39*ds.length := by
    induction ds with
    | nil => simp
    | cons e ds ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ]
      exact (natDegree_mul_le_of_le (hdeg e (hs _ (List.mem_cons_self ..)))
        (ih (fun e he => hs _ (List.mem_cons_of_mem _ he)))).trans_eq (Nat.add_comm _ _)
  have heval (x : ℕ) : (geometricPolynomial x).eval 1 = x := by
    simp [geometricPolynomial,eval_finsetSum]
  have hprod (ds : List ℕ) (hs : ∀ e ∈ ds, e ≤ 40) :
      (ds.map geometricPolynomial).prod.eval 1 ≤ 40^ds.length := by
    induction ds with
    | nil => simp
    | cons e ds ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,eval_mul,heval,pow_succ']
      exact Nat.mul_le_mul (hs _ (List.mem_cons_self ..))
        (ih (fun e he => hs _ (List.mem_cons_of_mem _ he)))
  dsimp only
  have hP : mediumReferencePoly d l ref = (degrees.map geometricPolynomial).prod :=
    mediumReferencePoly_eq_replayProd d l ref
  rw [hP]
  constructor
  · have h := hpdeg degrees hmax
    omega
  · have he : replayPolyTotal (degrees.map geometricPolynomial).prod =
      (degrees.map geometricPolynomial).prod.eval 1 := by
      simp [replayPolyTotal,eval_eq_sum_range]
    rw [he]
    exact (hprod degrees hmax).trans (Nat.pow_le_pow_right (by decide) hlen')

#print axioms replayMomentLower_bounds
#print axioms replayLog_bounds
#print axioms mediumDegree_groupValue_lt_of_certificate
#print axioms mediumDegree_groupValue_lt
#print axioms replayMomentLower_eq_packed
#print axioms geometricMultiply_step
#print axioms referencePoly_fits

end KiwiLean.AuditC3
