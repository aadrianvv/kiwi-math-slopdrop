import KiwiLean.AuditC3FastMomentTrial

namespace KiwiLean.AuditC3
open Finset Polynomial
open scoped Polynomial

def fastMediumMargin (q : ℚ) (cost : ℕ → ℚ) (d l : ℕ) (ref : List ℕ) : ℤ :=
  let es := ref ++ (if l=0 then [d] else [])
  let D := mediumDamping l ref
  let C := es.prod
  let mom := fastPackedMoment es D 160
  let tail := fastPackedMoment es (D-1) 160
  let lo (e : ℕ) := ∑ k ∈ range 4, mom (e*(k+1))/(k+1)
  let hi (e : ℕ) := lo e + 4*(C+1) + (tail (4*e)+C+4)/5
  let competition := (Icc 2 40).sup' (by simp) fun e =>
    (hi e : ℤ) - ⌊(packedScale:ℚ)*cost e⌋
  ⌊(packedScale:ℚ)*q*(l+1)⌋ -
    (⌈(packedScale:ℚ)*((l:ℚ)/2+1)⌉ - (mom 0:ℤ) -
      (∑ e ∈ Icc 2 40, (ref.count e:ℤ)*(lo e:ℤ)) + (d-l:ℕ)*competition)

theorem replayPolyTotal_prod (es : List ℕ) :
    replayPolyTotal (es.map geometricPolynomial).prod = es.prod := by
  have he (e : ℕ) : (geometricPolynomial e).eval 1 = e := by
    simp [geometricPolynomial, eval_finsetSum]
  have h (P : ℕ[X]) : replayPolyTotal P = P.eval 1 := by
    simp [replayPolyTotal, eval_eq_sum_range]
  rw [h]
  induction es with
  | nil => simp
  | cons e es ih => simp [eval_mul, he, ih]

theorem fastMediumMargin_spec (q : ℚ) (cost : ℕ → ℚ)
    (d l : ℕ) (ref : List ℕ) (hd : 0 < d) (hd' : d < 40) (hlen : ref.length = d-l)
    (href : ref.toFinset ⊆ mediumDegrees) :
    fastMediumMargin q cost d l ref =
      replayMediumMargin q cost d l ref (mediumReferencePoly d l ref) (mediumDamping l ref) := by
  let es := ref ++ (if l=0 then [d] else [])
  let P := mediumReferencePoly d l ref
  let D := mediumDamping l ref
  let C := es.prod
  let mom := fastPackedMoment es D 160
  let tail := fastPackedMoment es (D-1) 160
  let lo (e : ℕ) := ∑ k ∈ range 4, mom (e*(k+1))/(k+1)
  let hi (e : ℕ) := lo e + 4*(C+1) + (tail (4*e)+C+4)/5
  have hC : C = replayPolyTotal P := by
    change es.prod = replayPolyTotal (mediumReferencePoly d l ref)
    rw [mediumReferencePoly_eq_replayProd, replayPolyTotal_prod]
  have hM {n : ℕ} (hn : n ≤ 160) : mom n = replayMomentLower P D n :=
    fastPackedMoment_spec d l ref hd hd' hlen href D 160 n hn
  have hT {n : ℕ} (hn : n ≤ 160) : tail n = replayMomentLower P (D-1) n :=
    fastPackedMoment_spec d l ref hd hd' hlen href (D-1) 160 n hn
  have hlo (e : ℕ) (he : e ∈ Icc 2 40) : lo e = replayLogLower P D e := by
    unfold lo replayLogLower
    change _ = ∑ k ∈ range 4, replayMomentLower P D (e*(k+1))/(k+1)
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have he' := (mem_Icc.mp he).2
    rw [hM (Nat.mul_le_mul he' (show k+1 ≤ 4 by omega))]
  have hhi (e : ℕ) (he : e ∈ Icc 2 40) : hi e = replayLogUpper P D e := by
    have he' := (mem_Icc.mp he).2
    unfold hi replayLogUpper replayTailNumerator replayTailDenominator
    rw [hlo e he, hC, hT (by omega : 4*e ≤ 160), Nat.mul_comm 4 e]
    rfl
  have hsum : (∑ e ∈ Icc 2 40, (ref.count e:ℤ)*(lo e:ℤ)) =
      (∑ e ∈ Icc 2 40, (ref.count e:ℤ)*(replayLogLower P D e:ℤ)) := by
    apply sum_congr rfl
    intro e he
    rw [hlo e he]
  have hsup : ((Icc 2 40).sup' (by simp) fun e =>
      (hi e : ℤ) - ⌊(packedScale:ℚ)*cost e⌋) = replayCompetition P D cost := by
    unfold replayCompetition
    apply sup'_congr (by simp) rfl
    intro e he
    rw [hhi e he]
    rfl
  change ⌊(packedScale:ℚ)*q*(l+1)⌋ -
    (⌈(packedScale:ℚ)*((l:ℚ)/2+1)⌉ - (mom 0:ℤ) -
      (∑ e ∈ Icc 2 40, (ref.count e:ℤ)*(lo e:ℤ)) +
      (d-l:ℕ)*((Icc 2 40).sup' (by simp) fun e => (hi e:ℤ) - ⌊(packedScale:ℚ)*cost e⌋)) =
        replayMediumMargin q cost d l ref P D
  rw [hM (by decide : 0 ≤ 160), hsum, hsup]
  rfl

#print axioms fastMediumMargin_spec
end KiwiLean.AuditC3
