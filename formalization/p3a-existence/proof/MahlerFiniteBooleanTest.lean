import MahlerFiniteKernel
import Mathlib.RingTheory.PowerSeries.Trunc

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

def bitPrefixSeries (D : ℕ) (b : Fin (D+1)→Bool) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun n => if h : n<D+1 then if b ⟨n,h⟩ then 1 else 0 else 0)

noncomputable def decodeBitPrefix (D : ℕ) (G : (ℤ⟦X⟧)ˣ)
    (b : Fin (D+1)→Bool) : ℤ[X] :=
  PowerSeries.trunc (D+1) (bitPrefixSeries D b * ((G⁻¹ : (ℤ⟦X⟧)ˣ):ℤ⟦X⟧))

theorem decoded_state_matches_bits (D : ℕ) (G : (ℤ⟦X⟧)ˣ)
    (b : Fin (D+1)→Bool) (n : ℕ) (hn : n≤D) :
    PowerSeries.coeff n ((decodeBitPrefix D G b:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) =
      (if b ⟨n,Nat.lt_succ_of_le hn⟩ then 1 else 0) := by
  let B := bitPrefixSeries D b
  let W := B * ((G⁻¹ : (ℤ⟦X⟧)ˣ):ℤ⟦X⟧)
  let P := decodeBitPrefix D G b
  have H : (PowerSeries.X:ℤ⟦X⟧)^(D+1) ∣ W-(P:ℤ⟦X⟧) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    simp [P,decodeBitPrefix,W,map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,hk,B]
  have H' := dvd_mul_of_dvd_left H (G:ℤ⟦X⟧)
  rw [sub_mul,show W*(G:ℤ⟦X⟧)=B by rw [show W=B*((G⁻¹:(ℤ⟦X⟧)ˣ):ℤ⟦X⟧) from rfl,
    mul_assoc,Units.inv_mul,mul_one]] at H'
  have Hn := PowerSeries.X_pow_dvd_iff.mp H' n (Nat.lt_succ_of_le hn)
  rw [map_sub,sub_eq_zero] at Hn
  rw [←Hn]
  simp [B,bitPrefixSeries,hn]

noncomputable def boundedGoodMahlerStates (D : ℕ) (G : (ℤ⟦X⟧)ˣ) : Finset ℤ[X] :=
  Finset.univ.image (decodeBitPrefix D G)

theorem mem_boundedGoodMahlerStates_iff (D : ℕ) (G : (ℤ⟦X⟧)ˣ) (P : ℤ[X]) :
    P∈boundedGoodMahlerStates D G ↔
      P.natDegree≤D ∧ BooleanThrough D ((P:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) := by
  classical
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _),fun n hn => ?_⟩
    rw [decoded_state_matches_bits D G b n hn]
    split <;> simp
  · rintro ⟨hP,hgood⟩
    let b (i : Fin (D+1)) : Bool := decide (PowerSeries.coeff i.val ((P:ℤ⟦X⟧)*(G:ℤ⟦X⟧))=1)
    refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
    apply polynomial_state_of_equal_prefix D (decodeBitPrefix D G b) P G
      (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)) hP
    intro n hn
    rw [decoded_state_matches_bits D G b n hn]
    rcases hgood n hn with he | he <;> simp [b,he]

/-- Search over subsets of the explicit finite list of candidate states.
A closed subset containing the initial state exists exactly when the series
has Boolean coefficients. This supplies a finite test, not just an upper
bound on a hypothetical state count. -/
theorem boolean_mahler_iff_finite_state_certificate
    (β D : ℕ) (hβ : 1<β) (K A : ℤ[X]) (G : (ℤ⟦X⟧)ˣ)
    (hK : K.natDegree ≤ (β-1)*D) (hA : A.natDegree ≤ D)
    (hG : (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧)) :
    BooleanSeries ((A:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) ↔
      ∃ S ∈ (boundedGoodMahlerStates D G).powerset, A∈S ∧
        ∀ P∈S,∀ j<β,digitSectionPolynomial β j (P*K)∈S := by
  classical
  constructor
  · intro hF
    let T := (boundedGoodMahlerStates D G).filter (MahlerReachable β K A)
    have hmem (P : ℤ[X]) (h : MahlerReachable β K A P) : P∈T := by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_boundedGoodMahlerStates_iff D G P).mpr ⟨?_,?_⟩,h⟩
      · exact reachable_polynomial_degrees β D (Nat.zero_lt_one.trans hβ) K A hK hA P h
      · exact (mahler_boolean_iff_reachable_prefix β D hβ _ K A hG).mp hF P h
    refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      hmem A MahlerReachable.start,fun P hP j hj => ?_⟩
    exact hmem _ (MahlerReachable.step (Finset.mem_filter.mp hP).2 j hj)
  · rintro ⟨S,hS,hAS,hstep⟩
    apply (mahler_boolean_iff_reachable_prefix β D hβ _ K A hG).mpr
    intro P hP
    have H : P∈S := by
      induction hP with
      | start => exact hAS
      | step _ j hj ih => exact hstep _ ih j hj
    exact ((mem_boundedGoodMahlerStates_iff D G P).mp (Finset.mem_powerset.mp hS H)).2

#print axioms boolean_mahler_iff_finite_state_certificate
end KiwiLean.P3a
