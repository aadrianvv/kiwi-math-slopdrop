import P3aEffectiveStateDecode
import MahlerFiniteBooleanTest

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

theorem IntPolyCode.degree_le_pred_length (a : IntPolyCode) :
    a.poly.natDegree ≤ a.length-1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [IntPolyCode.coeff_poly,IntPolyCode.coeff_zero_outside _ (by omega)]

theorem IntPolyCode.poly_digit {β : ℕ} (hβ : 0 < β) (j : ℕ) (a : IntPolyCode) :
    (IntPolyCode.digit β j a).poly = digitSectionPolynomial β j a.poly := by
  ext n
  rw [IntPolyCode.coeff_poly,IntPolyCode.coeff_digit hβ,coeff_digitSectionPolynomial _ _ hβ,IntPolyCode.coeff_poly]

def effectiveGoodCodes (D β : ℕ) (K : IntPolyCode) : Finset IntPolyCode :=
  Finset.univ.image (effectiveStateCode D β K)

def mahlerCodeBooleanTest (D β : ℕ) (K A : IntPolyCode) : Bool :=
  decide (∃ S ∈ (effectiveGoodCodes D β K).powerset,
      (∃ a ∈ S, IntPolyCode.equal a A = true) ∧
        ∀ P∈S,∀ j : Fin β, ∃ T∈S,
          IntPolyCode.equal T (IntPolyCode.digit β j.val (IntPolyCode.mul P K)) = true)

theorem effectiveGoodCodes_image_poly (D β : ℕ) (K : IntPolyCode)
    (G : (ℤ⟦X⟧)ˣ) (hG0 : PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1)
    (hcoeff : ∀ n, PowerSeries.coeff n (G:ℤ⟦X⟧) = effectiveMahlerCoeff β K.coeff n) :
    (effectiveGoodCodes D β K).image IntPolyCode.poly = boundedGoodMahlerStates D G := by
  classical
  have H (b : Fin (D+1)→Bool) : (effectiveStateCode D β K b).poly = decodeBitPrefix D G b := by
    apply polynomial_state_of_equal_prefix D _ _ G
    · have h := (effectiveStateCode D β K b).degree_le_pred_length
      simpa [effectiveStateCode] using h
    · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
    · intro n hn
      rw [effectiveStateCode_matches_bits D β K b hG0 hcoeff n hn,
        decoded_state_matches_bits D G b n hn]
  unfold effectiveGoodCodes boundedGoodMahlerStates
  rw [Finset.image_image]
  exact Finset.image_congr fun b _ => H b

/-- An executable finite check for Boolean coefficients, with no polynomial
factoring or oracle. All candidate states are finite integer arrays. -/
theorem mahlerCodeBooleanTest_correct {β : ℕ} (hβ : 1 < β) (D : ℕ) (K A : IntPolyCode)
    (G : (ℤ⟦X⟧)ˣ) (hG0 : PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1)
    (hG : (G:ℤ⟦X⟧)=(K.poly:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧))
    (hK : K.poly.natDegree ≤ (β-1)*D) (hA : A.poly.natDegree ≤ D) :
    mahlerCodeBooleanTest D β K A = true ↔ BooleanSeries ((A.poly:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) := by
  classical
  have hβ0 := Nat.zero_lt_one.trans hβ
  have hh := effectiveGoodCodes_image_poly D β K G hG0 (fun n => by
    have H := (effectiveMahlerCoeff_correct hβ K.poly (G:ℤ⟦X⟧) hG0 hG n).symm
    rw [show (⇑K.poly.coeff : ℕ → ℤ) = K.coeff from funext (IntPolyCode.coeff_poly K)] at H
    exact H)
  rw [boolean_mahler_iff_finite_state_certificate β D hβ K.poly A.poly G hK hA hG,
    mahlerCodeBooleanTest,decide_eq_true_eq]
  constructor
  · rintro ⟨S,hS,⟨a,ha,haA⟩,hstep⟩
    refine ⟨S.image IntPolyCode.poly,?_,?_,?_⟩
    · rw [←hh,Finset.mem_powerset]
      exact Finset.image_subset_image (Finset.mem_powerset.mp hS)
    · exact Finset.mem_image.mpr ⟨a,ha,(IntPolyCode.equal_iff _ _).mp haA⟩
    · intro P hP j hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨T,hT,he⟩ := hstep p hp ⟨j,hj⟩
      refine Finset.mem_image.mpr ⟨T,hT,?_⟩
      simpa only [IntPolyCode.poly_digit hβ0,IntPolyCode.poly_mul] using (IntPolyCode.equal_iff _ _).mp he
  · rintro ⟨S,hS,hAs,hstep⟩
    let T := (effectiveGoodCodes D β K).filter (fun a => a.poly∈S)
    have memT (p : ℤ[X]) (hp : p∈S) : ∃ t∈T,t.poly=p := by
      have hh' := Finset.mem_powerset.mp hS hp
      rw [←hh] at hh'
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hh'
      exact ⟨t,Finset.mem_filter.mpr ⟨ht,he ▸ hp⟩,he⟩
    refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,?_⟩
    · obtain ⟨a,ha,he⟩ := memT A.poly hAs
      exact ⟨a,ha,(IntPolyCode.equal_iff _ _).mpr he⟩
    · intro p hp j
      have H := hstep p.poly (Finset.mem_filter.mp hp).2 j.val j.isLt
      obtain ⟨t,ht,he⟩ := memT _ H
      refine ⟨t,ht,(IntPolyCode.equal_iff _ _).mpr ?_⟩
      simpa only [IntPolyCode.poly_digit hβ0,IntPolyCode.poly_mul] using he

#print axioms mahlerCodeBooleanTest_correct
end KiwiLean.P3a
