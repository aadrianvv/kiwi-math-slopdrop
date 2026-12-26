import KiwiLean.R405.PowerFibrePassport
/-! # Three marked values: exhaustive local orders on the original projective line -/
namespace KiwiLean.R405
open Set Function Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ
local notation "o" => ((0:ℂ):S)
local notation "i" => ((1:ℂ):S)
def triWeight (a b c:ℕ) (w:S):ℕ:= by
  classical
  exact if w=o then a else if w=i then b else if w=∞ then c else 1

theorem triWeight_chi (a b c:ℕ) (ha:2≤a) (hb:2≤b) (hc:2≤c):
    ∃fin:(marks (triWeight a b c)).Finite,
      orbChi (triWeight a b c) fin=1/(a:ℝ)+1/(b:ℝ)+1/(c:ℝ)-1 := by
  classical
  have oi:o≠i:=fun h=>zero_ne_one (OnePoint.coe_injective h)
  let T:Finset S:={o,i,∞}
  have eq:marks (triWeight a b c)=(T:Set S):=by
    ext w
    change triWeight a b c w≠1 ↔ w∈T
    by_cases h:w=o
    · simp [h,triWeight,T,show a≠1 by omega]
    by_cases j:w=i
    · simp [j,triWeight,T,oi.symm,show b≠1 by omega]
    by_cases t:w=∞
    · simp [t,triWeight,T,show c≠1 by omega]
    · simp [triWeight,T,h,j,t]
  have fin:(marks (triWeight a b c)).Finite:=eq ▸ T.finite_toSet
  have e:fin.toFinset=T:=by ext x;rw [fin.mem_toFinset,eq];rfl
  refine ⟨fin,?_⟩
  rw [orbChi,e]
  simp [T,triWeight,oi,oi.symm]
  ring

/-- All the local degrees and all the unmarked points follow from three
polynomial identities and the ordinary sphere Riemann--Hurwitz identity. -/
theorem exact_triple_from_powers (p:GenuineRationalPair) (a b c:ℕ)
    (pa:2≤a) (pb:2≤b) (pc:2≤c) (degA:a∣p.n) (degB:b∣p.n) (degC:c∣p.n)
    (size:(p.n:ℝ)*(1/(a:ℝ)+1/(b:ℝ)+1/(c:ℝ)-1)=2)
    (power:∀w:S, w=o ∨ w=i ∨ w=∞ → ∃d:ℂ,d≠0 ∧ ∃A:ℂ[X],
         fiberPolynomial p.P p.Q w=C d*A^(triWeight a b c w)) :
    ∀x,p.e x=triWeight a b c (p.f x) :=by
  obtain ⟨fin,eq⟩:=triWeight_chi a b c pa pb pc
  let H:=normalizedSphereBranchData p.n p.degree_ge p.P p.Q p.qne p.nonconstant p.pd p.qd p.no_common p.top
  apply saturated_quotient_orders H (triWeight a b c) fin
  · intro w
    simp only [triWeight]
    split_ifs <;> omega
  · intro x
    by_cases in3:p.f x=o ∨ p.f x=i ∨ p.f x=∞
    · obtain ⟨d,nd,A,fib⟩:=power _ in3
      apply power_fibre_divides p (p.f x) _ _ d nd A fib x rfl
      rcases in3 with h|h|h
      · simpa [triWeight,h] using degA
      · simpa [triWeight,h] using degB
      · simpa [triWeight,h] using degC
    · have h0:p.f x≠o:=fun h=>in3 (Or.inl h)
      have h1:p.f x≠i:=fun h=>in3 (Or.inr (Or.inl h))
      have hi:p.f x≠∞:=fun h=>in3 (Or.inr (Or.inr h))
      change triWeight a b c (p.f x) ∣ p.e x
      simp [triWeight,h0,h1,hi]
  · change (p.n:ℝ)*orbChi (triWeight a b c) fin=2
    rwa [eq]
#print axioms exact_triple_from_powers
end
end KiwiLean.R405