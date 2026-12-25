import KiwiLean.R007.MiddleGeometricBudget
/-! Reduction from unit contact cost to the entire shrinking central tube. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
theorem middle_tube_of_contact {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsFiniteMeasure P]
    {T q E c:ℝ} {k:ℕ} (hc:0≤c) (ht:1≤T) (hq:0<q) (h1:q<1) (he:0<E) (small:E*q^k≤1/2)
    (U:ℝ→Ω→ℝ) (b:ℝ→ℝ)
    (contact:∀s:ℝ,0≤s→s+1≤T→∀e:ℝ,0<e→e≤1/2→
      let A:={w|∀t∈Icc 0 T,U t w≤b t}
      P.real (A ∩ {w|∃x∈Icc 0 1,b (s+x)-e≤U (s+x) w})≤c*e*P.real A):
    let A:={w|∀t∈Icc 0 T,U t w≤b t}
    P.real (A ∩ deepWitness T k (fun t w=>b t-E*q^⌊endDepth T t⌋₊≤U t w))
      ≤ (2*c*E*q^k/(1-q))*P.real A := by
  intro A
  let H := fun t w=>w∈A ∧ b t-E*q^⌊endDepth T t⌋₊≤U t w
  let B:=fun (j:ℕ) (d:Bool) => A ∩ {w|∃x∈Icc 0 1,
    b (shellStart T j d+x)-E*q^j≤U (shellStart T j d+x) w}
  have sub:A∩deepWitness T k (fun t w=>b t-E*q^⌊endDepth T t⌋₊≤U t w) ⊆ deepWitness T k H:=by
    rintro w ⟨a,t,ht,j,h⟩;exact ⟨t,ht,j,a,h⟩
  have cp:0≤c*E*P.real A:=mul_nonneg (mul_nonneg hc he.le) measureReal_nonneg
  apply (measureReal_mono sub (measure_ne_top P _)).trans
  refine (middle_geometric_budget P ht hq.le h1 cp H B ?_ ?_).trans_eq ?_
  · intro j jk d t _hT jt hd w h
    refine ⟨h.1,t-shellStart T j d,⟨by linarith [hd.1],by linarith [hd.2]⟩,?_⟩
    have st:shellStart T j d+(t-shellStart T j d)=t:=by ring
    rw [st,←jt];exact h.2
  · intro j jk d
    obtain ⟨ds,dt⟩:=shellStart_valid ht j d
    have ep:0<E*q^j:=mul_pos he (pow_pos hq j)
    have es:E*q^j≤1/2:=(mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le jk) he.le).trans small
    have h:=contact _ ds dt _ ep es
    exact h.trans_eq (by ring)
  · ring
#print axioms middle_tube_of_contact
end KiwiLean.R007.Gaussian
