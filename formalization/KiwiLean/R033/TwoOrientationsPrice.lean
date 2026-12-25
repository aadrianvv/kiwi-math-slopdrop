import KiwiLean.R033.FourWindowPrice
import KiwiLean.R033.OrientationWeight
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem two_orientations_price (L:PathLaw stationary):∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧
  ∀ ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:Fin 4→PathLaw (windowKernel a b))
    (S:Fin 4→Set ℝ), (∀i,(S i).Nonempty)→(∀i,∀x∈S i,a≤exp x ∧ exp x≤b)→
    ∀(D:ℝ)(c:Fin 4→ℝ)(flip:Bool),0≤D→
    (∀i,physicalTerminal flip i=true→∀x∈S i,x≤c i)→
    ∀(k:Fin 4→ℝ→ℝ),(∀i,Continuous (k i))→(∀i,∀t∈S i,0≤k i t)→
    (Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S (fun i t=>k i t+D*blockProfile (c i) t))≤
      (C*(1+D)^(6*(β+ε)))*(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S k):=by
  classical
  obtain ⟨β,hβ,rate,J⟩:=heterogeneous_kac_price L
  refine ⟨β,hβ,rate,?_⟩;intro ε he
  obtain ⟨C,c0,F⟩:=J ε he
  refine ⟨C^4,pow_pos c0 _,?_⟩
  intro a b ha hab Q S ne bands D c flip d0 term k ck hk
  have metric(f:Fin 4→ℝ→ℝ):(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S f)=∏i,(Q i).μ.real (below (Q i).X (S i) (f i)):=by
    simp only [fourEvents,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have pos:0<1+D:=by linarith only [d0]
  have p(i:Fin 4):=(F ha hab (Q i) (S i) (ne i) (k i) (ck i) (bands i) (hk i) (c i) (d0)
      (physicalTerminal (flip) i) (term i))
  rw [metric,metric]
  apply (Finset.prod_le_prod₀ (fun _ _=>measureReal_nonneg) (fun i _=>p i)).trans_eq
  rw [Finset.prod_mul_distrib]
  congr 1
  exact orientation_price_identity flip pos C (β+ε)
#print axioms two_orientations_price
end KiwiLean.R033
