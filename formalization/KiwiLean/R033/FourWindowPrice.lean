import KiwiLean.R033.AsymmetricWallPrice
import Mathlib.MeasureTheory.Constructions.Pi
/-! Product of the four independent reference channels: one physical
coefficient block perturbs two own channels at its position, and two
opposite channels at their far end. The aggregate rate power is 6(b+ε),
not four times an unquantified barrier constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal BigOperators
def terminalSide (i:Fin 4):Bool:=decide (2 ≤ i.val)
def fourEvents {a b:ℝ} (Q:Fin 4→PathLaw (windowKernel a b)) (S:Fin 4→Set ℝ)
    (k:Fin 4→ℝ→ℝ):Set ((i:Fin 4)→(Q i).Ω):=Set.univ.pi (fun i=> below (Q i).X (S i) (k i))
theorem four_window_price (L:PathLaw stationary):∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧
  ∀ ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:Fin 4→PathLaw (windowKernel a b))
    (S:Fin 4→Set ℝ), (∀i,(S i).Nonempty)→∀(k:Fin 4→ℝ→ℝ),(∀i,Continuous (k i))→
    (∀i,∀x∈S i,a≤exp x ∧ exp x≤b)→(∀i,∀x∈S i,0≤k i x)→
    ∀(s:Fin 4→ℝ) {D:ℝ},0≤D→(∀i:Fin 4,2 ≤ i.val→∀x∈S i,x≤s i)→
    (Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S (fun i t=>k i t+D*blockProfile (s i) t))≤
      C*(1+D)^(6*(β+ε))*(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S k):=by
  obtain ⟨β,hβ,rate,J⟩:=heterogeneous_kac_price L
  refine ⟨β,hβ,rate,?_⟩;intro ε he
  obtain ⟨C,c0,F⟩:=J ε he
  refine ⟨C^4,pow_pos c0 _,?_⟩
  intro a b ha hab Q S ne k ck band hk s D hd opp
  let w:=fun i:Fin 4=>if terminalSide i then (1/2:ℝ) else 5/2
  have pos:0<1+D:=by linarith only [hd]
  have p(i:Fin 4):=(F ha hab (Q i) (S i) (ne i) (k i) (ck i) (band i) (hk i) (s i) hd (terminalSide i)
    (fun h=>opp i (of_decide_eq_true h)))
  have metric(f:Fin 4→ℝ→ℝ):(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S f)=
      ∏i,(Q i).μ.real (below (Q i).X (S i) (f i)):=by
    simp only [fourEvents,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rw [metric,metric]
  apply (Finset.prod_le_prod₀ (fun _ _=>measureReal_nonneg) (fun i _=>p i)).trans_eq
  rw [Finset.prod_mul_distrib]
  congr 1
  change (∏ i:Fin 4,C*(1+D)^(w i*(β+ε)))=C^4*(1+D)^(6*(β+ε))
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  simp_rw [Real.rpow_def_of_pos pos]
  rw [←Real.exp_sum]
  congr 1
  rw [Fin.sum_univ_four]
  norm_num [w,terminalSide];ring
#print axioms four_window_price
end KiwiLean.R033
