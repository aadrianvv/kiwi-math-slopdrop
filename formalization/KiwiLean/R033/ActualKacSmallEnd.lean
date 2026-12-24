import KiwiLean.R033.IIDBackground
import KiwiLean.R033.FiniteKacWitness
/-! Full finite iid Kac polynomial (no artificial deterministic remainder).
A deterministic number of the lowest even monomials is exposed; every other
coefficient is integrated under its actual independent law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem finite_kac_small_end (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a C:ℝ,0<a ∧ 0<C ∧ ∀(N n:ℕ),0<N→2*N≤n→∀(I:Set ℝ),IsCompact I→∀{d δ:ℝ},0≤d→d≤1→
    (∀x∈I,d≤|x|)→0≤δ→2*δ<a*d^(2*N)→
    (Measure.pi (fun _:Fin n=>ν)).real (kacNear n I δ) ≤ C/√(N:ℝ):=by
  classical
  obtain ⟨a,C,ha,hC,D⟩:=iid_background_rate ν nc
  refine ⟨a,C,ha,hC,?_⟩
  intro N n hN nN I hI d δ hd d1 sep ep gap
  let emb:Fin N↪Fin n:=⟨fun i=>⟨2*i.val,by omega⟩,fun i j h=>Fin.ext (by have :=congrArg Fin.val h;dsimp at this;omega)⟩
  let S:=Set.range emb
  let β:=↥Sᶜ
  let f:Fin N ≃ ↥S:=Equiv.ofInjective emb emb.injective
  let T:(Fin N⊕β)≃Fin n:=(Equiv.sumCongr f (Equiv.refl β)).trans (Equiv.Set.sumCompl S)
  let V:=Measure.pi (fun _:Fin N=>ν)
  let W:=Measure.pi (fun _:β=>ν)
  let J:=MeasurableEquiv.sumPiEquivProdPi (fun _:Fin N⊕β=>ℝ)
  let E:=MeasurableEquiv.piCongrLeft (fun _:Fin n=>ℝ) T
  let F:=fun z:(β→ℝ)×(Fin N→ℝ)=>E (J.symm z.swap)
  have law:MeasurePreserving F (W.prod V) (Measure.pi fun _:Fin n=>ν):=
    (measurePreserving_piCongrLeft (fun _:Fin n=>ν) T).comp
      ((measurePreserving_sumPiEquivProdPi_symm (fun _:Fin N⊕β=>ν)).comp Measure.measurePreserving_swap)
  let B:=fun z:(β→ℝ)×ℝ=>∑j:β,z.1 j*z.2^(j.val.val)
  have cB:Continuous B:=by dsimp only [B];fun_prop
  have eq(z:(β→ℝ)×(Fin N→ℝ)) (x:ℝ):finiteKac n (F z) x=evenPoly N (fun y=>B (z.1,y)) z.2 x:=by
    unfold finiteKac
    rw [←T.sum_comp (fun j=>(F z) j*x^j.val),Fintype.sum_sum_type]
    have left(i:Fin N):(F z) (T (.inl i))=z.2 i:=by dsimp only [F,E];rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
    have right(i:β):(F z) (T (.inr i))=z.1 i:=by dsimp only [F,E];rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
    have il(i:Fin N):(T (.inl i)).val=2*i.val:=rfl
    have ir(i:β):(T (.inr i)).val=i.val.val:=rfl
    have Aeq:(∑i:Fin N,(F z) (T (.inl i))*x^(T (.inl i)).val)=∑i:Fin N,z.2 i*x^(2*i.val):=by
      apply sum_congr rfl;intro i _;rw [left i,il i]
    have Beq:(∑i:β,(F z) (T (.inr i))*x^(T (.inr i)).val)=B (z.1,x):=by
      apply sum_congr rfl;intro i _;rw [right i,ir i]
    exact (congrArg₂ (·+·) Aeq Beq).trans (add_comm _ _)
  have pre:F ⁻¹' (kacNear n I δ)={z|z.2∈nearCoefficients N (fun x=>B (z.1,x)) I δ}:=by ext z;simp only [Set.mem_preimage,kacNear,nearCoefficients,Set.mem_ofPred,eq]
  have meas:MeasurableSet (kacNear n I δ):=(kacNear_closed n I hI δ).measurableSet
  have raw:=congrArg ENNReal.toReal (law.measure_preimage meas.nullMeasurableSet)
  rw [pre] at raw
  exact raw.symm.trans_le (D N hN W B cB I hI hd d1 sep ep gap)
#print axioms finite_kac_small_end
end KiwiLean.R033
