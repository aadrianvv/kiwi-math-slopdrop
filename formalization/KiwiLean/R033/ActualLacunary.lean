import KiwiLean.R033.LacunaryBand
import KiwiLean.R033.FiniteKacWitness
/-! An actual ordinary iid Kac polynomial on the full product law. Expose
regularly spaced even coefficients, integrate the entire remaining
background, and bound the continuum near-contact probability exponentially. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem finite_kac_lacunary (ν:Measure ℝ) [IsProbabilityMeasure ν] {k:ℕ} (hk:0<k) (ke:Even k)
    (N n:ℕ) (nN:k*N≤n) (I:Set ℝ) (hI:IsCompact I) {a A d r δ:ℝ}
    (ha:0<a) (A0:0≤A) (d0:0≤d) (dr:d≤r) (r0:r<1) (rng:∀x∈I,d≤|x| ∧ |x|≤r)
    (thin:2*A*r^k≤a*(1-r^k)) (gap:2*δ<(a/2)*d^(k*N)):
    (Measure.pi (fun _:Fin n=>ν)).real (kacNear n I δ) ≤ (1-(ν.prod ν).real (boundedGood a A)/2)^N:=by
  classical
  let emb:Fin N↪Fin n:=⟨fun i=>⟨k*i.val,(Nat.mul_lt_mul_of_pos_left i.isLt hk).trans_le nN⟩,
    fun i j h=>Fin.ext (Nat.eq_of_mul_eq_mul_left hk (congrArg Fin.val h))⟩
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
  have eq(z:(β→ℝ)×(Fin N→ℝ)) (x:ℝ):finiteKac n (F z) x=spacedPoly N (fun y=>B (z.1,y)) (fun y=>y^k) z.2 x:=by
    unfold finiteKac
    rw [←T.sum_comp (fun j=>(F z) j*x^j.val),Fintype.sum_sum_type]
    have left(i:Fin N):(F z) (T (.inl i))=z.2 i:=by dsimp only [F,E];rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
    have right(i:β):(F z) (T (.inr i))=z.1 i:=by dsimp only [F,E];rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
    have il(i:Fin N):(T (.inl i)).val=k*i.val:=rfl
    have ir(i:β):(T (.inr i)).val=i.val.val:=rfl
    have Aeq:(∑i:Fin N,(F z) (T (.inl i))*x^(T (.inl i)).val)=∑i:Fin N,z.2 i*(x^k)^i.val:=by
      apply sum_congr rfl;intro i _;rw [left i,il i,pow_mul]
    have Beq:(∑i:β,(F z) (T (.inr i))*x^(T (.inr i)).val)=B (z.1,x):=by
      apply sum_congr rfl;intro i _;rw [right i,ir i]
    exact (congrArg₂ (·+·) Aeq Beq).trans (add_comm _ _)
  let H:=F ⁻¹' kacNear n I δ
  have meas:MeasurableSet (kacNear n I δ):=(kacNear_closed n I hI δ).measurableSet
  have me:MeasurableSet H:=law.measurable meas
  let p:=(ν.prod ν).real (boundedGood a A)
  have pp:0≤(1-p/2)^N:=by have z:p≤1:=measureReal_le_one;apply pow_nonneg;linarith
  have point(z:β→ℝ):V (Prod.mk z ⁻¹' H)≤ENNReal.ofReal ((1-p/2)^N):=by
    apply (ENNReal.toReal_le_toReal (measure_ne_top V _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal pp]
    have pre:Prod.mk z ⁻¹' H=spacedNear N (fun x=>B (z,x)) (fun x=>x^k) I δ:=by
      ext w
      change ((∀x∈I,-δ≤finiteKac n (F (z,w)) x)∧∃x∈I,finiteKac n (F (z,w)) x≤δ) ↔ _
      change _ ↔ ((∀x∈I,-δ≤spacedPoly N (fun y=>B (z,y)) (fun y=>y^k) w x) ∧ ∃x∈I,spacedPoly N (fun y=>B (z,y)) (fun y=>y^k) w x≤δ)
      simp only [eq]
    rw [pre]
    have terms:∀x∈I,d^k≤x^k ∧ x^k≤r^k:=by
      intro x hx
      rw [←abs_of_nonneg (ke.pow_nonneg x),←pow_abs]
      exact ⟨pow_le_pow_left₀ d0 (rng x hx).1 k,pow_le_pow_left₀ (abs_nonneg x) (rng x hx).2 k⟩
    exact iid_lacunary_min_band ν N _ _ (cB.comp (continuous_const.prodMk continuous_id)) (continuous_id.pow k) I hI
      ha A0 (pow_nonneg d0 k) (pow_le_pow_left₀ d0 dr k) (pow_lt_one₀ (d0.trans dr) r0 hk.ne') terms thin
      (by simpa only [pow_mul] using gap)
  have total:(W.prod V) H≤ENNReal.ofReal ((1-p/2)^N):=by rw [Measure.prod_apply me];exact (lintegral_mono point).trans_eq (by simp)
  have hrep:(W.prod V) H=(Measure.pi (fun _:Fin n=>ν)) (kacNear n I δ):=law.measure_preimage meas.nullMeasurableSet
  rw [hrep] at total
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top total).trans_eq (ENNReal.toReal_ofReal pp)
#print axioms finite_kac_lacunary
end KiwiLean.R033
