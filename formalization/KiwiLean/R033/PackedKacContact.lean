import KiwiLean.R033.LacunarySuperpoly
import KiwiLean.R033.DyadSequenceLaw
/-! An arbitrary space carrying the original full iid law inherits the
superpolynomial compact-contact bound, with no density, symmetry, or moment
beyond nondegeneracy. This is the ordinary side of the rare-prefix transfer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem packed_kac_contact_decay {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](X:Y→ℕ→ℝ)
    (raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (I:Set ℝ)(hI:IsCompact I){d r s:ℝ}(d0:0<d)(dr:d≤r)(r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r)(s0:0≤s)(s1:s<1)(c:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^c*W.real ((fun (y:Y)(j:Fin n)=>X y j.val) ⁻¹' kacNear n I (s^n))) atTop (𝓝 0):=by
  let V:=Measure.infinitePi (fun _:ℕ=>ν)
  let Y':=fun (i:ℕ)(v:ℕ→ℝ)=>v i
  have ind:iIndepFun Y' V:=iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  have iid(i:ℕ):HasLaw (Y' i) ν V:=(measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i).hasLaw
  have B:=kac_contact_superpolynomial ν nc Y' ind iid I hI d0 dr r1 rng s0 s1 c
  apply B.congr'
  filter_upwards [] with n
  let T:=fun (v:ℕ→ℝ)(j:Fin n)=>v j.val
  have mt:Measurable T:=Measurable.of_eval (fun _=>measurable_pi_apply _)
  have eq(v:ℕ→ℝ)(x:ℝ):finiteKac n (T v) x=(kac n v).eval x:=by
    unfold finiteKac;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>v j*x^j) n]
  let E:=kacNear n I (s^n)
  have H:=congrArg ENNReal.toReal (raw.measure_preimage (mt (kacNear_closed n I hI (s^n)).measurableSet).nullMeasurableSet)
  have eqset:(T ⁻¹' E)={v:ℕ→ℝ|(∀x∈I,-s^n≤(kac n v).eval x)∧∃x∈I,(kac n v).eval x≤s^n}:=by
    ext v;simp only [Set.mem_preimage,E,kacNear,Set.mem_ofPred,eq]
  congr 1
  change V.real {v:ℕ→ℝ|(∀x∈I,-s^n≤(kac n v).eval x)∧∃x∈I,(kac n v).eval x≤s^n}=
    W.real (X ⁻¹' (T ⁻¹' E))
  rw [←eqset];exact H.symm

theorem unit_centered_nonconstant (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (m:(∫x,x ∂ν)=0)(v:(∫x,x^2 ∂ν)=1):
    ∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c):=by
  intro c e
  have cm:(∫x,x ∂ν)=c:=by simpa using integral_congr_ae e
  have z:c=0:=cm.symm.trans m
  have ce:(fun x:ℝ=>x^2) =ᵐ[ν] fun _=>c^2:=by
    filter_upwards [e] with x hx; exact congrArg (fun y:ℝ=>y^2) hx
  have v':(∫x,x^2 ∂ν)=c^2:=by simpa using integral_congr_ae ce
  rw [z,v] at v';norm_num at v'
#print axioms packed_kac_contact_decay
#print axioms unit_centered_nonconstant
end KiwiLean.R033
