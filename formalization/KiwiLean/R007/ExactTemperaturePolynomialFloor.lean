import KiwiLean.R007.ExactTemperatureFloor
import KiwiLean.R007.ExactTemperatureTransfer
import KiwiLean.R007.PaddedPhysicalIdentity
/-! An explicit inverse quadratic (in the physical side scale) floor.
A disjoint-fiber ballot bound is paid only once, then Markov controls
the average true Gibbs area. No persistence or local limit needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open ProbabilityTheory MeasureTheory Filter Finset Real Set KiwiLean.R007.Switch
open scoped ENNReal NNReal Classical

theorem fiber_floor_once (q:Tilt) (K d:ℕ) :
    (pairLaw q d).real {v|sizeOfArrays d v≤K}≤ (1+(K:ℝ))*(pairLaw q d).real (event d):=by
  let μ:=pairLaw q d
  let F:=fun n:Fin (K+1)=>sizeFiber n.val d
  let G:=fun n:Fin (K+1)=>eventAt n.val d Prior
  have E : {v|sizeOfArrays d v≤K} = ⋃n,F n := by
    ext z;rw [mem_iUnion]
    exact ⟨fun h=>⟨⟨sizeOfArrays d z,by change sizeOfArrays d z ≤ K at h;omega⟩,rfl⟩,
      fun ⟨j,h⟩=>by change sizeOfArrays d z=j.val at h;change sizeOfArrays d z≤K;omega⟩
  have dj:Pairwise (fun i j=>Disjoint (G i) (G j)):=by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro z ⟨u,rfl⟩ ⟨v,hv⟩
    have H:=congrArg (sizeOfArrays d) hv
    have U:sizeOfArrays d u.val.val=i.val:=u.val.property
    have V:sizeOfArrays d v.val.val=j.val:=v.val.property
    change sizeOfArrays d v.val.val=sizeOfArrays d u.val.val at H
    exact ne (Fin.ext (U.symm.trans (H.symm.trans V)))
  have sub:(⋃n,G n)⊆event d:=by
    rintro z hz
    obtain ⟨j,x,rfl⟩:=mem_iUnion.mp hz
    apply (accepted_iff _).mpr
    intro k hk;have H:=x.property k hk
    change cappedMass k x.val.val.1+0≤cappedMass k x.val.val.2 at H
    change 0≤(cappedMass k x.val.val.2:ℝ)-cappedMass k x.val.val.1
    exact sub_nonneg.mpr (by exact_mod_cast (show cappedMass k x.val.val.1≤cappedMass k x.val.val.2 by omega))
  rw [E]
  apply (measureReal_iUnion_fintype_le F).trans
  calc _ ≤ ∑i, (1+(K:ℝ))*μ.real (G i) :=by
          apply sum_le_sum;intro i _
          exact (fiber_conjugate_price q i.val d).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show 1+i.val≤1+K by omega)) measureReal_nonneg)
       _ = (1+(K:ℝ))*μ.real (⋃n,G n) :=by
          rw [←mul_sum,measureReal_iUnion_fintype dj (fun i=>(Set.to_countable (G i)).measurableSet)]
       _ ≤ _ :=mul_le_mul_of_nonneg_left (measureReal_mono sub) (by positivity)

theorem true_size_expectation {M:ℝ}(mp:0<M)(d:ℕ):
    let q:=boltzTilt M mp;let μ:=pairLaw q d;let f:=fun v:ArrayPair d=>(sizeOfArrays d v:ℝ)
    Integrable f μ ∧ (∫v,f v ∂μ)≤(d:ℝ)^2+2*d*M:=by
  intro q μ f
  let Q:=packetLaw q 0 d
  let W:=wingLaw q d
  let G:=fun z:Fin d→ℕ=>(arrayMass z:ℝ)
  let hc:=fun i:Fin d=>geomSuccess q (0+i.val)
  have wf:MeasurePreserving (arrayMass:(Fin d→ℕ)→ℕ) W Q:=by
    have hh : (arrayMass:(Fin d→ℕ)→ℕ)=blockCharge 1:=by
      funext x;unfold arrayMass blockCharge;apply sum_congr rfl;intro i _;rw[Nat.add_comm i.val 1]
    rw[hh];simpa only [Q,W,bridgePacket,wingLaw,blockLaw,Nat.zero_add] using packet_charge_law q 0 d
  have PM:=packet_mean q 0 d
  have I:Integrable G W:=wf.integrable_comp_of_integrable PM.1
  have E:(∫z,G z ∂W)=chargeMean 1 hc:= (wf.hasLaw.integral_comp (f:=fun n:ℕ=>(n:ℝ)) (measurable_of_countable _).aestronglyMeasurable).trans PM.2
  have point(i:Fin d):(((0+1:ℕ):ℝ)+(i.val:ℝ))*geoMean (hc i)≤M:=by
    let x:=(((0+i.val:ℕ):ℝ)+1)/M
    have xp:0<x:=by dsimp only [x];positivity
    have hs:hc i=expSuccess x xp:=boltzmann_success_as_exp M mp _
    rw [hs]
    have B:=mul_le_mul_of_nonneg_left (scaled_geom_mean_le_one x xp).2 mp.le
    have Z:((0+1:ℕ):ℝ)+(i.val:ℝ)=M*x:=by dsimp[x];field_simp;ring
    rw [Z,mul_assoc];simpa only [mul_one] using B
  have bound:(∫z,G z ∂W)≤(d:ℝ)*M:=E.le.trans ((sum_le_sum (s:=univ) (fun i _=>point i)).trans_eq (by simp))
  have L:Integrable (fun z:ArrayPair d=>G z.1) μ:=I.comp_fst W
  have R:Integrable (fun z:ArrayPair d=>G z.2) μ:=I.comp_snd W
  have eq:f=(fun z:ArrayPair d=>((d:ℝ)^2+G z.1)+G z.2):=by
    funext z;simp[f,G,sizeOfArrays]
  rw[eq];refine ⟨((integrable_const _).add L).add R,?_⟩
  have C:Integrable (fun _:ArrayPair d=>(d:ℝ)^2) μ:=integrable_const _
  have CL:Integrable (fun z:ArrayPair d=>(d:ℝ)^2+G z.1) μ:=C.add L
  rw [integral_add CL R,integral_add C L]
  dsimp only [μ,pairLaw]
  rw[integral_fun_fst,integral_fun_snd,integral_const,probReal_univ,one_smul,probReal_univ,one_smul]
  linarith only [bound]

theorem quadratic_price_floor {M:ℝ}(mp:0<M) {d K:ℕ}(kp:0<K)
    (budget:2*((d:ℝ)^2+2*d*M)≤K):
    1/2 ≤(1+(K:ℝ))*(pairLaw (boltzTilt M mp) d).real (event d):=by
  let q:=boltzTilt M mp;let μ:=pairLaw q d
  let f:=fun z:ArrayPair d=>(sizeOfArrays d z:ℝ)
  let S:={z:ArrayPair d|sizeOfArrays d z≤K}
  have E:=true_size_expectation mp d
  have b:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ (fun z=>Nat.cast_nonneg (α:=ℝ) (sizeOfArrays d z))) E.1 (K:ℝ)
  have sub:Sᶜ⊆{z|(K:ℝ)≤f z}:=by intro z hz;change ¬sizeOfArrays d z≤K at hz;change (K:ℝ)≤(sizeOfArrays d z:ℝ);exact_mod_cast (le_of_not_ge hz)
  have B:=mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) sub) (Nat.cast_nonneg (α:=ℝ) K)
  rw [measureReal_compl (Set.to_countable S).measurableSet,probReal_univ] at B
  have pK:0<(K:ℝ):=by exact_mod_cast kp
  have h:1/2≤μ.real S:= by
    apply le_of_mul_le_mul_left _ pK
    nlinarith only [B,b,E.2,budget]
  exact h.trans (fiber_floor_once q K d)

#print axioms quadratic_price_floor
end KiwiLean.R007.BlockFourier.Temperature

