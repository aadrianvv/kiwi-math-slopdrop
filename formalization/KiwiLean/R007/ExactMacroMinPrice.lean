import KiwiLean.R007.TerminalReserve
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! An actual geometric anti-concentration estimate for a whole
macroscopic cut minimum, not a union bound over the individual cuts.
One wing on a consecutive block below the earliest tested cut contributes
its single integer area to EVERY readout. Therefore one genuine lattice
atom estimate handles an arbitrary outside-dependent, signed threshold. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real Set
open scoped ENNReal NNReal Classical

def strip {Ω:Type*} (T:Ω→ℤ) (u:ℤ) (s:ℕ) :Set (Ω×ℕ):=
  {z|u≤T z.1+(z.2:ℤ) ∧ T z.1+(z.2:ℤ)≤u+s}

theorem random_strip {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)(ν:Measure ℕ)[SFinite ν]
 (T:Ω→ℤ)(me:Measurable T)(u:ℤ)(s:ℕ)(c:ℝ≥0∞)(cap:∀m:ℕ, ν {m}≤c):
 (μ.prod ν) (strip T u s) ≤ ((s:ℝ≥0∞)+1)*c*μ univ:=by
  let V:=strip T u s
  have sm:MeasurableSet V :=by
    let h:Measurable (fun z:Ω×ℕ=>T z.1+(z.2:ℤ)) :=(me.comp measurable_fst).add ((measurable_of_countable (fun k:ℕ=>(k:ℤ))).comp measurable_snd)
    exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)
  rw [Measure.prod_apply sm]
  calc
    _ ≤ ∫⁻ _:Ω, ((s:ℝ≥0∞)+1)*c ∂μ := by
      apply lintegral_mono;intro x
      let F:=fun j:Fin (s+1)=>({(u+(j.val:ℤ)-T x).toNat}:Set ℕ)
      have sub:(Prod.mk x)⁻¹' V ⊆ ⋃j,F j:=by
        intro z hz
        change u≤T x+(z:ℤ) ∧ T x+(z:ℤ)≤u+s at hz
        let j:Fin (s+1):=⟨(T x+(z:ℤ)-u).toNat,by omega⟩
        apply mem_iUnion.mpr;refine ⟨j,?_⟩
        change z=(u+((T x+(z:ℤ)-u).toNat:ℤ)-T x).toNat
        omega
      exact (measure_mono sub).trans ((measure_iUnion_le F).trans ((ENNReal.tsum_le_tsum (fun j=>cap _)).trans_eq (by simp)))
    _ = _ := by simp

theorem integer_min_add {D:Type*}[Fintype D][Nonempty D] (g:D→ℤ) (z:ℕ) :
   univ.inf' univ_nonempty (fun k=>g k+(z:ℤ)) = univ.inf' univ_nonempty g+(z:ℤ):=by
  apply le_antisymm
  · obtain ⟨k,_,ek⟩:=exists_mem_eq_inf' univ_nonempty g
    rw [ek];apply inf'_le _ (mem_univ k)
  · apply le_inf';intro k _
    exact add_le_add_left (inf'_le g (mem_univ k)) (z:ℤ)

theorem block_min_price {Ω D:Type*} [MeasurableSpace Ω] [Fintype D] [Nonempty D]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (g:Ω→D→ℤ)
    (mg:Measurable (fun z=>univ.inf' univ_nonempty (g z))) (u:ℤ)(s:ℕ)
    (M:ℝ)(mp:0<M)(C:ℝ)(N b:ℕ)(np:1≤N)(bounded:((b+2*N:ℕ):ℝ)≤C*M):
    let q:=boltzTilt M mp;let p:=fun i:Fin (2*N)=>geomSuccess q (b+i.val)
    let e:=fun z:Ω×(Fin (2*N)→ℕ)=>univ.inf' univ_nonempty (fun k=>g z.1 k+(blockCharge (b+1) z.2:ℤ))
    let r:=exp (-C)
    let A:=(sqrt (128*Real.pi/r)+(2*Real.pi)*(1/(r/64)^2))/((N:ℝ)*sqrt N*(2*Real.pi))
    (μ.prod (blockLaw p)) {z|u≤e z ∧ e z≤u+s} ≤ ((s:ℝ≥0∞)+1)*ENNReal.ofReal A:=by
  intro q p e r A
  let ν:=chargeLaw (b+1) p
  let T:=fun z:Ω=>univ.inf' univ_nonempty (g z)
  have Dm:MeasurePreserving (blockCharge (b+1)) (blockLaw p) ν:=⟨measurable_of_countable _,rfl⟩
  let H:=((MeasurePreserving.id μ).prod Dm)
  have P(ℓ:ℕ):ν {ℓ}≤ENNReal.ofReal A:=by
    have B:=terminal_boltzmann_atom M mp C N b np bounded ℓ
    have po:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
    have de:0<(N:ℝ)*sqrt N*(2*Real.pi):=by positivity
    have W:ν.real {ℓ}≤A:=by
      apply (le_div_iff₀ de).mpr
      simpa only [ν,p,q,r,mul_assoc,mul_left_comm,mul_comm] using B
    simpa only [ofReal_measureReal (μ:=ν) (s:={ℓ}) (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal W
  have sm:MeasurableSet (strip T u s):=by
    have h:Measurable (fun z:Ω×ℕ=>T z.1+(z.2:ℤ)) :=(mg.comp measurable_fst).add ((measurable_of_countable (fun k:ℕ=>(k:ℤ))).comp measurable_snd)
    exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)
  have eq:{z:Ω×(Fin (2*N)→ℕ)|u≤e z ∧ e z≤u+s}=(Prod.map id (blockCharge (b+1)))⁻¹' strip T u s:=by
    ext z;change (u≤e z ∧ e z≤u+s)↔(u≤T z.1+(blockCharge (b+1) z.2:ℤ) ∧ T z.1+(blockCharge (b+1) z.2:ℤ)≤u+s)
    dsimp only [e,T];rw [integer_min_add]
  rw [eq,H.measure_preimage sm.nullMeasurableSet]
  simpa only [measure_univ,mul_one] using random_strip μ ν T mg u s (ENNReal.ofReal A) P

#print axioms block_min_price
end KiwiLean.R007.BlockFourier.EndpointPacket
