import KiwiLean.R007.OrdinaryPhysicalExperiment
import KiwiLean.R007.OrdinaryAuxiliaryEnds
/-! An actual finite entrance packet is a fixed Borel observation at
every sufficiently large horizon, not just equidistributed with one.
The sum sheet and its seed uniforms are auxiliary, the rotated reserve
does not enter this packet at all, and the reference cell loads lie in
one fixed raw cap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def fixedSeedHeat (L:ℕ) (_:ℕ):ℝ:=1/(L:ℝ)
theorem fixedSeedHeat_pos {L:ℕ}(lp:0<L)(i:ℕ):0<fixedSeedHeat L i:=
  one_div_pos.mpr (by exact_mod_cast lp)
theorem fixedSeedHeat_cap {L:ℕ}(lp:0<L)(i:ℕ):fixedSeedHeat L i≤1:=by
  apply (one_div_le_one_div_of_le zero_lt_one (show 1≤(L:ℝ) by exact_mod_cast lp)).trans
  norm_num

def entranceRaw {L n:ℕ}(lp:0<L)(np:0<n)(e:Bool)
    (z:((Fin n→ℝ)×(Fin n→ℝ))×(unitInterval×unitInterval)):Fin n→ℝ:=
  seedValues (decide (L=1)) n np (fixedSeedHeat L) (fixedSeedHeat_pos lp)
    (fun i _=>fixedSeedHeat_cap lp i) (wingSide e (mixedPair z.1)) (wingSide e z.2)

theorem entrance_raw_measurable {L n:ℕ}(lp:0<L)(np:0<n)(e:Bool):
    Measurable (@entranceRaw L n lp np e):=by
  have B:Measurable (Function.uncurry (seedValues (decide (L=1)) n np
      (fixedSeedHeat L) (fixedSeedHeat_pos lp) (fun i _=>fixedSeedHeat_cap lp i))):=
    (seed_values_exp_law (decide (L=1)) np (fixedSeedHeat L) (fixedSeedHeat_pos lp) (fun i _=>fixedSeedHeat_cap lp i)).measurable
  have M:Measurable (@mixedPair n):=(mixed_cell_pair (fun _=>1) n).measurable
  cases e with
  | false=>exact B.comp ((measurable_fst.comp (M.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd))
  | true=>exact B.comp ((measurable_snd.comp (M.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))

theorem entrance_raw_cap_supported {L n:ℕ}(lp:0<L){R:ℝ}(l:log ((L:ℝ)+n)≤R)(i:Fin n):
    sheetSupported (Ioc 0 R) (logDyadicLoad L i.val (fixedSeedHeat L)):=by
  have h:=log_dyadic_support L n lp (fixedSeedHeat L) i
  have l0:0≤log (L:ℝ):=log_nonneg (by exact_mod_cast lp)
  filter_upwards [h] with t ht o
  exact ht (fun x=>o ⟨l0.trans_lt x.1,x.2.trans l⟩)

theorem original_stable_packet_mark {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)
    (stable:stablePacket b)(e:Bool) (x y z:Fin (packetCount b)→ℝ)(uu:unitInterval×unitInterval):
    let np:0<packetCount b:=(packet_limits hm b).2.1
    let lp:0<packetStart b:=(packet_limits hm b).1
    seedValues (singletonFree b) (packetCount b) np (hybridHeat M b) (hybrid_heat_pos mp b)
      (fun _ hi=>hybrid_heat_cap hm mp lim b hi)
      (wingSide e (realWingChannels (hybridGain b) ((x,y),z))) (wingSide e uu)=
      entranceRaw lp np e ((x,z),uu):=by
  intro np lp
  have G:hybridGain b=fun _=>0:=funext (fun _=>ite_eq_left stable)
  have H:hybridHeat M b=fixedSeedHeat (packetStart b):=funext (fun _=>ite_eq_left stable)
  have first:(fun i:Fin (packetCount b)=>keepGain 0*x i+0*y i)=x:=by
    funext i;simp [keepGain]
  have E:realWingChannels (fun _:Fin (packetCount b)=>0) ((x,y),z)=mixedPair (x,z):=by
    change mixedPair ((fun i=>keepGain 0*x i+0*y i),z)=_
    rw [first]
  simp only [G,E]
  unfold entranceRaw singletonFree
  have C {h₁ h₂:ℕ→ℝ}(e₀:h₁=h₂) (hp₁:∀i,0<h₁ i)(hp₂:∀i,0<h₂ i)
      (c₁:∀i<packetCount b,h₁ i≤1)(c₂:∀i<packetCount b,h₂ i≤1):
      seedValues (decide (packetStart b=1)) (packetCount b) np h₁ hp₁ c₁=
        seedValues (decide (packetStart b=1)) (packetCount b) np h₂ hp₂ c₂:=by
    subst h₂;rfl
  exact congrFun (congrFun (C H _ _ _ _) _) _

theorem entrance_horizon_independent {L n n':ℕ}(lp:0<L)(np:0<n)(np':0<n')(eq:n=n')
    (e:Bool)(x z:Fin n→ℝ)(uu:unitInterval×unitInterval):
    (fun i:Fin n=>entranceRaw lp np' e ((fun j=>x (j.cast eq.symm),fun j=>z (j.cast eq.symm)),uu) (i.cast eq))=
       entranceRaw lp np e ((x,z),uu):=by
  subst n';rfl

#print axioms entrance_raw_measurable
#print axioms entrance_raw_cap_supported
#print axioms original_stable_packet_mark
#print axioms entrance_horizon_independent
end KiwiLean.R007.BlockApprox
