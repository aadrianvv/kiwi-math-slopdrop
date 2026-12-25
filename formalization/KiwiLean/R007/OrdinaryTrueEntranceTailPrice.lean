import KiwiLean.R007.OrdinaryEntrancePacketTail
import KiwiLean.R007.OrdinaryPermanentSample
import KiwiLean.R007.OrdinaryPhysicalTruncation
/-! The true finite entrance can drop every packet of index J or higher.
The error is uniform over all cuts k≤K, temperatures, horizons, and
countably retained barriers, on the relative survival scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def permanentPacket {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)(z:PermanentSample Ω m):ArrayPair (packetCount b):=
  let f:=roundedSeedValues (singletonFree b) (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
    (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (packetHeat M b)
  (f (permanentWingInput J M false z b) (z.2 b).1,f (permanentWingInput J M true z b) (z.2 b).2)

def permanentSuffixRaw {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(j k:ℕ)(z:PermanentSample Ω m):ℝ:=
  ∑i:Fin (Nat.log 2 m+1-j),rawPart (packetStart (tailAddress m j i)) k
    (permanentPacket J hm mp lim (tailAddress m j i) z)

theorem true_entrance_suffix_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M){T:ℝ}{ι:Type}[Countable ι]
      (t h:ι→ℝ)(_T1:1≤T)(_Tbig:Real.log ((m:ℝ)+1)≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
      (K j:ℕ)(_kp:0<K)(_kj:K≤2^j){δ:ℝ},0<δ→
      let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
      let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      Q.real {z|∃k:ℕ,0<k∧k≤K∧δ<|permanentSuffixRaw J hm mp lim j k z|/M}≤
        P.real A*(C*K/δ)*entranceTailQ^j:=by
  obtain ⟨Cg,fin,S⟩:=physical_family_ends law
  let q:=entranceTailQ
  have gp:=entranceTailQ_mem
  refine ⟨Cg.toReal*sqrt 6/(1-q),div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sqrt_nonneg _)) (sub_nonneg.mpr gp.2.le),?_⟩
  intro m hm M mp lim T ι _ t h time len times levels K j kp kj δ dp A Q
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  let y:=M*δ/K
  have yp:0<y:=div_pos (mul_pos mp dp) kr
  let U:=fun (k:ℕ)(z:PermanentSample Ω m)=>permanentSuffixRaw J hm mp lim j k z
  let F:=tailAddress m j
  let E:Set (PermanentSample Ω m):={z|∃k:ℕ,0<k ∧ (∀i,k≤packetStart (F i)) ∧ y*k≤|U k z|}
  have H:= (S hm mp lim t h time len times levels (Nat.log 2 m+1-j) F y).1
  change ENNReal.ofReal y*Q E≤(P A*Cg)*ENNReal.ofReal _ at H
  have H':=H.trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (entrance_suffix_price m j mp.le)) _)
  have f':(P A*Cg)*ENNReal.ofReal (sqrt 6*M*entranceTailQ^j/(1-entranceTailQ))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top P A) fin) ENNReal.ofReal_ne_top
  have R:=ENNReal.toReal_mono f' H'
  have sn:0≤sqrt 6*M*entranceTailQ^j/(1-entranceTailQ):=
    div_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) mp.le) (pow_nonneg gp.1.le _)) (sub_nonneg.mpr gp.2.le)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal yp.le,
      ENNReal.toReal_ofReal sn] at R
  change y*Q.real E≤P.real A*Cg.toReal*(sqrt 6*M*entranceTailQ^j/(1-entranceTailQ)) at R
  have Ssub:{z|∃k:ℕ,0<k∧k≤K∧δ<|U k z|/M}⊆E:=by
    rintro z ⟨k,pk,hk,sz⟩
    have hkr:(k:ℝ)≤K:=by exact_mod_cast hk
    have ky:y*k≤M*δ:=by calc _≤y*K:=mul_le_mul_of_nonneg_left hkr yp.le
                              _=M*δ:=div_mul_cancel₀ _ kr.ne'
    have price:M*δ≤|U k z|:=by simpa only [mul_comm M δ] using ((lt_div_iff₀ mp).mp sz).le
    exact ⟨k,pk,fun i=>hk.trans (kj.trans (suffix_start_dominates m j i)),ky.trans price⟩
  apply (measureReal_mono Ssub (measure_ne_top Q E)).trans
  apply ((le_div_iff₀' yp).mpr R).trans_eq
  dsimp only [y,q]
  field_simp [mp.ne',dp.ne',kr.ne',(sub_pos.mpr gp.2).ne']
  <;> ring

#print axioms true_entrance_suffix_price
end KiwiLean.R007.BlockApprox
