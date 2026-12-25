import KiwiLean.R007.PhysicalHeightRemoval
import KiwiLean.R007.DyadicSoftWall
/-! Honest exhaustion on the original raw countable grid. Arbitrary
isonormal representatives need not be samplewise bounded on the null
exception; no change of the original path sampler is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real

theorem physical_height_escape_ae {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {A:ℕ→Set Ω}{B:Set Ω} (mono:Monotone A) (ex:∀ᵐw ∂ν,w∈B→∃m,w∈A m)
    (me:∀m,MeasurableSet (A m)){Z C v G d:ℝ}
    (Z0:0≤Z)(C0:0≤C)(v0:0≤v)(G0:0≤G)(dp:0<d)(vd:v<d)
    (cap:∀m,ν.real (A m)≤Z*C*v^m)
    (err:∀m,(ν.restrict (A (m+1))).real (B\A m)≤ν.real (A (m+1))*G/d^m)(h:ℕ):
    ν.real (B\A h)≤(Z*C*v*G)*(v/d)^h/(1-v/d):=by
  let D:=B∩⋃i,A i
  have E:∀w∈D,∃m,w∈A m:=fun _ hw=>mem_iUnion.mp hw.2
  have Et:∀i,(ν.restrict (A (i+1))).real (D\A i)≤ν.real (A (i+1))*G/d^i:=by
    intro i
    apply (measureReal_mono _ (measure_ne_top (ν.restrict (A (i+1))) _)).trans (err i)
    exact fun _ hw=>⟨hw.1.1,hw.2⟩
  have s:B\A h=ᵐ[ν] D\A h:=by
    filter_upwards [ex] with w hw
    apply propext;constructor
    · exact fun wh=>⟨⟨wh.1,mem_iUnion.mpr (hw wh.1)⟩,wh.2⟩
    · exact fun wh=>⟨wh.1.1,wh.2⟩
  rw [measureReal_congr s]
  exact physical_height_escape ν mono E me Z0 C0 v0 G0 dp vd cap Et h

theorem raw_grid_dyadic_exhausts {Ω:Type*}[MeasurableSpace Ω]{P:Measure Ω}
    {T η:ℝ}(non:0≤η)(rep raw:ℝ→Ω→ℝ)(q:ℚ→ℝ)(mem:∀j,q j∈Icc 0 T)
    (cont:∀z,ContinuousOn (fun t=>rep t z) (Icc 0 T))(eq:∀j,raw (q j)=ᵐ[P]rep (q j)):
    ∀ᵐz ∂P,∃m:ℕ,∀j,raw (q j) z≤(2:ℝ)^m*exp (-η*endDepth T (q j)):=by
  filter_upwards [ae_all_iff.mpr eq] with z hz
  obtain ⟨m,hm⟩:=dyadic_overWall_exhaust T non rep cont z
  exact ⟨m,fun j=>(hz j).le.trans (hm (q j) (mem j))⟩
#print axioms physical_height_escape_ae
#print axioms raw_grid_dyadic_exhausts
end KiwiLean.R007.Gaussian
