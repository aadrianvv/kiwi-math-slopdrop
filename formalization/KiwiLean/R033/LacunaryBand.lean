import KiwiLean.R033.LacunaryCount
import KiwiLean.R033.LacunaryAverage
import Mathlib.MeasureTheory.Measure.Support
/-! Atom-safe exponential anticoncentration for an attained spatial
minimum, uniform in an arbitrary continuous background. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem bounded_pair_separation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a:ℝ,0<a ∧ 0<(ν.prod ν).real (boundedGood a (5*a)):=by
  obtain ⟨x,hx,y,hy,xy⟩ : ∃x∈ν.support,∃y∈ν.support,x<y :=by
    by_contra! h
    obtain ⟨c,hc⟩:=Measure.nonempty_support (NeZero.ne ν)
    apply nc c
    filter_upwards [ν.support_mem_ae] with t ht
    exact le_antisymm (h c hc t ht) (h t ht c hc)
  let a:ℝ:=(y-x)/3
  have ha:0<a:=by dsimp only [a];linarith
  let L:=Ioo (x-a) (x+a)
  let H:=Ioo (y-a) (y+a)
  have pl:0<ν L:=(Measure.mem_support_iff_forall _).mp hx _ (Ioo_mem_nhds (by linarith only [ha]) (by linarith only [ha]))
  have pr:0<ν H:=(Measure.mem_support_iff_forall _).mp hy _ (Ioo_mem_nhds (by linarith only [ha]) (by linarith only [ha]))
  have inc:L ×ˢ H ⊆ boundedGood a (5*a):=by
    rintro ⟨u,v⟩ ⟨⟨ul,uh⟩,⟨vl,vh⟩⟩
    change x-a<u at ul
    change u<x+a at uh
    change y-a<v at vl
    change v<y+a at vh
    change a≤v-u ∧ v-u≤5*a
    dsimp only [a] at *;constructor <;>linarith
  refine ⟨a,ha,?_⟩
  apply lt_of_lt_of_le _ (measureReal_mono inc)
  rw [measureReal_prod_prod]
  exact mul_pos (ENNReal.toReal_pos pl.ne' (measure_ne_top _ _)) (ENNReal.toReal_pos pr.ne' (measure_ne_top _ _))

theorem spacedNear_closed (N:ℕ) (B u:ℝ→ℝ) (hB:Continuous B) (hu:Continuous u)
    (I:Set ℝ) (hI:IsCompact I) (δ:ℝ):IsClosed (spacedNear N B u I δ):=by
  let :CompactSpace I:=isCompact_iff_compactSpace.mp hI
  have P:Continuous (fun z:(Fin N→ℝ)×I=>spacedPoly N B u z.1 z.2):=by unfold spacedPoly;fun_prop
  have L:IsClosed (⋂x:I,{v:Fin N→ℝ|-δ≤spacedPoly N B u v x}):=by
    apply isClosed_iInter;intro x
    exact isClosed_le continuous_const (P.comp (continuous_id.prodMk continuous_const))
  have U:=isClosedMap_fst_of_compactSpace _ (isClosed_le P continuous_const (g:=fun _=>δ))
  have E:spacedNear N B u I δ=(⋂x:I,{v:Fin N→ℝ|-δ≤spacedPoly N B u v x})∩
      (Prod.fst '' {z:(Fin N→ℝ)×I|spacedPoly N B u z.1 z.2≤δ}):=by
    ext z;simp [spacedNear]
  rw [E];exact L.inter U

theorem iid_lacunary_min_band (ν:Measure ℝ) [IsProbabilityMeasure ν] (N:ℕ) (B u:ℝ→ℝ)
    (hB:Continuous B) (hu:Continuous u) (I:Set ℝ) (hI:IsCompact I) {a A d r δ:ℝ}
    (ha:0<a) (A0:0≤A) (d0:0≤d) (dr:d≤r) (r1:r<1)
    (rng:∀x∈I,d≤u x ∧ u x≤r) (thin:2*A*r≤a*(1-r)) (gap:2*δ<(a/2)*d^N):
    (Measure.pi (fun _:Fin N=>ν)).real (spacedNear N B u I δ) ≤ (1-(ν.prod ν).real (boundedGood a A)/2)^N:=
  average_sparse_mask ν N _ (boundedGood_meas a A) _ (spacedNear_closed N B u hB hu I hI δ).measurableSet
    (fun v=>sparse_mask_fraction B u I v ha A0 d0 dr r1 rng thin gap)
#print axioms bounded_pair_separation
#print axioms iid_lacunary_min_band
end KiwiLean.R033
