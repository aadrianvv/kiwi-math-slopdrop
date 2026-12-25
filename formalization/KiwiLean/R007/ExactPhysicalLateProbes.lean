import KiwiLean.R007.ExactMacroLoadGram
import KiwiLean.R007.ExactMacroRealGrid
/-! Take the late finite-dimensional CLT for the literal original
Gibbs statistics: the unweighted count, the weighted area and every
real-query partition dominance cut, all together on the same wing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace
inductive LateProbe where
| count
| area
| cut (s:ℝ)

def LateProbe.load : LateProbe → ℝ → ℝ
  | .count => fun _=>1
  | .area => id
  | .cut s => fun x=>min s x

theorem LateProbe.cont (m:LateProbe):Continuous m.load:=by
  cases m with
  | count=>exact continuous_const
  | area=>exact continuous_id
  | cut s=>exact continuous_const.inf continuous_id

def probeMap {j:ℕ}(m:Fin j→LateProbe)(x:ℝ):EuclideanSpace ℝ (Fin j):=
  WithLp.toLp 2 (fun r=>(m r).load x)

theorem probeMap_continuous {j:ℕ}(m:Fin j→LateProbe):Continuous (probeMap m):=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r=>(m r).cont)

def LateProbe.read {w:ℕ}(M:ℝ)(L:ℕ)(v:Fin w→ℝ):LateProbe→ℝ
  | .count=>(∑i,v i)/sqrt M
  | .area=>(∑i,((L+i.val+1:ℕ):ℝ)*v i)/(M*sqrt M)
  | .cut s=>realCut L (M*s) v/(M*sqrt M)

def originalProbeRecord {j w:ℕ}(M:ℝ)(L:ℕ)(p:Fin w→unitInterval)(m:Fin j→LateProbe)
    (z:Fin w→ℕ):EuclideanSpace ℝ (Fin j):=
  WithLp.toLp 2 (fun r=>(m r).read M L (fun i=>centeredGeo (p i) (z i)))

theorem originalProbeRecord_eq {j w:ℕ}{M:ℝ}(mp:0<M)(L:ℕ)(p:Fin w→unitInterval)
    (m:Fin j→LateProbe)(z:Fin w→ℕ):
    originalProbeRecord M L p m z = vectorRecord p (loadRow M L (probeMap m)) z:=by
  ext r
  let V:=fun i:Fin w=>centeredGeo (p i) (z i)
  let pick:EuclideanSpace ℝ (Fin j)→L[ℝ]ℝ:=PiLp.proj 2 _ r
  change (m r).read M L V=pick (∑i,V i • loadRow M L (probeMap m) i)
  rw [map_sum]
  have coord(i:Fin w):pick (V i • loadRow M L (probeMap m) i)=V i*((m r).load (knot M L (i.val+1)) / sqrt M):=by
    change V i*((1/sqrt M)*(m r).load (knot M L (i.val+1)))=_
    ring
  simp_rw [coord]
  cases h:m r with
  | count=>
    change (∑i,V i)/sqrt M=∑i,V i*(1/sqrt M)
    rw [sum_div];apply sum_congr rfl;intro i _;ring
  | area=>
    change (∑ i:Fin w, ((L+i.val+1:ℕ):ℝ)*V i)/(M*sqrt M)=_
    rw [sum_div];apply sum_congr rfl;intro i _
    change _=V i*(knot M L (i.val+1)/sqrt M)
    unfold knot;push_cast;ring
  | cut s=>
    change (∑i:Fin w,min (M*s) ((L+i.val+1:ℕ):ℝ)*V i)/(M*sqrt M)=_
    rw [sum_div];apply sum_congr rfl;intro i _
    change _=V i*(min s (knot M L (i.val+1))/sqrt M)
    have A:min (M*s) ((L+i.val+1:ℕ):ℝ)=M*(min s (knot M L (i.val+1))):=by
      rw [mul_min_of_nonneg _ _ mp.le]
      unfold knot
      rw [mul_div_cancel₀ _ mp.ne']
      push_cast;ring_nf
    rw [A];field_simp

theorem original_late_probe_law {j:ℕ}{a b:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))(ab:a≤b)(m:Fin j→LateProbe):
    TendstoInDistribution (fun n=>originalProbeRecord (M n) (L n) (@rawRates (w n) (M n) (P n) (L n)) m) atTop id
      (fun n=>blockLaw (@rawRates (w n) (M n) (P n) (L n)))
      (multivariateGaussian 0 (loadGram a b (probeMap m))):=by
  have E(n):originalProbeRecord (M n) (L n) (@rawRates (w n) (M n) (P n) (L n)) m=
      vectorRecord (@rawRates (w n) (M n) (P n) (L n)) (loadRow (M n) (L n) (probeMap m)):=by
    funext z;exact originalProbeRecord_eq (P n) (L n) _ m z
  simp_rw [E];exact exact_late_joint_limit ap M P large L w left right ab _ (probeMap_continuous m)

#print axioms original_late_probe_law
end KiwiLean.R007.BlockFourier.MacroBridge
