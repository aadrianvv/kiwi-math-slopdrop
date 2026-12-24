import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! Squeeze a genuine real-time survival normalization by any near-matching
sequence of limiting endpoint readouts. No monotonicity of the unknown
prefactor as a function of the pin width is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
theorem narrow_windows {Z:ℝ→ℝ}{L U:ℕ→ℝ→ℝ}{c d:ℕ→ℝ}
    (sand:∀ n,∀ᶠ t in atTop,L n t≤Z t ∧ Z t≤U n t)
    (lo:∀ n,Tendsto (L n) atTop (𝓝 (c n)))(hi:∀ n,Tendsto (U n) atTop (𝓝 (d n)))
    (anchor:0<c 0)(narrow:∀ ε>0,∃n,d n-c n<ε):
    ∃ C:ℝ,0<C ∧ Tendsto Z atTop (𝓝 C):=by
  have cmp (i j:ℕ):c i≤d j:=le_of_tendsto_of_tendsto (lo i) (hi j)
    (by filter_upwards [sand i,sand j] with t a b;exact a.1.trans b.2)
  have bd:BddAbove (range c):=⟨d 0,by rintro _ ⟨i,rfl⟩;exact cmp i 0⟩
  let C:=sSup (range c)
  have l (n:ℕ):c n≤C:=le_csSup bd ⟨n,rfl⟩
  have r (n:ℕ):C≤d n:=csSup_le (range_nonempty c) (by rintro _ ⟨i,rfl⟩;exact cmp i n)
  refine ⟨C,anchor.trans_le (l 0),Metric.tendsto_nhds.mpr ?_⟩
  intro ε pos
  obtain ⟨n,hn⟩:=narrow (ε/2) (by positivity)
  have a:=((lo n).eventually (lt_mem_nhds (show c n-ε/2<c n by linarith)))
  have b:=((hi n).eventually (gt_mem_nhds (show d n<d n+ε/2 by linarith)))
  filter_upwards [a,b,sand n] with t ht ht' between
  rw [Real.dist_eq,abs_lt]
  change c n-ε/2<L n t at ht
  change U n t<d n+ε/2 at ht'
  constructor <;> linarith [l n,r n,between.1,between.2]

theorem mesoscopic_trace {Z:ℝ→ℝ}{L U:ℕ→ℝ→ℝ}{c d:ℕ→ℝ}
    {a e ell:ℕ→ℝ} {M:ℝ}
    (sand:∀ n,∀ᶠ t in atTop,L n t≤Z t ∧ Z t≤U n t)
    (lo:∀ n,Tendsto (L n) atTop (𝓝 (c n)))(hi:∀ n,Tendsto (U n) atTop (𝓝 (d n)))
    (anchor:0<c 0)(err:Tendsto e atTop (𝓝 0))(tilt:Tendsto ell atTop (𝓝 0))
    (near:∀ᶠ n in atTop,|L n (a n)-c n|≤e n ∧ |U n (a n)-d n|≤e n)
    (price:∀ᶠ n in atTop,U n (a n)-L n (a n)≤M*ell n):
    ∃ C:ℝ,0<C ∧ Tendsto Z atTop (𝓝 C):=by
  apply narrow_windows sand lo hi anchor
  intro ε pos
  have z:Tendsto (fun n=>2*e n+M*ell n) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using ((err.const_mul 2).add (tilt.const_mul M))
  obtain ⟨n,h₁,h₂,h₃⟩:=(near.and (price.and (z.eventually (gt_mem_nhds pos)))).exists
  refine ⟨n,?_⟩
  have U₁:=(abs_le.mp h₁.2).1
  change 2*e n+M*ell n<ε at h₃
  linarith [(abs_le.mp h₁.1).2]

#print axioms narrow_windows
#print axioms mesoscopic_trace
end KiwiLean.R007.Gaussian
