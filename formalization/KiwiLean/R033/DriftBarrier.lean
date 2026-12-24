import KiwiLean.R033.GaussianSignMass
import KiwiLean.R033.KacChartGeometry
/-! An actual continuous mean barrier, with disjointness and independence
of intervals deliberately not assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b.Gauss
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
def driftBarrier (d:ℝ) (k:ℕ) (x:ℝ):ℝ:=d*∑i∈range k,x^i
theorem driftBarrier_cont (d:ℝ) (k:ℕ):Continuous (driftBarrier d k):=by unfold driftBarrier;fun_prop
theorem driftBarrier_pos {d:ℝ} {k:ℕ} (hd:0<d) (ok:Odd k) (x:ℝ):0<driftBarrier d k x:=
  mul_pos hd ok.geom_sum_pos
theorem drift_eval (u:ℕ→ℝ) (k:ℕ) (d x:ℝ):
    (kac k (fun j=>d-u j)).eval x=driftBarrier d k x-(kac k u).eval x:=by
  simp only [kac_eval,sub_mul,sum_sub_distrib,driftBarrier,Finset.mul_sum]
def barrierMass (μ:Measure Ω) (a:ℕ→Ω→ℝ) (n:ℕ) (d:ℝ) (s:Set ℝ):ℝ:=
  μ.real (below (physical a n) s (driftBarrier d n))
theorem barrierMass_empty (n:ℕ) (d:ℝ):barrierMass μ a n d ∅=1:=by
  have E:below (physical a n) ∅ (driftBarrier d n)=univ:=by ext ω;simp [below]
  simp only [barrierMass,E,probReal_univ]
theorem barrierMass_union (h:NormalCoeffs a μ) {n:ℕ} (oh:Odd n) (d:ℝ) (s t:Set ℝ):
    barrierMass μ a n d s*barrierMass μ a n d t≤barrierMass μ a n d (s∪t):=by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [barrierMass_empty,one_mul,empty_union]
  rcases t.eq_empty_or_nonempty with rfl|ht
  · rw [barrierMass_empty,mul_one,union_empty]
  apply (gaussian_kac_block_gluing oh h.meas h.indep h.gauss h.centered h.unitVar hs ht
    (driftBarrier_cont d n) (driftBarrier_cont d n)).trans_eq
  apply congrArg μ.real
  ext ω;constructor
  · intro h x hx;exact hx.elim (h.1 x) (h.2 x)
  · intro h;exact ⟨fun x hx=>h x (Or.inl hx),fun x hx=>h x (Or.inr hx)⟩
theorem lowMass_le_barrier {d:ℝ} {n:ℕ} (hd:0<d) (oh:Odd n) (s:Set ℝ):
    lowMass μ a n s≤barrierMass μ a n d s:=by
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω h x hx;exact (h x hx).trans (driftBarrier_pos hd oh x).le
theorem barrierMass_avoid {d:ℝ} (hd:0<d) {n:ℕ} (oh:Odd n):
    barrierMass μ a n d univ≤μ.real {ω|Avoid (kac n (fun i=>2*d-a i ω))}:=by
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω h x
  have E:=h x (Set.mem_univ x)
  change (kac n (fun i=>a i ω)).eval x ≤ driftBarrier d n x at E
  have J:0<driftBarrier d n x:=driftBarrier_pos hd oh x
  have K:driftBarrier (2*d) n x=2*driftBarrier d n x:=by unfold driftBarrier;ring
  rw [drift_eval,K];exact ne_of_gt (by linarith only [E,J])
#print axioms barrierMass_union
#print axioms barrierMass_avoid
end KiwiLean.R033
