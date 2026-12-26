import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic
/-! Remove the multiple-of-a-refinement restriction without Cesàro
averaging. Convergent approximants on arbitrarily accurate (changing)
arithmetic sublattices suffice as soon as every bounded microscopic
shift has vanishing cost. Neither bare prices nor approximant limits
are presumed to match on different progressions. -/
namespace KiwiLean.R404.PhysicalMeshRecovery
open Set Filter
open scoped Topology
noncomputable section

theorem limit_from_shift_and_multiples (f:ℕ→ℝ)
    (shift:∀j:ℕ,∀η:ℝ,0<η → ∀ᶠ n:ℕ in atTop,|f (n+j)-f n|<η)
    (sparse:∀δ:ℝ,0<δ → ∃k:ℕ,0<k ∧ ∃g:ℕ→ℝ,∃c:ℝ,Tendsto g atTop (𝓝 c) ∧
        ∀ᶠ n:ℕ in atTop,|f (k*(n+1))-g n|≤δ):
    ∃v:ℝ,Tendsto f atTop (𝓝 v):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  let δ:ℝ:=ε/7
  have dp:0<δ:=by dsimp only [δ];linarith
  obtain ⟨k,kp,g,c,lim,close⟩:=sparse δ dp
  obtain ⟨M,app⟩:=eventually_atTop.mp close
  obtain ⟨J,near⟩:=Metric.tendsto_atTop.mp lim _ dp
  have jitter:∀ᶠ n:ℕ in atTop,∀j:Fin k,|f (n+j.val)-f n|<δ:=
    Filter.eventually_all.mpr (fun j=>shift j.val δ dp)
  obtain ⟨H,jit⟩:=eventually_atTop.mp jitter
  let N:=max H (max M J)+1
  have enough (n:ℕ)(nh:k*N≤n):|f n-c|<3*δ:=by
    let q:=n/k
    let r:=n%k
    have big:N≤q:=(Nat.le_div_iff_mul_le kp).mpr (by simpa only [Nat.mul_comm] using nh)
    have old:M≤q-1:=by dsimp only [N] at big;omega
    have endp:J≤q-1:=by dsimp only [N] at big;omega
    have bound:H≤q:=by dsimp only [N] at big;omega
    have posq:0<q:=by dsimp only [N] at big;omega
    have whole:q-1+1=q:=by omega
    have rem:r<k:=Nat.mod_lt n kp
    have same:k*q+r=n:=by simpa only [q,r,Nat.add_comm] using Nat.mod_add_div n k
    have one:=jit (k*q) (bound.trans (Nat.le_mul_of_pos_left _ kp)) (⟨r,rem⟩:Fin k)
    change |f (k*q+r)-f (k*q)|<δ at one
    rw [same] at one
    have two:=app (q-1) old
    rw [whole] at two
    have three:=near (q-1) endp
    rw [Real.dist_eq,abs_lt] at three
    rw [abs_lt] at one ⊢
    rw [abs_le] at two
    constructor <;> linarith only [one.1,one.2,two.1,two.2,three.1,three.2]
  refine ⟨k*N,?_⟩
  intro m hm n hn
  obtain ⟨a,b⟩:= abs_lt.mp (enough m hm)
  obtain ⟨x,y⟩:= abs_lt.mp (enough n hn)
  dsimp only [δ] at a b x y
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [a,b,x,y,ep]
#print axioms limit_from_shift_and_multiples
end
end KiwiLean.R404.PhysicalMeshRecovery

