import KiwiLean.R404.Dec24ShapeTerminalModulus
import KiwiLean.R404.Dec24ShapeDyadicScale
import KiwiLean.R404.Dec24ShapeUniformShortModulus
import KiwiLean.R404.Dec24ShapeTerminalPath
/-! Genuine equicontinuity of the scaled marked exact-volume atoms on
any fixed positive interval. This proof does not differentiate the short
shells. A negligible q-power tail is discarded once; the remaining
terminal mass has one true Fourier derivative at that cutoff. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

theorem marked_atom_equicontinuity {σ:Type*} {lam a b :ℝ} (P:σ→NearCriticalSpatialPath lam)
    (cofinal:∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s) (j:σ) (fisher:UniformOrdinaryFisher (P j).p)
    (scalar:HasWindowShellEstimates (P j)) (ap:0<a) (bp:0≤b)
    {m:ℕ} (mp:0<m) (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp:∀i,HasCompactSupport (φ i)) :
    ∀ε>0,∃δ>0,∀ᶠ R:ℝ in atTop, ∀ n k:ℕ, 2≤n → 2≤k →
      a*R^volumeExponent ≤ (n:ℝ) → (n:ℝ) ≤ b*R^volumeExponent →
      a*R^volumeExponent ≤ (k:ℝ) → (k:ℝ) ≤ b*R^volumeExponent →
      |(n:ℝ)/R^volumeExponent-(k:ℝ)/R^volumeExponent|≤δ →
      |R^(armExponent+volumeExponent)*markedAtom φ ((P j).p R) R n -
        R^(armExponent+volumeExponent)*markedAtom φ ((P j).p R) R k|≤ε := by
  obtain ⟨q,C,qp,cp,err⟩:=uniform_marked_submass (P j) scalar ap bp φ
  obtain ⟨D,dp,slope⟩:=path_marked_terminal_slope P cofinal sides j fisher mp φ comp
  intro ε ep
  obtain ⟨η,ηp,η1,sm⟩:=Shape.choose_small_fraction cp qp (show 0<ε/4 by positivity)
  let e:=armExponent+2*volumeExponent
  let L:=D*(2/η)^e
  have epow:0≤e:=by norm_num [e,armExponent,volumeExponent]
  have Lp:0≤L:=by dsimp only [L]; positivity
  let δ:=(ε/4)/(L+1)
  have L1:0<L+1:=by linarith
  have δp:0<δ:=div_pos (by positivity) L1
  have Lδ:L*δ≤ε/4:=by
    change L*((ε/4)/(L+1))≤ε/4
    rw [←mul_div_assoc]; apply (div_le_iff₀ L1).mpr; nlinarith only [ep]
  refine ⟨δ,δp,?_⟩
  filter_upwards [err,slope,eventually_ge_atTop (4/η)] with R he hs Rb
  have R4:4≤η*R:=by have z:=(div_le_iff₀ ηp).mp Rb; linarith only [z]
  have Rp:0<R:=(div_pos (by norm_num) ηp).trans_le Rb
  obtain ⟨N,lo,hi⟩:=exists_nat_pow_near (by linarith only [R4]:1≤η*R) (by norm_num : (1:ℝ)<2)
  have N2:2≤N:=by
    by_contra h
    have le : N+1≤2:=by omega
    have pow:=(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) le)
    norm_num at pow
    linarith only [R4,hi,pow]
  let s:ℕ:=2^(N-2)
  have sp:0<s:=by dsimp [s];positivity
  have J:4*s=2^N:=by change 2^2*2^(N-2)=2^N; rw [←pow_add];congr 1;omega
  let r:=((4*s:ℕ):ℝ)
  have rJ:r=(2:ℝ)^N := by simpa [r] using congrArg (fun z:ℕ=>(z:ℝ)) J
  have rp:0<r := by rw [rJ];positivity
  have rs:r≤R:= by rw [rJ]; exact lo.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right η1 Rp.le)
  have cover:η*R≤2*r := by rw [rJ]; simpa only [pow_succ,mul_comm (2:ℝ)] using hi.le
  let M:=R^volumeExponent
  let A:=R^(armExponent+volumeExponent)
  let Q:=markedAtom φ ((P j).p R) R
  let T:=markedRadiusAtom φ ((P j).p R) R (4*s)
  have A0:0≤A:=Real.rpow_nonneg Rp.le _
  have small (i:ℕ) (i2:2≤ i) (il:a*R^volumeExponent≤(i:ℝ)) (ih:(i:ℝ)≤b*R^volumeExponent):
      |A*Q i-A*T i| ≤ C*η^q := by
    rw [←mul_sub,abs_mul,abs_of_nonneg A0]
    change A*|Q i-markedRadiusAtom φ ((P j).p R) R (4*s) i|≤_
    rw [J]; exact he ηp η1 N lo i i2 il ih
  have step (i:ℕ) : |A*T (i+1)-A*T i|≤L/M := by
    rw [←mul_sub,abs_mul,abs_of_nonneg A0]
    have h := mul_le_mul_of_nonneg_left (hs s sp rs i) A0
    exact h.trans (Shape.scaled_terminal_power rp Rp ηp epow dp cover)
  intro n k n2 k2 nl nh kl kh near
  have bd := Shape.atom_osc_from_terminal (u:=fun i=>A*Q i) (t:=fun i=>A*T i)
    (Real.rpow_pos_of_pos Rp volumeExponent) Lp (small _ n2 nl nh) (small _ k2 kl kh) step near
  exact bd.trans (by linarith only [ep,sm,Lδ])

#print axioms marked_atom_equicontinuity
end KiwiLean.R404.Triangular
end
