import KiwiLean.R404.Dec23NolinOneTimeExterior
import KiwiLean.R404.Dec23NolinCrossingCore
/-! An actual one-time Bernoulli seed bounds the first failed square at
*every* fixed threshold, uniformly over all noncritical parameters. No
Kesten product or upper length hypothesis is built into this implication. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem square_le_easy (p:Icc (0:ℝ) 1)(s:ℕ):
    (siteLaw p).real (horizontalRect 0 0 s s)≤easyCross p s:=by
  apply measureReal_mono (μ:=siteLaw p) _ (measure_ne_top _ _)
  rintro ω ⟨a,b,left,right,w⟩
  refine ⟨a,b,left,right,?_⟩
  apply w.mono
  rintro z ⟨op,x,y⟩
  refine ⟨op,x,y.1,?_⟩
  have up:=y.2
  change z.2≤0+(2*s:ℕ)
  change z.2≤0+(s:ℤ) at up
  push_cast;omega

theorem upper_first_square_from_actual_seed (near:NearEasySeed){ε:ℝ}(ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀p:Icc (0:ℝ) 1,p≠critical→
     (∃n:ℕ,below ε p n) ∧ (crossingLength ε p:ℝ)≤C*referenceRadius p:=by
  obtain ⟨K,Kp,H⟩:=easy_seed_all_probabilities near
  have drop:Tendsto (fun n:ℕ=>exp (-(n:ℝ))) atTop (𝓝 0):=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,cut⟩:∃m:ℕ,exp (-(m:ℝ))<ε:=(drop.eventually (eventually_lt_nhds ep)).exists
  let c:ℝ:=2*((m:ℝ)+1)
  have cp:0<c:=by dsimp only [c];positivity
  refine ⟨c*K,mul_pos cp Kp,?_⟩
  intro p pc
  obtain ⟨n,np,sz,seed⟩:=H p (fun e=>pc (Subtype.ext e))
  let s:ℕ:=2*(m+1)*(n+1)
  have sp:0<s:=by dsimp only [s];positivity
  have scale:(s:ℝ)=c*((n:ℝ)+1):=by simp only [s,c,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have threshold:below ε p s:=by
    refine ⟨sp,(square_le_easy (minority p) s).trans ((easy_all_sizes _ np seed s).trans ?_)⟩
    rw [←Real.exp_add]
    apply (show exp (1 + -(s:ℝ)/(2*((n:ℝ)+1)))=exp (-(m:ℝ)) from ?_).le.trans cut.le
    congr 1
    rw [scale]
    dsimp only [c]
    field_simp [show (n:ℝ)+1≠0 by positivity] ; ring
  have length:crossingLength ε p≤s:=by
    rw [crossingLength,dite_eq_left (show ∃n,below ε p n from ⟨s,threshold⟩)]
    exact Nat.find_min' _ threshold
  refine ⟨⟨s,threshold⟩,?_⟩
  calc (crossingLength ε p:ℝ)≤(s:ℝ):=by exact_mod_cast length
       _=c*((n:ℝ)+1):=scale
       _≤c*(K*referenceRadius p):=mul_le_mul_of_nonneg_left sz cp.le
       _=(c*K)*referenceRadius p:=(mul_assoc _ _ _).symm

#print axioms upper_first_square_from_actual_seed
end KiwiLean.R404.Triangular.Nolin