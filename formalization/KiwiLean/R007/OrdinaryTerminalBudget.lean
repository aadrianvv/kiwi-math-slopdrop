import KiwiLean.R007.OrdinaryTerminalPriceSelection
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! An epsilon-sized allocation for the original terminal contrast.
Everything here holds at zero survival mass as well; no division by a
conditional probability occurs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set MeasureTheory

theorem choose_terminal_budget {K q ε Bs β Cg B α:ℝ}{p:ℕ}(q0:0≤q)(q1:q<1)
    (bp:0≤Bs)(g0:0≤Cg)(B0:0≤B)(ep:0<ε)(hp:1≤p):
    ∃ (j:ℕ)(w x:ℝ),0<w ∧
      K*q^j+Bs*(1+(2:ℝ)^j)^β*Cg/w^p+exp (1/2-x)*(B*(1+((2:ℝ)^j+2))^α)≤ε:=by
  obtain ⟨j,hj⟩:=choose_terminal_height (K:=K) q0 q1 ep
  have a0:0≤Bs*(1+(2:ℝ)^j)^β*Cg:=by positivity
  have b0:0≤B*(1+((2:ℝ)^j+2))^α:=by positivity
  obtain ⟨w,x,wp,aw,bx⟩:=choose_terminal_thresholds a0 b0 ep hp
  exact ⟨j,w,x,wp,by linarith only [hj.le,aw,bx]⟩

theorem terminal_restricted_mass_bill {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (H A V:Set Ω)(mv:MeasurableSet V){Z K L m G w e b ε:ℝ}{p:ℕ}
    (z0:0≤Z)(g0:0≤G)(wp:0<w)
    (esc:μ.real (H\A)≤Z*K)(wall:m≤L*Z)
    (inside:(μ.restrict A).real V≤m*G/w^p+e*(b*Z))
    (small:K+L*G/w^p+e*b≤ε):μ.real (H∩V)≤ε*Z:=by
  have cov:H∩V⊆(H\A)∪(V∩A):=by
    rintro z ⟨h₁,h₂⟩;by_cases h₃:z∈A
    · exact Or.inr ⟨h₂,h₃⟩
    · exact Or.inl ⟨h₁,h₃⟩
  have sum:μ.real (H∩V)≤μ.real (H\A)+(μ.restrict A).real V:=by
    rw [measureReal_restrict_apply mv]
    exact (measureReal_mono cov (measure_ne_top μ _)).trans (measureReal_union_le ..)
  have sw:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right wall g0) (pow_nonneg wp.le p)
  calc _≤Z*K+((L*Z)*G/w^p+e*(b*Z)):=sum.trans (add_le_add esc (inside.trans (add_le_add sw le_rfl)))
       _=(K+L*G/w^p+e*b)*Z:=by ring
       _≤_:=mul_le_mul_of_nonneg_right small z0
#print axioms terminal_restricted_mass_bill
end KiwiLean.R007.Gaussian
