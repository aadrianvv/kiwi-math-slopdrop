import KiwiLean.R404.Dec24NolinArmScale
/-! Nolin's characteristic-length power product (2008), Proposition 32,
(7.13). Only the lower side is needed. A nonzero fixed physical window
follows without assuming a sharp rhombus constant or identifying two
normalizations. At p=1/2 the characteristic length is infinite. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped Topology
abbrev Bias := Set.Icc (0:ℝ) 1
def embeddedWindow (p:Bias)(L:Bias→ℕ)(v:ℝ) : Prop :=
  (p:ℝ)=1/2 ∨ v≤(L p:ℝ)

/-- The window radius depends on the compact near-critical parameter bound,
not on a chosen cofinal path. This quantifier order matters for multipoint
scales: every member of an arbitrary family uses the same blocking cost. -/
theorem characteristic_uniform {L:Bias→ℕ}{c Λ g:ℝ}
    (sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) c)(lp:0<Λ)(gp:0<g) :
    ∃ d:ℝ,0<d ∧ ∀ (p:ℝ→Bias),
    (∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2|≤Λ*R^(-(3/4:ℝ))) →
    (∀ᶠ R:ℝ in atTop, (p R:ℝ)≠1/2→g≤|(p R:ℝ)-1/2| * (L (p R):ℝ)^2*axialFour (L (p R))) →
    ∀ᶠ R:ℝ in atTop,embeddedWindow (p R) L (d*R) := by
  obtain ⟨U,up,Ubd⟩:=axial_upper sharp
  have lu:0<Λ*U:=mul_pos lp up
  let d:ℝ:=(g/(Λ*U))^(3/4:ℝ)⁻¹
  have dp:0<d:=Real.rpow_pos_of_pos (div_pos gp lu) _
  refine ⟨d,dp,?_⟩
  intro p near prod
  filter_upwards [near,prod,eventually_gt_atTop (0:ℝ)] with R atR lower rp
  by_cases pc:(p R:ℝ)=1/2
  · exact Or.inl pc
  · right
    let n:=L (p R)
    have bd:g≤|(p R:ℝ)-1/2| * (n:ℝ)^2*axialFour n:=lower pc
    have np:0<(n:ℝ):=by
      by_contra! h
      have z:(n:ℝ)=0:=le_antisymm h (Nat.cast_nonneg n)
      rw [z] at bd
      linarith only [bd,gp]
    have index : (n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2 := by rw [←Real.rpow_add np];norm_num
    have apos:0≤axialFour n:=measureReal_nonneg
    have a1: (n:ℝ)^2*axialFour n ≤ U*(n:ℝ)^(3/4:ℝ) := by
      rw [←index]; nlinarith only [mul_le_mul_of_nonneg_right (Ubd n) (Real.rpow_nonneg np.le (3/4:ℝ))]
    have b1:=mul_le_mul atR a1 (mul_nonneg (sq_nonneg _) apos) (mul_nonneg lp.le (Real.rpow_nonneg rp.le _))
    have cap:g≤Λ*U*((n:ℝ)/R)^(3/4:ℝ) := by
      rw [Real.div_rpow np.le rp.le]
      rw [Real.rpow_neg rp.le] at b1
      calc g ≤ _ := bd
           _ = _ := mul_assoc _ _ _
           _ ≤ _ := b1
           _ = _ := by ring
    apply (le_div_iff₀ rp).mp
    apply (Real.rpow_inv_le_iff_of_pos (div_nonneg gp.le lu.le) (div_nonneg np.le rp.le) (by norm_num : (0:ℝ)<3/4)).mpr
    exact (div_le_iff₀ lu).mpr (by nlinarith only [cap])
theorem characteristic_window {p:ℝ→Bias}{L:Bias→ℕ}{c Λ g:ℝ}
    (sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) c)(lp:0<Λ)(gp:0<g)
    (near:∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2|≤Λ*R^(-(3/4:ℝ)))
    (prod:∀ᶠ R:ℝ in atTop, (p R:ℝ)≠1/2→g≤|(p R:ℝ)-1/2| * (L (p R):ℝ)^2*axialFour (L (p R))) :
    ∃ d:ℝ,0<d ∧ ∀ᶠ R:ℝ in atTop,embeddedWindow (p R) L (d*R) := by
  obtain ⟨d,dp,uniform⟩:=characteristic_uniform (L:=L) sharp lp gp
  exact ⟨d,dp,uniform p near prod⟩
#print axioms characteristic_uniform
#print axioms characteristic_window
end KiwiLean.R404.Triangular.OrdinaryArms
