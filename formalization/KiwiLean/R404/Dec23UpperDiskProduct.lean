import KiwiLean.R404.Dec23BulkRussoLower
import KiwiLean.R404.Dec23NolinSingleHexLower

/-! The upper Kesten product itself, in a literal single-central-hexagon
disk convention, not merely its exponent consequence. No characteristic
product, lower crossing probability or correlation-length asymptotic is
an input. In fact the estimate holds at every scale with no earlier
minority-square failure, whether or not a first failure exists. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem upper_disk_product_every_guard {ε:ℝ} (land:LandedLowerComparison ε):
    ∃C:ℝ,0<C ∧ ∀(p:Icc (0:ℝ) 1)(n:ℕ),p≠critical→NoEarlier ε p n→
      |(p:ℝ)-(critical:ℝ)| *(n:ℝ)^2*Clock.weight (Clock.diskExit (2*(n:ℝ)))≤C:=by
  obtain ⟨b,bp,good⟩:=land
  obtain ⟨S,above⟩:=eventually_atTop.mp good
  let N:=8*(S+2)
  let C:=max ((N:ℝ)^2+1) (256/b)
  have cp:0<C:=(show 0<(N:ℝ)^2+1 by positivity).trans_le (le_max_left _ _)
  refine ⟨C,cp,?_⟩
  intro p n pc guard
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have d0:0≤δ:=abs_nonneg _
  have d1:δ≤1:=abs_le.mpr ⟨by change -1≤(p:ℝ)-1/2;linarith only [p.property.1],
    by change (p:ℝ)-1/2≤1;linarith only [p.property.2]⟩
  let mass:=Clock.weight (Clock.diskExit (2*(n:ℝ)))
  have m0:0≤mass:=Clock.weight_nonneg _
  have m1:mass≤1:=measureReal_le_one
  change δ*(n:ℝ)^2*mass≤C
  by_cases large:N≤n
  · let s:=n/8
    have sb:S≤s:=by dsimp only [s];dsimp only [N] at large;omega
    have st:2≤s:=by dsimp only [s];dsimp only [N] at large;omega
    have sn:s≤n:=Nat.div_le_self _ _
    have pre:4*s+1≤n:=by dsimp only [s];dsimp only [N] at large;omega
    have ub:(n:ℝ)≤16*(s:ℝ):=by exact_mod_cast (show n≤16*s by dsimp only [s];dsimp only [N] at large;omega)
    have cmp:mass≤weight critical alternatingFour 0 s:=by
      have disk:Clock.diskExit (2*(n:ℝ)) ⊆ Clock.diskExit (2*(s:ℝ)):=by
        intro x hx
        have le:(s:ℝ)≤n:=by exact_mod_cast sn
        change 2*(s:ℝ)≤euclideanRadius x
        exact (mul_le_mul_of_nonneg_left le (by norm_num)).trans hx
      exact (Clock.weight_mono disk).trans (measureReal_mono (μ:=siteLaw critical)
        (single_disk_subset_alternating_word st) (measure_ne_top _ _))
    have pay:=square_guard_pays_bulk (by omega:0<s) (above s sb) p pc (guard.shrink le_rfl pre)
    have ub2:(n:ℝ)^2≤256*(s:ℝ)^2:=by
      have H:=pow_le_pow_left₀ (Nat.cast_nonneg n) ub 2
      nlinarith only [H]
    refine le_trans ?_ (le_max_right _ _)
    apply (le_div_iff₀ bp).mpr
    calc
      _ ≤ (δ*(256*(s:ℝ)^2)*weight critical alternatingFour 0 s)*b:=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ub2 d0) cmp m0 (by positivity)) bp.le
      _ = 256*(δ*((s:ℝ)^2*(b*weight critical alternatingFour 0 s))):=by ring
      _ ≤ 256*1:=mul_le_mul_of_nonneg_left pay (by norm_num)
      _=256:=by ring
  · have ub:(n:ℝ)≤N:=by exact_mod_cast (le_of_not_ge large)
    have sq:=pow_le_pow_left₀ (Nat.cast_nonneg n) ub 2
    exact (mul_le_of_le_one_right (mul_nonneg d0 (sq_nonneg _)) m1).trans
      ((mul_le_of_le_one_left (sq_nonneg _) d1).trans (sq.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))))

theorem upper_disk_product_at_first_square {ε:ℝ} (land:LandedLowerComparison ε):
    ∃C:ℝ,0<C ∧ ∀p:Icc (0:ℝ) 1,p≠critical→
      |(p:ℝ)-(critical:ℝ)| *(crossingLength ε p:ℝ)^2*Clock.weight (Clock.diskExit (2*(crossingLength ε p:ℝ)))≤C:=by
  obtain ⟨C,Cp,H⟩:=upper_disk_product_every_guard land
  exact ⟨C,Cp,fun p pc=>H p (crossingLength ε p) pc (fun _ before failed=>before.not_ge (crossingLength_min failed))⟩

#print axioms upper_disk_product_every_guard
#print axioms upper_disk_product_at_first_square
end KiwiLean.R404.Triangular.Nolin
end
