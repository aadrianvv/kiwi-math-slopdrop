import KiwiLean.R404.Dec23ManyTagModulus
import KiwiLean.R404.Dec23BalancedAperture
/-! Quantitative uniform bias continuity on the entire (unbounded)
plane for the actual k+1-tag connectivity. Triangular periodic boundary
cost has disappeared; finiteness of the connected component is not required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset MeasureTheory Real Pivotal ArmMenger
open scoped ENNReal Classical BigOperators

def normalizedTorusConst (k:ℕ)(A b:ℝ):ℝ:=(2*b+1)^2*|farConstant A k|+
    |((k:ℝ)+1)*(closeConstant A k*(radialBudget (65/48))*cropFactor k)|

theorem budget_grows (k:ℕ)(A:ℝ){b:ℝ}(b0:0≤b)(n:ℕ):
   signedTorusBudget k A (b*(4:ℝ)^n)≤normalizedTorusConst k A b*(16:ℝ)^n:=by
  let t:ℝ:=(4:ℝ)^n
  have t1:1≤t:=one_le_pow₀ (by norm_num)
  have st:0≤2*(b*t)+1:=by positivity
  have cmp:(2*(b*t)+1)^2≤(2*b+1)^2*t^2:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ st (by nlinarith only [t1]) 2
  let a:=farConstant A k
  let h:=((k:ℝ)+1)*(closeConstant A k*(radialBudget (65/48))*cropFactor k)
  have t2:1≤t^2:=one_le_pow₀ t1
  have first:(2*(b*t)+1)^2*a≤(2*b+1)^2*t^2*|a|:=
    (mul_le_mul_of_nonneg_left (le_abs_self a) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right cmp (abs_nonneg _))
  have second:h≤|h| *t^2:=(le_abs_self h).trans (le_mul_of_one_le_right (abs_nonneg _) t2)
  have ee:(16:ℝ)^n=t^2:=by
    dsimp only [t]
    rw [←pow_mul, Nat.mul_comm, pow_mul];norm_num
  change (2*(b*t)+1)^2*a+h≤((2*b+1)^2*|a|+|h|)*(16:ℝ)^n
  rw [ee,add_mul,mul_right_comm ((2*b+1)^2) |a| (t^2)]
  exact add_le_add first second

theorem physical_many_tag_holder : ∃γ:ℝ,0<γ ∧ γ<1 ∧ ∃D:ℝ,0<D ∧ ∀{ι:Type*} [Fintype ι] [Nonempty ι]
    {s b:ℕ}{u:ι→Site}(z:ι)(p v:Icc (0:ℝ) 1)(foreign:ι→ι),(∀j,j≠foreign j)→64≤b→2≤s→
    (∀j,latticeDist (u z) (u j)≤(b*s)/8)→(∀{i j:ι},i≠j→32*s<latticeDist (u i) (u j))→
    ∀{A:ℝ},1≤A→(∀w:Icc (0:ℝ) 1,(w:ℝ)∈Set.uIcc (p:ℝ) (v:ℝ)→TagPrices w (s:ℝ) A)→
    ∀{k:ℕ},Fintype.card ι=k+1→|(v:ℝ)-p| * (s:ℝ)^(3/4:ℝ)≤1→
    (s:ℝ)^(((k:ℝ)+1)*armExponent) * |(siteLaw v).real (planeRoot (u z) u)-(siteLaw p).real (planeRoot (u z) u)|≤
      D*(2*A^(k+1)+normalizedTorusConst k A b)*(|(v:ℝ)-p| * (s:ℝ)^(3/4:ℝ))^γ:=by
  obtain ⟨q,qp,q1,raw⟩:=many_tag_modulus
  let ρ:=1-q/2
  have pos:0<ρ:=by dsimp [ρ];linarith
  have less:ρ<1:=by dsimp [ρ];linarith
  obtain ⟨γ,gp,g1,choose⟩:=KiwiLean.R404.BalancedAperture.change_across_all_crops pos less
  refine ⟨γ,gp,g1,ρ⁻¹,inv_pos.mpr pos,?_⟩
  intro ι _ _ s b u z p v foreign diff bwide scale box apart A A1 cap k num small
  have A0:=zero_le_one.trans A1
  let d:=|(v:ℝ)-p| * (s:ℝ)^(3/4:ℝ)
  have dn:0≤d:=mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let X:=2*A^(k+1)
  let C:=normalizedTorusConst k A b
  have X0:0≤X:=by dsimp only [X];positivity
  have C0:0≤C:=by dsimp only [C,normalizedTorusConst];positivity
  have bound (n:ℕ):=raw (n:=n) z p v foreign diff bwide scale box apart A1 cap num
  have moved (n:ℕ): (s:ℝ)^(((k:ℝ)+1)*armExponent)* |(siteLaw v).real (planeRoot (u z) u)-(siteLaw p).real (planeRoot (u z) u)| ≤ X*ρ^n+C*(d*(16:ℝ)^n):=by
    apply (bound n).trans
    apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr q1) (by dsimp [ρ];linarith) n) X0)
    calc d*signedTorusBudget k A ((b:ℝ)*(4:ℝ)^n)≤d*(C*(16:ℝ)^n):=mul_le_mul_of_nonneg_left (budget_grows k A (Nat.cast_nonneg b) n) dn
         _=_:=by ring
  exact (choose X0 C0 dn small moved).trans_eq (by dsimp only [C,X,d];ring)

#print axioms budget_grows
#print axioms physical_many_tag_holder
end KiwiLean.R404.Triangular.PeriodicPlateau
