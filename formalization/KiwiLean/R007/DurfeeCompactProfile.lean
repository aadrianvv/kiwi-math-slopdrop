import KiwiLean.R007.DurfeeWindowShape
/-! Compact uniform Gaussian curvature of the exact Durfee-side weights.
The two integer sides may vary arbitrarily with the Boltzmann parameter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open Real Filter
open scoped Topology

def loc (M:ℝ) (i:ℕ):ℝ:=((i:ℝ)-M*b)/sqrt M

theorem compact_increments {M C e r:ℝ} (p:0<M) (hc:0≤C) (he:0≤e)
    (modulus:∀x:ℝ,|x-b|<r → |shape x-2*(x-b)|≤e*|x-b|)
    (small:C/sqrt M<r) (a K:ℕ)
    (left:|loc M a|≤C) (right:|loc M (a+K)|≤C):
    |log (sideWeight (expTilt M p) (a+K))-log (sideWeight (expTilt M p) a)+
      2*(loc M (a+K))^2-2*(loc M a)^2| ≤ 4*e*C^2+2*C/sqrt M := by
  let s:=sqrt M
  have P:0<s:=Real.sqrt_pos.mpr p
  have Q:s^2=M:=Real.sq_sqrt p.le
  have unscale (i:ℕ) (H:|loc M i|≤C):|(i:ℝ)-M*b|≤C*s:=by
    change |((i:ℝ)-M*b)/s|≤C at H
    rw [abs_div,abs_of_pos P] at H;exact (div_le_iff₀ P).mp H
  obtain ⟨L₁,L₂⟩:=abs_le.mp (unscale a left)
  obtain ⟨R₁,R₂⟩:=abs_le.mp (unscale _ right)
  push_cast at R₁ R₂
  have K0:0≤(K:ℝ):=by positivity
  have KB:(K:ℝ)≤2*C*s:=by linarith only [L₁,R₂]
  have span:∀j<K,|((a+j:ℕ)+1:ℝ)/M-b|≤C/s:=by
    intro j hj
    have H:(j:ℝ)+1≤K:=by exact_mod_cast hj
    have J:0≤(j:ℝ):=by positivity
    have T:|((a:ℝ)+(j:ℝ)+1)-M*b|≤C*s:=abs_le.mpr ⟨by linarith only [L₁,J],by linarith only [R₂,H]⟩
    rw [Nat.cast_add,show ((a:ℝ)+j+1)/M-b=(((a:ℝ)+j+1)-M*b)/M by field_simp [p.ne']; ring,
      abs_div,abs_of_pos p]
    exact (div_le_iff₀ p).mpr (T.trans_eq (by rw [←Q];field_simp [P.ne'];ring))
  have A:=log_weight_window M p a K he modulus span small
  have B:(K:ℝ)*(2*e*(C/s))≤4*e*C^2:=by
    have H:=mul_le_mul_of_nonneg_right KB (show 0≤2*e*(C/s) by positivity)
    exact H.trans_eq (by field_simp [P.ne'];ring)
  have D:(K:ℝ)/M≤2*C/s:=by
    apply (div_le_iff₀ p).mpr
    exact KB.trans_eq (by rw [←Q];field_simp [P.ne'];ring)
  let W:=fun i=>log (sideWeight (expTilt M p) i)
  let Z:ℝ:=W (a+K)-W a-(score M (a+K)-score M a)
  have H:|Z|≤4*e*C^2:=A.trans B
  have R: W (a+K)-W a+2*(loc M (a+K))^2-2*(loc M a)^2=Z-(K:ℝ)/M:=by
    dsimp only [Z,loc,score]
    rw [div_pow,div_pow,Real.sq_sqrt p.le];push_cast;ring
  change |W (a+K)-W a+2*(loc M (a+K))^2-2*(loc M a)^2|≤_
  rw [R,sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add H (by rw [abs_neg,abs_of_nonneg (div_nonneg K0 p.le)];exact D))

theorem compact_log_ratio {M C e r:ℝ} (p:0<M) (hc:0≤C) (he:0≤e)
    (modulus:∀x:ℝ,|x-b|<r → |shape x-2*(x-b)|≤e*|x-b|)
    (small:C/sqrt M<r) (u v:ℕ) (hu:|loc M u|≤C) (hv:|loc M v|≤C):
    |log (sideWeight (expTilt M p) u)-log (sideWeight (expTilt M p) v)+
        2*(loc M u)^2-2*(loc M v)^2|≤4*e*C^2+2*C/sqrt M := by
  rcases le_total v u with vu|uv
  · have H:v+(u-v)=u:=Nat.add_sub_of_le vu
    simpa only [H] using compact_increments p hc he modulus small v (u-v) hv (H.symm ▸ hu)
  · have H:u+(v-u)=v:=Nat.add_sub_of_le uv
    have K:=compact_increments p hc he modulus small u (v-u) hu (H.symm ▸ hv)
    rw [H] at K
    rw [←abs_neg] at K
    convert K using 2 <;> ring

#print axioms compact_log_ratio
end KiwiLean.R007.SideCLT
