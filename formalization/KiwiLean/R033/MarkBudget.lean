import KiwiLean.R033.TransferScales
/-! Width-uniform summability for the actual Kac block second moment
L_i = O((1+i)^(-gamma)+2^(i+1)/R), including a partial terminal
block. A rational 9/10 clock is sufficient and avoids rounding R. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset

def transferLevel (p:ℝ)(n i:ℕ):ℝ:=((i:ℝ)+1)^(-p)+(9/10:ℝ)^(n-1-i)

theorem physical_width_ratio {R:ℝ}{i n:ℕ}(H:(2:ℝ)^n≤R)(j:i<n):
    2*(2:ℝ)^i/R≤((9/10:ℝ)^(n-1-i))^4:=by
  let k:=n-1-i
  have E:i+1+k=n:=by dsimp only [k];omega
  have p:0<(2:ℝ)^n:=by positivity
  have poweq:(2:ℝ)^n=(2:ℝ)^i*2*2^k:=by rw [←E,pow_add,pow_succ]
  calc _ ≤ 2*(2:ℝ)^i/2^n:=div_le_div_of_nonneg_left (by positivity) p H
       _ = (1/2:ℝ)^k:=by rw [poweq,one_div,inv_pow];field_simp
       _ ≤ ((9/10:ℝ)^4)^k:=pow_le_pow_left₀ (by norm_num) (by norm_num) k
       _ = _ :=by rw [←pow_mul,Nat.mul_comm, pow_mul]

theorem weighted_mark_ratio {x y a b C L:ℝ}(x0:0<x)(y0:0<y)(an:0≤a)(bn:0≤b)(c0:0≤C)
    (low:L≤C*(x^2*a+y^2*b)):L/(x+y)^2≤C*(a+b):=by
  apply (div_le_iff₀ (sq_pos_of_pos (add_pos x0 y0))).mpr
  apply low.trans
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ c0
  rw [mul_comm a,mul_comm b]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0.le (le_add_of_nonneg_right y0.le) _) an)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y0.le (le_add_of_nonneg_left x0.le) _) bn)

theorem uniform_physical_mark_budget {p γ r a C:ℝ}(p0:0≤p)(r0:0<r)(a0:0≤a)(c0:0≤C)
    (expo:1<r*(γ-2*p)):
    ∃B:ℝ,0≤B ∧ ∀(n:ℕ){R:ℝ},(2:ℝ)^n≤R→∀L:ℕ→ℝ,(∀i<n,0≤L i)→
      (∀i<n,L i≤C*(((i:ℝ)+1)^(-γ)+2*(2:ℝ)^i/R))→
      ∑i∈range n,(1+2*transferLevel p n i)^a*(L i/(transferLevel p n i)^2)^r≤B:=by
  let ρ:ℝ:=9/10
  have ρ0:0<ρ:=by norm_num [ρ]
  have ρ1:ρ<1:=by norm_num [ρ]
  obtain ⟨U,hu⟩:=uniform_level_moments (a:=2*p-γ) (k:=r) (ρ:=ρ^2) r0 (by nlinarith only [expo])
    (sq_pos_of_pos ρ0) (by norm_num [ρ])
  have u0:0≤U:=by simpa using hu 0
  refine ⟨(5:ℝ)^a*C^r*U,by positivity,?_⟩
  intro n R width L nn price
  let x:=fun i:ℕ=>((i:ℝ)+1)^(-p)
  let y:=fun i:ℕ=>ρ^(n-1-i)
  let left:=fun i:ℕ=>((i:ℝ)+1)^(2*p-γ)
  let right:=fun i:ℕ=>(ρ^2)^(n-1-i)
  have e(i:ℕ):transferLevel p n i=x i+y i:=rfl
  have lin(i:ℕ)(hi:i<n):L i/(transferLevel p n i)^2≤C*(left i+right i):=by
    rw [e]
    have t:0<(i:ℝ)+1:=by positivity
    have X:(x i)^2*left i=((i:ℝ)+1)^(-γ):=by
      dsimp only [x,left];rw [←Real.rpow_mul_natCast t.le,←Real.rpow_add t]
      congr 1;push_cast;ring
    have Y:(y i)^2*right i=((9/10:ℝ)^(n-1-i))^4:=by
      dsimp only [y,right,ρ];rw [←pow_mul (9/10:ℝ) 2 (n-1-i),Nat.mul_comm 2 (n-1-i),pow_mul];ring
    apply weighted_mark_ratio (rpow_pos_of_pos t _) (pow_pos ρ0 _) (rpow_nonneg t.le _) (pow_nonneg (sq_nonneg _) _) c0
    rw [X,Y]
    exact (price i hi).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (physical_width_ratio width hi)) c0)
  have b(i:ℕ)(hi:i<n):(1+2*transferLevel p n i)^a*(L i/(transferLevel p n i)^2)^r≤
      ((5:ℝ)^a*C^r)*(left i+right i)^r:=by
    have t:1≤(i:ℝ)+1:=by linarith only [Nat.cast_nonneg (α:=ℝ) i]
    have x0:0≤x i:=rpow_nonneg (by positivity) _
    have xn:x i≤1:=rpow_le_one_of_one_le_of_nonpos t (neg_nonpos.mpr p0)
    have yn:y i≤1:=pow_le_one₀ ρ0.le ρ1.le
    have yp:0≤y i:=pow_nonneg ρ0.le _
    have l0:0≤left i+right i:=add_nonneg (rpow_nonneg (by positivity) _) (pow_nonneg (sq_nonneg _) _)
    have h₁:(1+2*transferLevel p n i)^a≤(5:ℝ)^a:=by
      rw [e];exact rpow_le_rpow (by positivity) (by linarith) a0
    have h₂:=(rpow_le_rpow (div_nonneg (nn i hi) (sq_nonneg _)) (lin i hi) r0.le)
    rw [Real.mul_rpow c0 l0] at h₂
    exact (mul_le_mul h₁ h₂ (rpow_nonneg (div_nonneg (nn i hi) (sq_nonneg _)) _) (by positivity)).trans_eq (mul_assoc ..).symm
  apply (Finset.sum_le_sum (fun i hi=>b i (mem_range.mp hi))).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hu n) (by positivity)

#print axioms uniform_physical_mark_budget
end KiwiLean.R033