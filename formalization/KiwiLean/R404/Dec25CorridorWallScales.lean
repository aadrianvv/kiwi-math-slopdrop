import KiwiLean.R404.Dec25CorridorPhysicalScales

/-! Scale selection for a straight segment: a fixed finite number of
endpoints, O(m) regular side patches, lattice radius floor(R/m).
The longitudinal tolerance is picked AFTER the endpoint collar. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Real
open KiwiLean.R404.GPSRoom
open scoped Topology

theorem side_integer_budget (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {d t H α β ε:ℝ}(dp:0 < d)(tp:0 < t)(Hp:0 < H)
    (K N M J:ℕ)(window:(K:ℝ)*d < t)(room:(M:ℝ)*(t+d) < H)
    (small:(J:ℝ)*(α*d/t)+2*β < ε):
    ∀ᶠ n in atTop,let a:=cellsAt (R n) d;let r:=cellsAt (R n) t;let s:=cellsAt (R n) H
      N≤a ∧ K*(a+1)<r ∧ 20≤r+2+a ∧ M*(r+2+a)≤s ∧
        (J:ℝ)*(α*(a+1:ℕ)/r)+2*β<ε:=by
  let a:=fun n=>cellsAt (R n) d
  let r:=fun n=>cellsAt (R n) t
  let s:=fun n=>cellsAt (R n) H
  have as':=cellsAt_scaled R rp inf dp.le
  have rs:=cellsAt_scaled R rp inf tp.le
  have ss:=cellsAt_scaled R rp inf Hp.le
  have a1:Tendsto (fun n=>((a n+1:ℕ):ℝ)/R n) atTop (𝓝 d):=by
    simpa only [a,Nat.cast_add,Nat.cast_one,add_div,add_zero] using as'.add (scaled_constant R inf 1)
  have both:Tendsto (fun n=>((r n+2+a n:ℕ):ℝ)/R n) atTop (𝓝 (t+d)):=by
    simpa only [a,r,Nat.cast_add,Nat.cast_ofNat,add_div,add_zero] using (rs.add (scaled_constant R inf 2)).add as'
  have ratio:Tendsto (fun n=>((a n+1:ℕ):ℝ)/r n) atTop (𝓝 (d/t)):=by
    convert a1.div rs tp.ne' using 1
    funext n
    exact (div_div_div_cancel_right₀ (rp n).ne' _ _).symm
  have price:Tendsto (fun n=>(J:ℝ)*(α*(a n+1:ℕ)/r n)+2*β) atTop (𝓝 ((J:ℝ)*(α*d/t)+2*β)):=by
    simpa only [mul_div_assoc] using ((ratio.const_mul α).const_mul (J:ℝ)).add_const (2*β)
  filter_upwards [(scaled_constant R inf (N:ℝ)).eventually_lt as' dp,
    (a1.const_mul (K:ℝ)).eventually_lt rs window,(scaled_constant R inf 20).eventually_lt rs tp,
    (both.const_mul (M:ℝ)).eventually_lt ss room,price.eventually_lt_const small] with n nn inner large outer pay
  have nn':(N:ℝ)/R n<(a n:ℝ)/R n:=nn
  have in':(K:ℝ)*(((a n+1:ℕ):ℝ)/R n)<(r n:ℝ)/R n:=inner
  have out':(M:ℝ)*(((r n+2+a n:ℕ):ℝ)/R n)<(s n:ℝ)/R n:=outer
  rw [←mul_div_assoc] at in' out'
  have h1:N<a n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp nn'
  have h2:K*(a n+1)<r n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp in'
  have h3:20<r n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp large
  have h4:M*(r n+2+a n)<s n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp out'
  exact ⟨h1.le,h2,by change 20≤r n+2+a n; omega,h4.le,pay⟩

theorem choose_wall_scales (A:ℕ){ε B:ℝ}(ep:0 < ε)(bp:0 < B)(M:ℕ):
    ∃t α:ℝ,0 < t ∧ t < B ∧ 0 < α ∧ ∀K:ℕ,∀ᶠ m:ℕ in atTop,
       (K:ℝ)*(1/(m:ℝ)) < t ∧ (M:ℝ)*(t+1/m) < B ∧
       ((A*m:ℕ):ℝ)*(α*(1/(m:ℝ))/t)+2*(ε/8) < ε:=by
  let t:=B/(4*((M:ℝ)+1))
  have tp:0 < t:=by dsimp [t];positivity
  have tB:t < B:=by
    dsimp [t];apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [bp,mul_nonneg bp.le (Nat.cast_nonneg (α:=ℝ) M)]
  have mt:(M:ℝ)*t < B:=by
    have e:4*((M:ℝ)+1)*t=B:=by dsimp [t];field_simp
    nlinarith only [e,tp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) tp.le]
  let α:=ε*t/(4*((A:ℝ)+1))
  have pos:0 < α:=by dsimp [α];positivity
  have bound:(A:ℝ)*α/t+2*(ε/8) < ε:=by
    have e:4*((A:ℝ)+1)*α=ε*t:=by dsimp [α];field_simp
    suffices h:(A:ℝ)*α/t < ε/4 by linarith
    apply (div_lt_iff₀ tp).mpr; nlinarith only [e,pos]
  refine ⟨t,α,tp,tB,pos,fun K=>?_⟩
  have inv:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have a:Tendsto (fun m:ℕ=>(K:ℝ)*(1/(m:ℝ))) atTop (𝓝 0):=by simpa only [one_div,mul_zero] using inv.const_mul (K:ℝ)
  have b:Tendsto (fun m:ℕ=>(M:ℝ)*(t+1/(m:ℝ))) atTop (𝓝 ((M:ℝ)*t)):=by
    simpa only [one_div,add_zero] using ((tendsto_const_nhds (x:= t)).add inv).const_mul (M:ℝ)
  filter_upwards [a.eventually_lt_const tp,b.eventually_lt_const mt,eventually_gt_atTop (0:ℕ)] with m h j mp
  refine ⟨h,j,?_⟩
  have nz:(m:ℝ)≠0:=by exact_mod_cast mp.ne'
  have eq:((A*m:ℕ):ℝ)*(α*(1/(m:ℝ))/t)=(A:ℝ)*α/t:=by push_cast;field_simp
  simpa only [eq] using bound

#print axioms side_integer_budget
#print axioms choose_wall_scales
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


