import KiwiLean.R404.Dec23ScaleTailSqueeze
/-! Identifying an ordinary one-arm normalization from fixed circular-annulus means. No equality is asserted between the lattice square-packet normalization of GPS/CCK and the single-hexagon disk normalization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric
open scoped Topology

/-- D is the unknown scaled GPS denominator. At aperture j, f is the
actual normalized annular site-density mean. Its limiting value may vary
arbitrarily with j. Shrinking the observation cell around the center of the outer circle pins D to one *common* positive limit. -/
theorem denominator_from_shrinking_disk_means {I:Type*}{l:Filter I}[NeBot l]
    (D:I→ℝ){c k K:ℝ}(cp:0<c)(kp:0<k)(KP:0<K)(bounds:∀ᶠ i in l,k≤D i ∧ D i≤K)
    (means:∀j:ℕ,0<j→∃m:ℝ,∃f:I→ℝ,Tendsto f l (𝓝 m) ∧
        ∀ᶠ i in l,0≤f i ∧ |D i*f i-c|≤c/(j+1:ℕ)) :
    ∃d:ℝ,0<d ∧ Tendsto D l (𝓝 d):=by
  let e:=fun j:ℕ=>(K+c)*(j:ℝ)⁻¹*(2*K/c)
  have lim:Tendsto e atTop (𝓝 0):=by
    simpa only [e,mul_zero,zero_mul] using (nat_inv_for_squeeze.const_mul (K+c)).mul_const (2*K/c)
  obtain ⟨d,W⟩:=scalar_limit_from_filter_balls D e lim (by
    intro j jp
    obtain ⟨m,f,T,close⟩:=means j jp
    have jpos:0<(j:ℝ):=Nat.cast_pos.mpr jp
    have j1:(1:ℝ)≤j:=by exact_mod_cast jp
    have small:c/(j+1:ℕ)≤c/2:=by
      push_cast;gcongr;linarith
    have mlow:c/(2*K)≤m:=le_of_tendsto T (by
      filter_upwards [bounds,close] with i A B
      have L: c/2 ≤ K*f i:=(by linarith only [(abs_le.mp B.2).1,small]:c/2≤D i*f i).trans (mul_le_mul_of_nonneg_right A.2 B.1)
      apply (div_le_iff₀ (by positivity:0<2*K)).mpr
      linarith only [L])
    have mp:0<m:=(div_pos cp (by positivity)).trans_le mlow
    refine ⟨c/m,?_⟩
    filter_upwards [bounds,close,Metric.tendsto_nhds.mp T _ (inv_pos.mpr jpos)] with i A B near
    rw [Real.dist_eq] at near
    have di:0<D i:=kp.trans_le A.1
    have bi:c/(j+1:ℕ)≤c*(j:ℝ)⁻¹:=by
      rw [←div_eq_mul_inv]
      apply div_le_div_of_nonneg_left cp.le jpos
      norm_num
    have err:|D i*m-c|≤(K+c)*(j:ℝ)⁻¹:=by
      calc _ ≤ |D i*m-D i*f i|+|D i*f i-c|:=abs_sub_le _ _ _
           _ = D i*|f i-m|+|D i*f i-c|:=by rw [←mul_sub,abs_mul,abs_of_pos di,abs_sub_comm m]
           _ ≤ K*(j:ℝ)⁻¹+c*(j:ℝ)⁻¹:=add_le_add (mul_le_mul A.2 near.le (abs_nonneg _) KP.le) (B.2.trans bi)
           _ = _:=by ring
    have inv:m⁻¹≤2*K/c:=by
      calc _ ≤ (c/(2*K))⁻¹:=inv_anti₀ (by positivity) mlow
           _ = _ := by rw [inv_div]
    calc |D i-c/m| = |D i*m-c|*m⁻¹:=by rw [←div_eq_mul_inv,←abs_of_pos mp,←abs_div];congr 1;field_simp [mp.ne']
         _ ≤ _:=mul_le_mul err inv (inv_nonneg.mpr mp.le) (by positivity))
  exact ⟨d,kp.trans_le (le_of_tendsto W (bounds.mono fun _ h=>h.1)),W⟩

#print axioms denominator_from_shrinking_disk_means
end KiwiLean.R404.Triangular.RecordCross
end
