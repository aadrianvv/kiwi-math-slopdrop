import KiwiLean.S0002.AntiperiodicGap
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Spectral
/-- The order-two gain survives all uniform errors on actual curves. -/
theorem absorb_errors {s ε δ K A B C D L J H N Q V : ℝ}
    (ss : 1≤s) (s2 : s≤2) (defd : δ=s^2-1) (near : |ε|≤1)
    (k0 : 0≤K) (a0 : 0≤A) (b0 : 0≤B) (c0 : 0≤C) (d0 : 0≤D)
    (extra : δ≤K*ε^2) (taylor : |L-(period*s+ε*J+ε^2*H)|≤s*period*D*|ε|^3)
    (first : |J-N|≤A*δ) (second : |H-Q|≤B*sqrt δ)
    (kinetic : V≤period*δ+C*δ^2) (q : ε^2*(π/6)≤ε^2*Q+V/2+ε*N) :
    period+ε^2*(π/6)-(2*period*D+A*K+B*sqrt K+(C+period)*K^2)*|ε|^3≤L := by
  have p := (by positivity : 0≤period)
  have d : 0≤δ := by rw [defd];nlinarith only [ss,sq_nonneg (s-1)]
  have e0 := abs_nonneg ε
  have sq : sqrt δ≤sqrt K*|ε| := by
    rw [←Real.sqrt_sq_eq_abs ε,←sqrt_mul k0]
    exact Real.sqrt_le_sqrt extra
  have fj : -(ε*(J-N))≤A*K*|ε|^3 := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    have I := mul_le_mul_of_nonneg_left (first.trans (mul_le_mul_of_nonneg_left extra a0)) e0
    exact I.trans_eq (by rw [show |ε|^3=ε^2*|ε| by rw [pow_succ (n:=2),sq_abs]];ring)
  have hj : -(ε^2*(H-Q))≤B*sqrt K*|ε|^3 := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have I := mul_le_mul_of_nonneg_left (second.trans (mul_le_mul_of_nonneg_left sq b0)) (sq_nonneg ε)
    exact I.trans_eq (by rw [show |ε|^3=ε^2*|ε| by rw [pow_succ (n:=2),sq_abs]];ring)
  have sd : s-1≤δ := by rw [defd];nlinarith only [ss,sq_nonneg (s-1)]
  have sd2 : (s-1)^2≤δ^2 := (sq_le_sq₀ (sub_nonneg.mpr ss) d).2 sd
  have d2 : δ^2≤K^2*|ε|^3 := by
    have U := (sq_le_sq₀ d (mul_nonneg k0 (sq_nonneg ε))).2 extra
    have c3 : (ε^2)^2≤|ε|^3 := by
      calc _ = |ε|^3*|ε| := by rw [←sq_abs ε];ring
           _ ≤ |ε|^3*1 := mul_le_mul_of_nonneg_left near (pow_nonneg e0 _)
           _ = _ := mul_one _
    rw [mul_pow] at U
    exact U.trans (mul_le_mul_of_nonneg_left c3 (sq_nonneg K))
  have eq : period*s=period+period*δ/2-period*(s-1)^2/2 := by rw [defd];ring
  have v : V≤(2*(period*s-period))+(C+period)*K^2*|ε|^3 := by
    nlinarith only [kinetic,eq,mul_le_mul_of_nonneg_left sd2 p,
      mul_le_mul_of_nonneg_left d2 (add_nonneg c0 p)]
  have tt := (abs_le.mp taylor).1
  have sD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 p) d0) (pow_nonneg e0 3)
  have errNN : 0≤(C+period)*K^2*|ε|^3 := by positivity
  nlinarith only [tt,sD,fj,hj,q,v,errNN]


#print axioms absorb_errors
end
end KiwiLean.S0002.PhysicalFourier
