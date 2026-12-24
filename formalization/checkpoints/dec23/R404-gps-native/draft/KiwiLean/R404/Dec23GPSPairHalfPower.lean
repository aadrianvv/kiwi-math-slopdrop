import KiwiLean.R404.Dec23GPSPairFireShells

/-! The two-point count costs only the rough moving-inner four-arm exponent
one. After multiplication by both physical firing rates, the bound is
O(sqrt(tolerance)) on every fixed positive retained-importance scale. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical Topology
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

theorem dyadic_pair_halfpower (p q:Bias) {A B:ℝ} (a0:0≤A) (b0:0≤B)
    (micro:∀n:ℕ,frozenCost p 0 (2^n)≤A/alpha^n)
    (outer:∀l j:ℕ,l<j→frozenCost p (2^l) (2^j)≤B*((2:ℝ)^l/(2:ℝ)^j))
    (j n:ℕ) (room:n+2<j):
    25*4^n*pairFee p q j n≤(max (400*A) (100*(A*alpha^3)^2*B))*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^n:=by
  let U:=max (400*A) (100*(A*alpha^3)^2*B)
  obtain ⟨d2,_,γ,g1⟩:=mixed_choices
  have ap:0<alpha:=lt_of_lt_of_le (by norm_num) d2
  have go:(8:ℝ)^n/(alpha^n*alpha^n)=gamma^n:=by
    rw [γ,div_pow,mul_pow];norm_num
  have sq0:0≤(q:ℝ)^2:=sq_nonneg _
  have j0:0<(2:ℝ)^j:=by positivity
  change _≤U*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^n
  by_cases big:3≤n
  · have eq:alpha^n=alpha^(n-3)*alpha^3:=by rw [←pow_add,Nat.sub_add_cancel big]
    have root:frozenCost p 0 (2^(n-3))≤(A*alpha^3)/alpha^n:=(micro _).trans_eq (by rw [eq];field_simp)
    have D:=pow_le_pow_left₀ (show 0≤frozenCost p 0 (2^(n-3)) from measureReal_nonneg) root 2
    have H:=outer (n+2) j room
    have g:=mul_le_mul (mul_le_mul_of_nonneg_left D sq0) H measureReal_nonneg (by positivity)
    rw [pairFee,ite_eq_left big]
    refine (mul_le_mul_of_nonneg_left g (show 0≤25*(4:ℝ)^n by positivity)).trans ?_
    have power:(4:ℝ)^n*(2:ℝ)^n=8^n:=by rw [←mul_pow];norm_num
    calc 25*(4:ℝ)^n*((q:ℝ)^2*((A*alpha^3)/alpha^n)^2*(B*((2:ℝ)^(n+2)/(2:ℝ)^j)))
            =(100*(A*alpha^3)^2*B)*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^n:=by
            rw [←go,←power,pow_add];norm_num;ring
         _≤_:=by gcongr;exact le_max_right _ _
  · rw [pairFee,ite_eq_right big]
    have jle: (2:ℝ)^j≤alpha^j:=pow_le_pow_left₀ (by norm_num) d2 _
    have root: frozenCost p 0 (2^j)≤A/(2:ℝ)^j:=(micro _).trans (div_le_div_of_nonneg_left a0 j0 jle)
    have few: (4:ℝ)^n≤16:=by simpa using pow_le_pow_right₀ (by norm_num:(1:ℝ)≤4) (show n≤2 by omega)
    have U0:0≤U:=(mul_nonneg (by norm_num) a0).trans (le_max_left _ _)
    have co:25*(4:ℝ)^n*A≤U:=(mul_le_mul_of_nonneg_right (show 25*(4:ℝ)^n≤400 by linarith only [few]) a0).trans (le_max_left _ _)
    have pay:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co sq0) (show 0≤1/(2:ℝ)^j by positivity)
    calc 25*(4:ℝ)^n*((q:ℝ)^2*frozenCost p 0 (2^j))≤25*(4:ℝ)^n*((q:ℝ)^2*(A/(2:ℝ)^j)):=by gcongr
         _=(25*(4:ℝ)^n*A)*(q:ℝ)^2*(1/(2:ℝ)^j):=by ring
         _≤U*(q:ℝ)^2*(1/(2:ℝ)^j):=pay
         _≤_:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ g1.le)

theorem finite_pair_halfpower (S:Finset Site) (p q:Bias) {A B:ℝ} (a0:0≤A) (b0:0≤B)
    (micro:∀n:ℕ,frozenCost p 0 (2^n)≤A/alpha^n)
    (outer:∀l j:ℕ,l<j→frozenCost p (2^l) (2^j)≤B*((2:ℝ)^l/(2:ℝ)^j))
    (k K j:ℕ) (bounds:k<2^(K+1)) (room:K+2<j):
    ((siteLaw p).prod (siteLaw q)).real (neighborAlarm S k (2^j))≤
      (S.card:ℝ)*(max (400*A) (100*(A*alpha^3)^2*B)/(gamma-1))*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^(K+1):=by
  let U:=max (400*A) (100*(A*alpha^3)^2*B)
  let c:=U*(q:ℝ)^2*(1/(2:ℝ)^j)
  have pay:∀n∈range (K+1),25*(4:ℝ)^n*pairFee p q j n≤c*gamma^n:=fun n hn=>
    dyadic_pair_halfpower p q a0 b0 micro outer j n (by have:=mem_range.mp hn;omega)
  have U0:0≤U:=(mul_nonneg (by norm_num) a0).trans (le_max_left _ _)
  have c0:0≤c:=by dsimp only [c];positivity
  have γp:0<gamma-1:=sub_pos.mpr mixed_choices.2.2.2
  have sum:∑n∈range (K+1),gamma^n≤gamma^(K+1)/(gamma-1):=by
    rw [le_div_iff₀ γp,geom_sum_mul];linarith
  have sm:=Finset.sum_le_sum pay;rw [←Finset.mul_sum] at sm
  refine (close_count S p q k K j bounds room).trans ((mul_le_mul_of_nonneg_left (sm.trans (mul_le_mul_of_nonneg_left sum c0)) (Nat.cast_nonneg _)).trans_eq ?_)
  dsimp only [c,U];ring

#print axioms finite_pair_halfpower
end KiwiLean.R404.Triangular.GPSLocal
