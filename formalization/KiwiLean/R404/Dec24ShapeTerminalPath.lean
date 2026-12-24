import KiwiLean.R404.Dec24ShapeActualMarkedDifferences
import KiwiLean.R404.Dec24UniformDyadicFisher

/-! Compact spatial support and the proved mixed-state cutoff give a
single constant at every terminal base radius 4s≤R on each raw-bias
path. No cutoff has to be chosen as a function of the test value n. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

theorem path_marked_terminal_slope {σ:Type*} {lam:ℝ} (P:σ→NearCriticalSpatialPath lam)
    (cofinal:∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s) (j:σ) (fisher:UniformOrdinaryFisher (P j).p)
    {m:ℕ} (mp:0<m) (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp:∀i,HasCompactSupport (φ i)) :
    ∃ C≥0,∀ᶠ R:ℝ in atTop,∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤R→∀n:ℕ,
      |markedRadiusAtom φ ((P j).p R) R (4*s) (n+1)-markedRadiusAtom φ ((P j).p R) R (4*s) n| ≤
        C*(((4*s:ℕ):ℝ)^(-(armExponent+2*volumeExponent))) := by
  obtain ⟨T,T1,supp⟩:=shape_spatial_support φ comp
  obtain ⟨K,TK,A,A0,bnd,_⟩:=cofinal T
  have Kp : 0≤K := (zero_le_one.trans T1).trans TK
  have Ts : T ≤ euclideanCutoffBoxScale K := TK.trans ((by linarith only [Kp] : K≤2*K).trans (le_max_right _ _))
  obtain ⟨t,K₁,k,sh,lo,a,b,c,ε,t20,k₁p,kp,shp,ep,lop,lo1,ap,bp,cp,hF⟩:=fisher
  obtain ⟨E,E0,γ,gp,h⟩:=actual_marked_differences mp t20 k₁p kp shp ep lop lo1 ap bp cp simpleOuterFaceBoundary
  let Q:=‖shapeSpatialProduct φ‖^2*((latticeVolumeMomentConstant A*T^volumeExponent)^(m*2)*((m*2).factorial:ℝ))
  let C:=fourierConstant volumeExponent γ 1*(Real.sqrt Q*E)
  have cp' : 0≤C:=mul_nonneg (fourierConstant_pos volumeExponent_pos gp _).le (mul_nonneg (Real.sqrt_nonneg _) E0)
  refine ⟨C,cp',?_⟩
  filter_upwards [hF,bnd j,eventually_ge_atTop (1:ℝ)] with R F As R1
  intro s sp sr n
  have rp := zero_lt_one.trans_le R1
  have arm : ∀L:ℕ,0<L→(L:ℝ)≤T*R/2→(siteLaw ((P j).p R)).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent) :=
    fun L lp leq => As L lp (leq.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Ts rp.le) (by norm_num)))
  obtain ⟨e1,e2,data⟩:=F
  have hh:=h sp (sides s sp) ((P j).p R) e1 e2 (data s sp sr) R1 sr T1 A0 arm φ (supp rp) 1 n
  simpa only [diff,Nat.cast_one,one_add_one_eq_two,mul_comm volumeExponent 2,C,Q] using hh

#print axioms path_marked_terminal_slope
end KiwiLean.R404.Triangular
end
