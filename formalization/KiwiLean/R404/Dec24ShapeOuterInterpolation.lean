import KiwiLean.R404.Dec24ShapeRadiusCompactGrid
/-! At fixed integer base 4s pass from the population-capped outer
bound to the actual exact-mass conditional law, uniformly in real K. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
theorem interpolate_outer_radii {s n:ℕ}(sp:0<s)(p:Set.Icc (0:ℝ) 1)
    {B D C l v:ℝ}(B0:0<B)(lp:0<l)
    (nhi:(n:ℝ)≤v*((4*s:ℕ):ℝ)^volumeExponent)
    (cap:∀K:ℝ,1≤K→(siteLaw p).real {ω:Config|ENNReal.ofReal (K*((4*s:ℕ):ℝ))≤clusterRadius ω ∧
       clusterVolume ω≤((⌊(v+B+1)*((4*s:ℕ):ℝ)^volumeExponent⌋₊:ℕ):ℕ∞)}≤C*((4*s:ℕ):ℝ)^(-armExponent)*Real.exp (-(shapeRate*K)))
    (fisher:∀J:ℕ,4*s≤J→
       let r:=((4*s:ℕ):ℝ)
       let M:=⌈B*r^volumeExponent⌉₊
       let x:=shapeRate*((J:ℝ)/r)
       (siteLaw p).real {ω| (J:ℝ≥0∞)≤clusterRadius ω ∧ (n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≤((n+M:ℕ):ℕ∞)}≤C*r^(-armExponent)*Real.exp (-x) →
       conditionedRadius p n (J:ℝ)≤Real.sqrt (4*D*C)/l*Real.exp (-(x/2))):
    ∀K:ℝ,1≤K→conditionedRadius p n (K*((4*s:ℕ):ℝ))≤
      (Real.sqrt (4*D*C)/l*Real.exp (shapeRate/2))*Real.exp (-(shapeRate/2*K)):=by
  intro K kp
  let r:ℝ:=((4*s:ℕ):ℝ)
  let J:=⌊K*r⌋₊
  let M:=⌈B*r^volumeExponent⌉₊
  have r1:1≤r:=by dsimp [r];exact_mod_cast (show 1≤4*s by omega)
  have rp:0<r:=by linarith
  have rd:1≤r^volumeExponent:=Real.one_le_rpow r1 volumeExponent_pos.le
  have rb:0≤B*r^volumeExponent:=mul_nonneg B0.le (by linarith)
  have jr:4*s≤J:=Nat.le_floor (by change r≤K*r;nlinarith only [mul_le_mul_of_nonneg_right kp rp.le])
  have jK:1≤(J:ℝ)/r:=(one_le_div rp).mpr (Nat.cast_le.mpr jr)
  have Jle:(J:ℝ)≤K*r:=Nat.floor_le (by positivity)
  have lj:K-1≤(J:ℝ)/r:=(le_div_iff₀ rp).mpr (by
    have z:K*r<(J:ℝ)+1:=Nat.lt_floor_add_one _
    nlinarith only [z,r1])
  have msize:n+M≤⌊(v+B+1)*r^volumeExponent⌋₊:=by
    apply Nat.le_floor
    have z:(M:ℝ)<B*r^volumeExponent+1:=Nat.ceil_lt_add_one rb
    push_cast
    nlinarith only [nhi,z,rd]
  have eventSub:{ω:Config| (J:ℝ≥0∞)≤clusterRadius ω ∧ (n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≤((n+M:ℕ):ℕ∞)}⊆
      {ω:Config| ENNReal.ofReal (((J:ℝ)/r)*r)≤clusterRadius ω ∧ clusterVolume ω≤((⌊(v+B+1)*r^volumeExponent⌋₊:ℕ):ℕ∞)}:=by
    intro ω h
    refine ⟨?_,h.2.2.trans (by exact_mod_cast msize)⟩
    rw [div_mul_cancel₀ _ rp.ne',ENNReal.ofReal_natCast];exact h.1
  have interp:=fisher J jr ((measureReal_mono eventSub).trans (cap _ jK))
  have exp_b:Real.exp (-(shapeRate*((J:ℝ)/r)/2))≤Real.exp (shapeRate/2)*Real.exp (-(shapeRate/2*K)):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left lj shapeRate_pos.le]
  exact ((conditioned_antitone p n Jle).trans interp).trans ((mul_le_mul_of_nonneg_left exp_b (by positivity)).trans_eq (mul_assoc _ _ _).symm)
#print axioms interpolate_outer_radii
end KiwiLean.R404.Triangular.Shape
