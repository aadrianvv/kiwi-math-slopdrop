import KiwiLean.R404.Dec24LiteralNolinOneArm
import KiwiLean.R404.Dec24NolinLengthExpansion
import KiwiLean.R404.Dec24CriticalBoxArms
/-! All colored root-cluster one-arm powers to a prescribed physical
radius A, uniformly over homogeneous near-critical bias paths. The only
near-critical arm comparison is Nolin's (6.1) on its actual single
uncolored-marker word, strictly within its own characteristic length.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped ENNReal Topology
def PublishedOneWord : Prop :=
  ∀ ε:ℝ,0<ε→ε<1/2→ ∃ a B:ℝ,0<a ∧ 0<B ∧
   ∀ (p:Bias)(n:ℕ),2≤n→embeddedWindow p (nolinLength ε) n →
     a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker n) ≤ (siteLaw p).real (oneMarker n) ∧
     (siteLaw p).real (oneMarker n) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker n)

theorem one_word_to_colored {p:Bias}{a B k K:ℝ}{n:ℕ}
    (pq:(1/4:ℝ)≤p)(ap:0<a)(Bp:0<B)(kp:0<k)(Kp:0<K)(npos:0<n)
    (crit:∀ m:ℕ,0<m→BoxPowers KiwiLean.R398.Arm.critical k K m)
    (cmp:∀ m:ℕ,2≤m→m≤n+1→
       a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m) ≤ (siteLaw p).real (oneMarker m) ∧
       (siteLaw p).real (oneMarker m) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m)) :
      BoxPowers p ((1/4)*a*k*2^(-armExponent)) (max 1 (B*2*K*((1/2:ℝ)^(-armExponent)))) n := by
  let pc:=KiwiLean.R398.Arm.critical
  have E:0<armExponent:=by norm_num [armExponent]
  have np:0<(n:ℝ):=by exact_mod_cast npos
  have n1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  constructor
  · have near: a*(siteLaw pc).real (fullPlaneArm 0 (n+1)) ≤ (siteLaw p).real (oneMarker (n+1)) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (colored_in_marker (by omega))) ap.le).trans
         (cmp _ (by omega) le_rfl).1
    have low: (1/4:ℝ)*(a*(k*((n+1:ℕ):ℝ)^(-armExponent))) ≤ (siteLaw p).real (fullPlaneArm 0 n) :=
      (mul_le_mul pq ((mul_le_mul_of_nonneg_left (crit _ (by omega)).1 ap.le).trans near)
         (by positivity) p.2.1).trans (origin_factor _)
    have pow: 2^(-armExponent)*(n:ℝ)^(-armExponent) ≤ ((n+1:ℕ):ℝ)^(-armExponent) := by
      rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) np.le]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · push_cast;linarith
      · exact neg_nonpos.mpr E.le
    nlinarith only [low,mul_le_mul_of_nonneg_left pow (show 0≤(1/4:ℝ)*a*k by positivity)]
  · by_cases ns:n=1
    · subst n
      simp only [Nat.cast_one,Real.one_rpow,mul_one]
      exact (measureReal_le_one (μ:=siteLaw p)).trans (le_max_left _ _)
    have h2:2≤n:=by omega
    let m:=n-1
    have mh:0<m:=by dsimp [m];omega
    have successor:m+1=n:=by dsimp [m];omega
    have center:(1/2:ℝ)*(siteLaw pc).real (oneMarker n)≤(siteLaw pc).real (fullPlaneArm 0 m):=by
      have hh:=origin_factor (p:=pc) m
      rwa [successor] at hh
    have upper:(siteLaw p).real (fullPlaneArm 0 n)≤ B*(2*(K*(m:ℝ)^(-armExponent))) := by
      have lo: (siteLaw pc).real (oneMarker n) ≤ 2*((siteLaw pc).real (fullPlaneArm 0 m)):=by linarith only [center]
      exact ((measureReal_mono (colored_in_marker (by omega))).trans (cmp n h2 (by omega)).2).trans
        (mul_le_mul_of_nonneg_left (lo.trans (mul_le_mul_of_nonneg_left (crit m mh).2 (by norm_num))) Bp.le)
    have denom:(1/2:ℝ)*n≤m:=by
      have z:(m:ℝ)+1=n:=by exact_mod_cast successor
      have two:(2:ℝ)≤n:=by exact_mod_cast h2
      linarith only [z,two]
    have pow:(m:ℝ)^(-armExponent)≤(1/2:ℝ)^(-armExponent)*(n:ℝ)^(-armExponent):=by
      rw [←Real.mul_rpow (by norm_num:0≤(1/2:ℝ)) np.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) denom (neg_nonpos.mpr E.le)
    have hh: (siteLaw p).real (fullPlaneArm 0 n) ≤ (B*2*K*((1/2:ℝ)^(-armExponent)))*(n:ℝ)^(-armExponent):=by
      nlinarith only [upper,mul_le_mul_of_nonneg_left pow (show 0≤B*2*K by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg np.le _))

theorem common_colored_powers {ε q g η Λ c d A:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(a0:0<A)(lp:0<Λ)(dp:0<d)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ k K:ℝ,0<k ∧ 0<K ∧ ∀ p:ℝ→Bias,SmallBias Λ p →
       ∀ᶠ R:ℝ in atTop,∀ n:ℕ,0<n → (n:ℝ)≤A*R → BoxPowers (p R) k K n := by
  obtain ⟨e,ep,eh,width⟩:=physical_window_at_any_fixed_scale P amp (A:=A+1) (by linarith) lp sharp4
  obtain ⟨a,B,ap,Bp,cmp⟩:=oneWord e ep eh
  obtain ⟨k,K,kp,Kp,crit⟩:=critical_box_powers dp sharp1
  refine ⟨(1/4)*a*k*2^(-armExponent),max 1 (B*2*K*((1/2:ℝ)^(-armExponent))),by positivity,
    one_pos.trans_le (le_max_left _ _),?_⟩
  intro p h
  filter_upwards [width p h,smallBias_near h (by norm_num:0<(1/4:ℝ)),eventually_ge_atTop (1:ℝ)] with R win bias big n hn rn
  have almost: (1/4:ℝ)≤p R:=by linarith only [(abs_lt.mp bias).1]
  apply one_word_to_colored almost ap Bp kp Kp hn crit
  intro m mh mn
  apply cmp _ _ mh
  rcases win with pc|lo
  · exact Or.inl pc
  · right
    have mm:(m:ℝ)≤(n:ℝ)+1:=by exact_mod_cast mn
    nlinarith only [mm,rn,lo,big]
#print axioms one_word_to_colored
#print axioms common_colored_powers
end KiwiLean.R404.Triangular.OrdinaryArms
