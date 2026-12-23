import KiwiLean.R404.Dec23PeriodicOrdinaryArmPrices
/-! Genuine ordinary arm prices throughout a suitable fixed fraction of
every *nonzero* bounded nearcritical parameter window. No limit at λ=0
is used as an unproved continuity input; the uniform small aperture follows
from the actual Bernoulli four/one/annular estimates by a diagonal argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter Real MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem vanishing_to_uniform_aperture {X:Type*}(w:ℝ→X→ℝ)(non:∀r x,0≤w r x)(P:ℝ→X→Prop)
    (all:∀(R:ℕ→ℝ)(x:ℕ→X),Tendsto R atTop atTop→Tendsto (fun n=>w (R n) (x n)) atTop (𝓝 0)→∀ᶠ n in atTop,P (R n) (x n)):
    ∃b:ℝ,0<b ∧ ∃T:ℝ,∀r:ℝ,T≤r→∀x:X,w r x≤b→P r x:=by
  by_contra! no
  have neg(n:ℕ):∃r:ℝ,(n:ℝ)≤r ∧ ∃x:X,w r x≤1/((n:ℝ)+1) ∧ ¬P r x:=by
    obtain ⟨r,rn,x,d,f⟩:=no (1/((n:ℝ)+1)) (by positivity) (n:ℝ)
    exact ⟨r,rn,x,d,f⟩
  choose R grow xs dose fail using neg
  have up:Tendsto R atTop atTop:=tendsto_atTop_mono grow tendsto_natCast_atTop_atTop
  have zero:Tendsto (fun n=>w (R n) (xs n)) atTop (𝓝 0):=squeeze_zero (fun n=>non _ _) dose tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,h⟩:=(all R xs up zero).exists
  exact fail n h

theorem compact_tag_prices {M D K:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K):
    ∃A b T:ℝ,1≤A ∧ 0<b ∧ ∀r:ℝ,T≤r→∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ)≤b → TagPrices p r A:=by
  obtain ⟨A,A1,proof⟩:=eventual_tag_prices env K1 uniform
  let w(r:ℝ)(p:Icc (0:ℝ) 1):ℝ:=|(p:ℝ)-(critical:ℝ)| * (max 0 r)^(3/4:ℝ)
  let P(r:ℝ)(p:Icc (0:ℝ) 1):Prop:=TagPrices p r A
  obtain ⟨b,bp,T,E⟩:=vanishing_to_uniform_aperture w (fun r p=>mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_max_left _ _) _)) P (by
    intro R p inf small
    have eq:∀ᶠ n in atTop,w (R n) (p n)=|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ):=by
      filter_upwards [inf.eventually (eventually_ge_atTop (0:ℝ))] with n pos
      simp only [w,max_eq_right pos]
    have H:=proof R p inf (small.congr' eq)
    exact H.mono fun n h=>h (p n) le_rfl)
  refine ⟨A,b,max 0 T,A1,bp,?_⟩
  intro r good p dose
  apply E r ((le_max_right _ _).trans good) p
  simpa only [w,max_eq_right ((le_max_left _ _).trans good)] using dose

theorem compact_tag_fraction {M D K:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K):
    ∃A:ℝ,1≤A ∧ ∀J:ℝ,0≤J→∃a T:ℝ,0<a ∧ a≤1 ∧ ∀r t:ℝ,T≤t→0<r→0<t→t≤a*r→
      ∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ)≤J →TagPrices p t A:=by
  obtain ⟨A,b,T,A1,bp,H⟩:=compact_tag_prices env K1 uniform
  refine ⟨A,A1,?_⟩
  intro J J0
  obtain ⟨a,ap,a1,cap⟩:=finite_radius_budget (by norm_num:0≤(1:ℝ)) J0 zero_lt_one bp
  refine ⟨a,T,ap,a1,?_⟩
  intro r t tT rp tp tr p dose
  apply H t tT p
  have cut:=Real.rpow_le_rpow tp.le tr (by norm_num:0≤(3/4:ℝ))
  rw [Real.mul_rpow ap.le rp.le] at cut
  calc _≤|(p:ℝ)-(critical:ℝ)| * (a^(3/4:ℝ)*r^(3/4:ℝ)):=mul_le_mul_of_nonneg_left cut (abs_nonneg _)
       _=(|(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ))*a^(3/4:ℝ):=by ring
       _≤J*a^(3/4:ℝ):=mul_le_mul_of_nonneg_right dose (Real.rpow_nonneg ap.le _)
       _≤b:=by simpa only [mul_one] using cap

#print axioms compact_tag_prices
#print axioms compact_tag_fraction
end KiwiLean.R404.Triangular.PeriodicPlateau