import KiwiLean.R404.Dec24NolinRoundAdapters
import KiwiLean.R404.Dec24NolinCyclicSignature
import KiwiLean.R404.Dec24NolinRectangleTrim
import KiwiLean.R404.Dec24OrdinaryShortcutBudget
/-! Full finite-box/arm input reconciler for R404. The only Nolin priors
are (3.4), Theorem 26 (6.1), and the lower side of Proposition 32 (7.13).
At criticality only the ordinary six-arm bound of Camia–Newman (11) and
the disk four-arm normalization from DGLZ are used. See each adapter for
the exact strong/weak event inequalities (not identities). -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
def minority (p:Bias):Bias:= if (p:ℝ)<1/2 then p else unitInterval.symm p
/-- Eq. (3.1), off critical; the value at critical is ignored throughout
by the first alternative of `embeddedWindow`, i.e. L(1/2)=∞. -/
def nolinLength (ε:ℝ)(p:Bias):ℕ := sInf {n:ℕ|0<n ∧
  (siteLaw (minority p)).real (relaxedHorizontal 0 0 n n)≤ε}
structure PublishedNolin (ε:ℝ) (K q g η:ℝ) : Prop where
  epsilon_pos : 0<ε
  epsilon_half : ε<1/2
  positive_K : 0≤K
  positive_q : 0<q
  positive_g : 0<g
  near : 0<η
  /-- (3.4), specializing the homogeneous closed colour in one translate, at heights n≥3 to exclude degenerate strips with no interior row. -/
  rsw : ∀ p:Bias,∀ color:Bool,∀ n:ℕ,3≤n→embeddedWindow p (nolinLength ε) n →
     q≤(siteLaw (if color then p else unitInterval.symm p)).real (relaxedHorizontal (-1) (-1) (803*n) n)
  /-- Exact (6.1) comparison for the *same* ordinary cyclic event at both parameters,
  with either convention for sharing the uncolored endpoints. -/
  comp : ∃ free:Bool,∀ p:Bias,∀ c:Site,∀ r t:ℕ,1≤r→r+1<t→embeddedWindow p (nolinLength ε) t →
    ∀ s:WordSet,(siteLaw p).real (cyclicArmEvent free c r t s.val) ≤
      K * (siteLaw KiwiLean.R398.Arm.critical).real (cyclicArmEvent free c r t s.val)
  /-- Lower bound (7.13); relaxing the terminal marker disjointness
  in `axialFour` only increases the right-hand side. -/
  product : ∀ p:Bias, (p:ℝ)≠1/2 → |(p:ℝ)-1/2|<η →
     g≤|(p:ℝ)-1/2|*(nolinLength ε p:ℝ)^2*axialFour (nolinLength ε p)

theorem shortcut_inputs_of_published {p:ℝ→Bias}{c K q g η ε C β Λ:ℝ}(qprior:PublishedNolin ε K q g η)
    (lp:0<Λ)(cp:0≤C)(bp:0<β) (crit:CriticalSix C β)
    (sharp:Sharp (fun R=>Clock.weight (diskExit R)) c)
    (scale:∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ))) :
    ∃ b B,0<b ∧ b≤1 ∧ 0≤B ∧ ShortcutUnitPublishedInputs p b B β := by
  have limit:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have prod : ∀ᶠ R:ℝ in atTop, (p R:ℝ)≠1/2→g≤|(p R:ℝ)-1/2|*(nolinLength ε (p R):ℝ)^2*axialFour (nolinLength ε (p R)) := by
    filter_upwards [scale,limit.eventually_lt_const qprior.near] with R bd small diff
    exact qprior.product _ diff (bd.trans_lt small)
  obtain ⟨d,dp,len⟩ := characteristic_window sharp lp qprior.positive_g scale prod
  obtain ⟨free,comparison⟩:=qprior.comp
  have compare:WindowComparison p (nolinLength ε) K:=Eventually.of_forall
    (fun R c r t lo room win s=>strong_weak_of_cyclic qprior.positive_K (comparison (p R) c r t lo room win s))
  obtain ⟨B,bpos,arm⟩:=round_of_nolin_words dp qprior.positive_K cp bp len compare crit
  have rsw:∀ᶠ R:ℝ in atTop, ∀ n:ℕ,3≤n→(n:ℝ)≤d*R →
     q≤(siteLaw (unitInterval.symm (p R))).real (relaxedHorizontal (-1) (-1) (803*n) n):=by
    filter_upwards [len] with R length n nn nh
    exact qprior.rsw _ false _ nn (length.imp id (fun h=>nh.trans h))
  exact published_shortcuts p dp bpos bp (half_pos dp) qprior.positive_q arm (strips_from_relaxed dp rsw)

theorem bounded_parameter {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) :
    ∀ᶠ R : ℝ in atTop, |(f.p R:ℝ)-1/2| ≤(|lam|+1)*R^(-(3/4:ℝ)) := by
  have h := (Metric.tendsto_nhds.mp f.parameter_limit) 1 one_pos
  filter_upwards [h,f.parameter_eq,eventually_gt_atTop (0:ℝ)] with R hR he R0
  have h' : |f.parameter R-lam|<1 := by simpa only [Real.dist_eq] using hR
  have absP : |f.parameter R| ≤|lam|+1 := by
    calc
      _ = |(f.parameter R-lam)+lam| := by rw [sub_add_cancel]
      _ ≤ |f.parameter R-lam|+|lam| := abs_add_le _ _
      _ ≤ _ := by linarith only [h']
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg R0.le _)]
  exact mul_le_mul_of_nonneg_right absP (Real.rpow_nonneg R0.le _)

theorem multipoint_shortcut_inputs {ι:Type*} {z:ι→PhysicalPlane}{o:ι}{lam c K q g η ε C β:ℝ}
    (f:NearCriticalMultipointPath z o lam)(qprior:PublishedNolin ε K q g η)(cp:0≤C)(bp:0<β)
    (crit:CriticalSix C β)(sharp:Sharp (fun R=>Clock.weight (diskExit R)) c) :
    ∃ b B,0<b ∧ b≤1 ∧ 0≤B ∧ ShortcutUnitPublishedInputs f.p b B β :=
  shortcut_inputs_of_published qprior (by positivity : 0<|lam|+1) cp bp crit sharp
    (bounded_parameter f)
#print axioms shortcut_inputs_of_published
#print axioms multipoint_shortcut_inputs
end KiwiLean.R404.Triangular.OrdinaryArms
