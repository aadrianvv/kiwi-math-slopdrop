import KiwiLean.R404.PivotalSwap

/-! # The uniform wide-angle step

A single power of the radius sets the angular cutoff. For any smaller
correction exponent, on every large domain with separated corners,
the four-arm estimates reduce to strictly smaller domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem decay_eq {Q : Quad} (rp : 0 < radius Q.sites) (δ : ℝ) :
    decay δ Q = radius Q.sites ^ (-δ) := by
  rw [decay,rpow_def_of_pos rp,mul_comm]

theorem mesh_bounds {A : ℝ} (D : Calibration A) {q : ℝ} (qp : 0 < q) :
    ∀ᶠ R : ℝ in atTop, let ε := R^(-q)
      mesh ε ≤ min D.r D.s ∧ 10000*(ε⁻¹*mesh ε) ≤ 1 ∧ D.coeff*mesh ε ≤ 1/100 ∧
        32*(110000+7*D.coeff)*(ε⁻¹)^3*mesh ε ≤ ε := by
  have sm := tendsto_rpow_neg_atTop qp
  have pow_small (n : ℕ) (np : n ≠ 0) : Tendsto (fun R : ℝ => (R^(-q))^n) atTop (𝓝 0) := by
    simpa only [zero_pow np] using sm.pow n
  have scaled (n : ℕ) (np : n ≠ 0) (c : ℝ) :
      Tendsto (fun R : ℝ => c*(R^(-q))^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (pow_small n np).const_mul c
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (pow_small 10 (by decide)).eventually_lt_const (lt_min D.reg.positive D.sk.positive),
    (scaled 9 (by decide) 10000).eventually_lt_const zero_lt_one,
    (scaled 10 (by decide) D.coeff).eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    (scaled 6 (by decide) (32*(110000+7*D.coeff))).eventually_lt_const zero_lt_one]
    with R rp a b c d
  dsimp only
  have ep : 0 < R^(-q) := by positivity
  refine ⟨a.le,?_,c.le,?_⟩
  · convert b.le using 2
    unfold mesh
    field_simp
  have e := mul_le_mul_of_nonneg_right d.le ep.le
  rw [one_mul] at e
  convert e using 1
  unfold mesh
  field_simp

theorem ready_window {q δ : ℝ} (qp : 0 < q) (dp : 0 < δ)
    (dq : δ ≤ q) (d1 : δ ≤ 1) (D : Calibration 3072) :
    ∀ᶠ R : ℝ in atTop, ∀ Q : Quad, radius Q.sites = R →
      Ready Q D δ (R^(-q))⁻¹ (R^(-q)) 36 1 := by
  have dec : Tendsto (fun R : ℝ => R^(-δ)*factor δ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop dp).mul_const (factor δ)
  filter_upwards [mesh_bounds D qp,layer_eventually qp (by norm_num : (36:ℝ) ≤ 36)
      zero_le_one (by norm_num : (3072:ℝ) ≤ 3072),
    dec.eventually_lt_const zero_lt_one,eventually_ge_atTop (1:ℝ)]
    with R bounds layer tiny r1
  intro Q eq
  have rp := zero_lt_one.trans_le r1
  have e1 := rpow_le_one_of_one_le_of_nonpos r1 (neg_nonpos.mpr qp.le)
  have lower : R^(-q) ≤ decay δ Q := by
    rw [decay_eq (eq.symm ▸ rp),eq]
    exact rpow_le_rpow_of_exponent_le r1 (neg_le_neg dq)
  refine ⟨layer.1,by norm_num,layer.2,bounds.1,(one_le_inv₀ (by positivity)).mpr e1,
    bounds.2.1,dp,d1,?_,?_,bounds.2.2.1,bounds.2.2.2.trans lower⟩
  · rw [decay_eq (eq.symm ▸ rp),eq]
    exact rpow_le_one_of_one_le_of_nonpos r1 (neg_nonpos.mpr dp.le)
  rw [decay_eq (eq.symm ▸ rp),eq]
  exact tiny.le

def separated (q : ℝ) (Q : Quad) := Wide ((radius Q.sites ^ (-q))⁻¹) Q.offsets

theorem radius_pos {Q : Quad} (marked : MarkedQuad Q) : 0 < radius Q.sites := by
  obtain ⟨_,_,D,_,_,_,rfl⟩ := marked
  exact D.toDiskMap.pos

theorem child_radius {ε C : ℝ} {Q : Quad} {S : Scan Q} (P : Parallel S ε C)
    (fine : Fine ε C) (marked : MarkedQuad Q) (ω : Config) (next : MarkedQuad (S.final ω)) :
    radius Q.sites / 2 ≤ radius (S.final ω).sites := by
  have lp : 1/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [log_div one_ne_zero (by norm_num),log_one] at e
    linarith
  have a := (P.tests.exit ω).bounds.2
  rw [P.time ω] at a
  have rp := radius_pos marked
  rw [← log_le_log_iff (by positivity) (radius_pos next),log_div rp.ne' (by norm_num)]
  linarith only [a,lp,pow_le_pow_left₀ (mesh_pos fine.pos).le fine.tiny 2]

def smallerBounds (N δ l u : ℝ) (Q : Quad) : Prop :=
  ∀ R : Quad, MarkedQuad R → N ≤ radius R.sites → R.sites.ncard < Q.sites.ncard → Between δ l u R

def inRange (cap : ℝ → Prop) (N δ l u : ℝ) (Q : Quad) : Prop :=
  ∀ R : Quad, MarkedQuad R → N ≤ radius R.sites → cap (radius R.sites) →
    R.sites.ncard < Q.sites.ncard → Between δ l u R

theorem limited_step (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → δ ≤ q → δ ≤ 1 →
    ∀ᶠ R : ℝ in atTop, ∀ cap : ℝ → Prop,
      (∀ r ≤ R, cap r) → ∀ Q : Quad, radius Q.sites = R → MarkedQuad Q →
      maximal Q.offsets → separated q Q → ∀ {N l u : ℝ}, 2*N ≤ R → 0 ≤ l → 0 ≤ u →
      inRange cap N δ l u Q → Between δ l u Q := by
  obtain ⟨q,qp,window⟩ := accuracy_window charts cardy
  obtain ⟨D⟩ := Calibration.exists_calibration (by norm_num : (3072:ℝ) ≤ 3072)
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  filter_upwards [window,ready_window qp dp dq d1 D,eventually_gt_atTop (1:ℝ)]
    with R acc ready r1
  intro cap lim Q eq marked m wide N l u big lp up prev
  subst R
  have h := acc Q.sites rfl
  have space (i : Fin 3) : 32*mesh (radius Q.sites ^ (-q)) ≤ distEnd (Q.offsets i) := by
    have low := wide.tip i
    rw [one_div,inv_inv] at low
    linarith only [low,h.fine.thin,h.fine.pos]
  obtain ⟨S,⟨P⟩,final⟩ := physical_scan marked r1 h space
  have below (ω : Config) : cap (radius (S.final ω).sites) := by
    have e := (P.moves ω 0).elapsed
    rw [P.time ω] at e
    exact lim _ ((log_le_log_iff (radius_pos (final ω)) (radius_pos marked)).mp (sub_nonneg.mp e))
  exact P.descend (ready Q rfl) m wide lp up fun ω =>
    prev _ (final ω) ((show N ≤ radius Q.sites / 2 by linarith only [big]).trans
      (child_radius P h.fine marked ω (final ω))) (below ω)
      (ncard_lt_ncard (P.smaller ω) Q.domain.1)

theorem wide_step (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → δ ≤ q → δ ≤ 1 →
    ∀ᶠ R : ℝ in atTop, ∀ Q : Quad, radius Q.sites = R → MarkedQuad Q →
      maximal Q.offsets → separated q Q → ∀ {N l u : ℝ}, 2*N ≤ R → 0 ≤ l → 0 ≤ u →
      smallerBounds N δ l u Q → Between δ l u Q := by
  obtain ⟨q,qp,step⟩ := limited_step charts cardy
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  filter_upwards [step δ dp dq d1] with R ok
  intro Q eq marked m wide N l u big lp up prev
  exact ok (fun _ => True) (fun _ _ => trivial) Q eq marked m wide big lp up
    (fun T t large _ lt => prev T t large lt)

theorem limited_induction (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → δ ≤ q → δ ≤ 1 →
    ∀ᶠ N : ℝ in atTop, ∀ cap : ℝ → Prop, (∀ a b, a ≤ b → cap b → cap a) →
      ∀ l u : ℝ, 0 ≤ l → 0 ≤ u →
      (∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites < 2*N →
        Between δ l u Q) →
      (∀ Q : Quad, MarkedQuad Q → 2*N ≤ radius Q.sites → cap (radius Q.sites) → maximal Q.offsets →
        ¬separated q Q → inRange cap N δ l u Q → Between δ l u Q) →
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → cap (radius Q.sites) → Between δ l u Q := by
  obtain ⟨q,qp,step⟩ := limited_step charts cardy
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  obtain ⟨M,ok⟩ := eventually_atTop.mp (step δ dp dq d1)
  filter_upwards [eventually_ge_atTop M] with N mn
  intro cap downward l u lp up small narrow Q
  induction Q using (measure (fun Q : Quad => Q.sites.ncard)).wf.induction with
  | h Q ih =>
    intro marked big upper
    obtain ⟨R,m,s,b⟩ := choose_tip marked
    apply s.apply
    rw [s.radius_eq] at big upper
    rcases lt_or_ge (radius R.sites) (2*N) with low|high
    · exact small R m big low
    have prev : inRange cap N δ l u R := fun T t large c lt =>
      ih T (by change T.sites.ncard < Q.sites.ncard; rw [s.number]; exact lt) t large c
    by_cases sep : separated q R
    · exact ok _ (mn.trans big) cap (fun _ le => downward _ _ le upper)
        R rfl m b sep high lp up prev
    exact narrow R m high upper b sep prev

theorem capped_induction (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → δ ≤ q → δ ≤ 1 →
    ∀ᶠ N : ℝ in atTop, ∀ C l u : ℝ, 0 ≤ l → 0 ≤ u →
      (∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites < 2*N →
        Between δ l u Q) →
      (∀ Q : Quad, MarkedQuad Q → 2*N ≤ radius Q.sites → radius Q.sites ≤ C → maximal Q.offsets →
        ¬separated q Q → inRange (· ≤ C) N δ l u Q → Between δ l u Q) →
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites ≤ C → Between δ l u Q := by
  obtain ⟨q,qp,step⟩ := limited_induction charts cardy
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  filter_upwards [step δ dp dq d1] with N ok
  exact fun C => ok (· ≤ C) (fun _ _ lt le => lt.trans le)

theorem marked_induction (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → δ ≤ q → δ ≤ 1 →
    ∀ᶠ N : ℝ in atTop, ∀ l u : ℝ, 0 ≤ l → 0 ≤ u →
      (∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites < 2*N →
        Between δ l u Q) →
      (∀ Q : Quad, MarkedQuad Q → 2*N ≤ radius Q.sites → maximal Q.offsets →
        ¬separated q Q → smallerBounds N δ l u Q → Between δ l u Q) →
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → Between δ l u Q := by
  obtain ⟨q,qp,step⟩ := limited_induction charts cardy
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  filter_upwards [step δ dp dq d1] with N ok
  intro l u lp up small narrow Q m big
  refine ok (fun _ => True) (fun _ _ _ _ => trivial) l u lp up small ?_ Q m big trivial
  intro R r large _ mx sep prev
  exact narrow R r large mx sep (fun T t h lt => prev T t h trivial lt)

#print axioms capped_induction
#print axioms wide_step
#print axioms marked_induction
end KiwiLean.R404.Triangular.PivotalAngle
