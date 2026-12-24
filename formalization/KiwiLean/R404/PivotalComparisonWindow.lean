import KiwiLean.R404.PivotalSeed

/-! # Pivotal bounds beyond the initial window

The lower barrier is now unconditional given the physical charts
and the two Cardy tests. The upper bound on a finite range needs
only a price bound at an angular collision on that same range. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem separated_mono {q r : ℝ} (le : q ≤ r) {Q : Quad} (one : 1 ≤ radius Q.sites)
    (wide : separated q Q) : separated r Q := by
  have cmp : 1/(radius Q.sites ^ (-r))⁻¹ ≤ 1/(radius Q.sites ^ (-q))⁻¹ := by
    simp only [one_div,inv_inv]
    exact rpow_le_rpow_of_exponent_le one (neg_le_neg le)
  exact ⟨fun _ => cmp.trans (wide.tip _),cmp.trans wide.first,cmp.trans wide.last,cmp.trans wide.outer⟩

def narrow_price (N C q δ u : ℝ) : Prop :=
  ∀ Q : Quad, MarkedQuad Q → 2*N ≤ radius Q.sites → radius Q.sites ≤ C →
    maximal Q.offsets → ¬separated q Q → price Q ≤ u * radius Q.sites ^ (-(5/4+δ))

structure Estimates (N q δ : ℝ) : Prop where
  start : Start N q δ
  lower : ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → seed N q * barrier δ (-1) Q ≤ price Q
  upper : ∀ C u : ℝ, (2*N)^(5/4+δ) ≤ u → narrow_price N C q δ u →
    ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites ≤ C →
      price Q ≤ u * barrier δ 1 Q

theorem estimates (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ δ : ℝ, 0 < δ → 3*δ < q → δ ≤ 1 →
      ∀ᶠ N : ℝ in atTop, Estimates N q δ := by
  obtain ⟨r,rp,step⟩ := capped_induction charts cardy
  let q := min r (holder/2)
  have qp : 0 < q := lt_min rp (half_pos holder_pos)
  have qr : q ≤ r := min_le_left _ _
  have qh : q < holder := (min_le_right _ _).trans_lt (half_lt_self holder_pos)
  refine ⟨q,qp,?_⟩
  intro δ dp dq d1
  filter_upwards [eventually_start dp dq qh,step δ dp (by linarith only [dp,dq,qr]) d1]
    with N start ind
  have np := zero_lt_one.trans_le start.one
  have apply (C u : ℝ) (base : (2*N)^(5/4+δ) ≤ u)
      (narrow : ∀ Q : Quad, MarkedQuad Q → 2*N ≤ radius Q.sites → radius Q.sites ≤ C →
        maximal Q.offsets → ¬separated q Q → price Q ≤ u * barrier δ 1 Q) :
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites ≤ C →
        Between δ (seed N q) u Q := by
    have up := le_trans (rpow_nonneg (by positivity : 0 ≤ 2*N) _) base
    apply ind C (seed N q) u (seed_pos _ _).le up
    · intro Q marked big small
      exact ⟨start.lower_window qp marked big small.le,start.upper_trivial dp big small.le base⟩
    intro Q marked large top mx bad _
    have big : N ≤ radius Q.sites := by linarith only [np,large]
    have collision : ¬separated q Q := fun ok => bad (separated_mono qr (start.one.trans big) ok)
    exact ⟨start.lower_narrow marked big collision,narrow Q marked large top mx collision⟩
  refine ⟨start,?_,?_⟩
  · intro Q marked big
    let C := max (2*N) (radius Q.sites)
    have base := rpow_le_rpow (by positivity : 0 ≤ 2*N) (le_max_left _ (radius Q.sites))
      (show 0 ≤ 5/4+δ by positivity)
    have bounds := apply C _ base (fun _ _ large top _ _ =>
      start.upper_trivial dp (by linarith only [large,np]) top le_rfl)
    exact (bounds Q marked big (le_max_right _ _)).1
  intro C u base narrow Q marked big top
  have up := le_trans (rpow_nonneg (by positivity : 0 ≤ 2*N) _) base
  refine (apply C u base ?_ Q marked big top).2
  intro T mt large le mx bad
  exact (narrow T mt large le mx bad).trans (mul_le_mul_of_nonneg_left
    (start.floor dp (by linarith only [large,np])) up)

theorem pivotal_lower (charts : DomainCharts) (cardy : MarkedCardy)
    {m : ℝ} (mp : 0 < m) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ R : ℝ in atTop, ∀ Q : Quad, MarkedQuad Q →
      radius Q.sites = R → m ≤ mass 1 Q.offsets → l * R^(-(5/4:ℝ)) ≤ price Q := by
  obtain ⟨q,qp,good⟩ := estimates charts cardy
  let δ := min (q/4) 1
  have dp : 0 < δ := lt_min (by positivity) zero_lt_one
  have dq : 3*δ < q := by linarith only [qp,show δ ≤ q/4 from min_le_left _ _]
  obtain ⟨N,ok⟩ := (good δ dp dq (min_le_right _ _)).exists
  refine ⟨seed N q*(m/2),mul_pos (seed_pos _ _) (half_pos mp),?_⟩
  filter_upwards [eventually_ge_atTop N,
    (tendsto_rpow_neg_atTop dp).eventually_lt_const (div_pos mp (by norm_num : (0:ℝ) < 4))]
    with R large tiny
  intro Q marked eq massle
  subst R
  have d := radius_pos marked
  have g : 4*decay δ Q ≤ mass 1 Q.offsets := by
    rw [decay_eq d];linarith only [tiny,massle]
  have low := lower_interior dp (show 0 ≤ decay δ Q from (exp_pos _).le) (marked_apart marked) g
  refine le_trans ?_ (ok.lower Q marked large)
  rw [barrier,testWeight,neg_one_mul,neg_mul,← sub_eq_add_neg,decay_eq d (5/4),
    mul_assoc,mul_comm (m/2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right massle (by norm_num : (0:ℝ) ≤ 2)).trans low) (by positivity)) (seed_pos _ _).le

#print axioms estimates
#print axioms pivotal_lower
end KiwiLean.R404.Triangular.PivotalAngle
