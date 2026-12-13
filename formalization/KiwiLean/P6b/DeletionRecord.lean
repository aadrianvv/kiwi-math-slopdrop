import Mathlib

/-! A least-order record argument for relative asymptotics. This replaces
both limsup cases by one finite choice and does not enumerate the class.
The score in the application is log(volume / normalization). -/
namespace KiwiLean.P6b
open Filter
open scoped Topology
noncomputable section

variable {X : Type*} (n : X → ℕ) (p S : X → ℝ) (q ρ : ℝ)

/-- Only an upper exponential rate, on a fixed closed neighborhood. -/
def LocalSublinear : Prop :=
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ x, M ≤ n x → |p x - q| ≤ ρ →
    S x ≤ a * (n x : ℝ)

/-- A bad sequence with any fixed positive margin suffices. -/
def BadMargin (c : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ M : ℕ, ∃ w, M ≤ n w ∧ |p w - q| ≤ d ∧ c ≤ S w

/-- At a selected record, deleting one or two points cannot increase the
score by more than ε, provided the density moves by at most K / n.
The conclusion uses the smaller order for the latter test. -/
def DeletionBound (x : X) (K ε : ℝ) : Prop :=
  ∀ y, n y < n x → n x ≤ n y + 2 → (n y : ℝ) * |p y - p x| ≤ K →
    S y ≤ S x + ε

theorem deletion_record (hρ : 0 < ρ) (hu : LocalSublinear n p S q ρ)
    {c K ε : ℝ} (hc : 0 < c) (hb : BadMargin n p S q c)
    (hK : 0 ≤ K) (hε : 0 < ε) (J : ℕ) :
    ∃ x, J ≤ n x ∧ |p x - q| ≤ ε ∧ c ≤ S x ∧ DeletionBound n p S x K ε := by
  classical
  let d := min (ρ/4) (min 1 (ε/2))
  have hd : 0 < d := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hdρ : d ≤ ρ/4 := min_le_left _ _
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  let t := ε / (2+K)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨M,hM⟩ := hu (t*d) (mul_pos ht hd)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*K/ρ)
  let N := max J (max M (L+1))
  obtain ⟨w,hnw,hpw,hsw⟩ := hb d hd (2*N+4)
  let cost (x : X) : ℝ := (n w : ℝ) - n x + n x * |p x - p w|
  let P (m : ℕ) := ∃ x : X, n x = m ∧ N ≤ n x ∧ n x ≤ n w ∧
    |p x - q| ≤ ρ ∧ c + t * cost x ≤ S x
  have hw : ∃ m, P m := by
    refine ⟨n w,w,rfl,by omega,le_rfl,by linarith only [hpw,hdρ,hρ],?_⟩
    simpa [cost] using hsw
  obtain ⟨x,hx,hnx,hxw,hpx,hsx⟩ := Nat.find_spec hw
  have hnx₀ : (0:ℝ) < n x := by exact_mod_cast (show 0 < n x by unfold N at hnx; omega)
  have hxw' : (n x:ℝ) ≤ n w := by exact_mod_cast hxw
  have hcost : 0 ≤ cost x := add_nonneg (sub_nonneg.mpr hxw')
    (mul_nonneg hnx₀.le (abs_nonneg _))
  have hcost' : cost x ≤ d * n x := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hsx,hc,hM x (by unfold N at hnx; omega) hpx]
  have hclose : |p x - p w| ≤ d := by
    apply le_of_mul_le_mul_left _ hnx₀
    unfold cost at hcost'
    linarith only [hxw',hcost']
  have hnear : |p x - q| ≤ 2*d := by
    linarith only [abs_sub_le (p x) (p w) q,hclose,hpw]
  have hlarge : n w ≤ 2*n x := by
    have H : (n w:ℝ) ≤ 2*n x := by
      unfold cost at hcost'
      linarith only [hcost',mul_le_mul_of_nonneg_right hd₁ hnx₀.le,
        mul_nonneg hnx₀.le (abs_nonneg (p x - p w))]
    exact_mod_cast H
  refine ⟨x,by unfold N at hnx; omega,by linarith only [hnear,hdε],
    by linarith only [hsx,mul_nonneg ht.le hcost],?_⟩
  intro y hy hy' hyK
  have hny : N ≤ n y := by omega
  have hny₀ : (0:ℝ) < n y := by exact_mod_cast (show 0 < n y by unfold N at hny; omega)
  have hstep : |p y - p x| ≤ ρ/2 := by
    have hL' : (L:ℝ) ≤ n y := by exact_mod_cast (show L ≤ n y by unfold N at hny; omega)
    apply le_of_mul_le_mul_left _ hny₀
    linarith only [hyK,(div_lt_iff₀ hρ).mp hL,mul_le_mul_of_nonneg_right hL' hρ.le]
  have hpy : |p y - q| ≤ ρ := by
    linarith only [abs_sub_le (p y) (p x) q,hstep,hnear,hdρ]
  have hsy : S y < c + t * cost y := by
    by_contra! h
    exact Nat.find_min hw (hy.trans_eq hx) ⟨y,rfl,hny,hy.le.trans hxw,hpy,h⟩
  have hdiff : cost y ≤ cost x + (2+K) := by
    have h₁ : (n x:ℝ) ≤ (n y:ℝ) + 2 := by exact_mod_cast hy'
    have h₂ : (n y:ℝ) ≤ n x := by exact_mod_cast hy.le
    unfold cost
    linarith only [h₁,hyK,mul_le_mul_of_nonneg_right h₂ (abs_nonneg (p x - p w)),
      mul_le_mul_of_nonneg_left (abs_sub_le (p y) (p x) (p w)) hny₀.le]
  have htε : t * (2+K) = ε := div_mul_cancel₀ _ (by positivity : 2+K ≠ 0)
  linarith only [hsy,hsx,mul_le_mul_of_nonneg_left hdiff ht.le,htε]

/-- The input need only violate the desired bound frequently. Neither a
finite limsup nor a diverging original sequence is assumed. -/
theorem badMargin_of_frequent {c : ℝ} (g : ℕ → X)
    (hn : Tendsto (fun j ↦ n (g j)) atTop atTop)
    (hp : Tendsto (fun j ↦ p (g j)) atTop (𝓝 q))
    (hbad : ∃ᶠ j in atTop, c ≤ S (g j)) :
    BadMargin n p S q c := by
  intro d hd M
  by_contra h
  apply hbad
  filter_upwards [hn.eventually (eventually_ge_atTop M),
    Metric.tendsto_nhds.mp hp d hd] with j hj hj'
  rw [Real.dist_eq] at hj'
  exact fun hs ↦ h ⟨g j,hj,hj'.le,hs⟩

/-- A new sequence of records, not necessarily a subsequence of the
starting witnesses. The error in every deletion tends uniformly to zero. -/
theorem deletion_records (hρ : 0 < ρ) (hu : LocalSublinear n p S q ρ)
    {c K : ℝ} (hc : 0 < c) (hb : BadMargin n p S q c) (hK : 0 ≤ K) :
    ∃ f : ℕ → X, Tendsto (fun j ↦ n (f j)) atTop atTop ∧
      Tendsto (fun j ↦ p (f j)) atTop (𝓝 q) ∧
      Tendsto (fun j ↦ S (f j) / n (f j)) atTop (𝓝 0) ∧
      (∀ j, c ≤ S (f j)) ∧
      ∀ j, DeletionBound n p S (f j) K (1 / ((j:ℝ)+1)) := by
  choose f hsize hdens hscore hdel using
    (fun j : ℕ ↦ deletion_record n p S q ρ hρ hu hc hb hK
      (by positivity : 0 < 1 / ((j:ℝ)+1)) j)
  have hn : Tendsto (fun j ↦ n (f j)) atTop atTop := by
    refine tendsto_atTop.2 (fun M ↦ ?_)
    filter_upwards [eventually_ge_atTop M] with j hj
    exact hj.trans (hsize j)
  have hp : Tendsto (fun j ↦ p (f j)) atTop (𝓝 q) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq]
    exact (hdens j).trans_lt hj
  refine ⟨f,hn,hp,?_,hscore,hdel⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := hu (ε/2) (half_pos hε)
  filter_upwards [hn.eventually (eventually_ge_atTop M),
    hn.eventually (eventually_gt_atTop 0),Metric.tendsto_nhds.mp hp ρ hρ] with j hj hj' hd
  rw [Real.dist_eq] at hd
  have hn' : (0:ℝ) < n (f j) := by exact_mod_cast (show 0 < n (f j) from hj')
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (hc.trans_le (hscore j)) hn')]
  exact ((div_le_iff₀ hn').mpr (hM (f j) hj hd.le)).trans_lt (half_lt_self hε)

#print axioms deletion_record
#print axioms deletion_records
end
end KiwiLean.P6b
