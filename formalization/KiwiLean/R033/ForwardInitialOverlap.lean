import KiwiLean.R033.ForwardReplace
import KiwiLean.R033.ForwardPhysicalBox
import KiwiLean.R033.ForwardGoodSuffix
import KiwiLean.R033.ForwardLikelyShave
import KiwiLean.R033.InitialOverlap

/-! A common component of all typical initial resampling sections.
For each prefix length, both comparison events use the fixed left
barrier only. All dependence on the terminal horizon is absorbed in
the suffix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem forward_initial_overlap (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    InitialOverlap F W d L η := by
  intro ε ep
  obtain ⟨D,δ,dp,pos,likely⟩ := forward_likely_shave F W ind noise lp η ep
  obtain ⟨J,jp,margin⟩ := reverse_shave_width dp.le pos
  obtain ⟨r,rp,pack⟩ := forward_physical_box F W ind noise jp dp.le
  let c := min r (1/2:ℝ)
  refine ⟨c,⟨by unfold c; positivity,(min_le_right ..).trans_lt (by norm_num)⟩,?_⟩
  intro k kp
  let f := fun t => L * exp (-η * (t-log 2))
  have cf : Continuous f := by unfold f; fun_prop
  have fp (t) : 0 ≤ f t := mul_nonneg lp (exp_pos _).le
  obtain ⟨E,V,me,_,vp,price,fit⟩ := pack kp f cf fp
  refine ⟨E,W.real V,me,vp,(mul_le_mul_of_nonneg_right (min_le_left ..) vp.le).trans price,?_⟩
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  have late := tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2:ℝ)
    (tendsto_natCast_atTop_atTop.comp grow))
  filter_upwards [grow.eventually_ge_atTop 2,grow.eventually_ge_atTop (firstDyadSite k),
    late.eventually_ge_atTop (2*cutClock k - log 2)] with n hn size bound
  let h := terminalCut (d n)
  let s := cutClock k
  let a := log ((h:ℝ)+2)
  let g := forwardBarrier h L η
  change 2*s-log 2 ≤ a at bound
  have lo : log 2 ≤ s := by
    unfold s
    rw [cutClock_embedding]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
  have hi : s ≤ a := by linarith only [lo,bound]
  have agree : EqOn f g (Icc (log 2) s) := by
    intro t ht
    unfold f g forwardBarrier
    rw [min_eq_left (show t - log 2 ≤ a-t by linarith only [bound,ht.2])]
  obtain ⟨U,mu,cost,test⟩ := likely hn k
  refine ⟨U,mu,cost,?_⟩
  intro z hz B
  obtain ⟨small,shave⟩ := test z hz
  let e := fun (sg : Bool) (i : ℕ) => cutSign sg (z i).1
  let y := fun sg => physicalHalfRead F h (e sg) s true
  let v := fun sg => forwardAdjusted a f g (y sg)
  have good (sg) : goodSuffix (log 2) s J D (1/2) f (v sg) := by
    obtain ⟨eq,low,high⟩ := physical_split_clock F h (e sg) s
    refine forward_suffix_of_shave dp.le jp margin lo hi f g
      (physicalHalfRead F h (e sg) s false) (y sg) fp agree ?_ ?_ ?_
    · exact fun t ht => (low t ht).trans (mul_le_mul_of_nonneg_right (small sg) (exp_pos _).le)
    · exact fun t ht => (high t ht).trans (mul_le_mul_of_nonneg_right (small sg) (exp_pos _).le)
    intro t ht
    unfold y
    rw [eq]
    exact shave sg t ht
  obtain ⟨lower,upper⟩ := fit v good
  have read (x) : x ∈ B ↔ ∀ sg, ∀ t ∈ escapeWindow h,
      wallRead F (firstDyadSite k) sg x t + v sg t ≤ f t := by
    change initialReplace k z x ∈ physicalSignedEvent F h (escapeWindow h) g g ↔ _
    rw [physicalSignedEvent_read]
    apply forall_congr' fun sg => forall_congr' fun t => forall_congr' fun ht => ?_
    rw [initialReplace_read F (h:=h) size]
    change wallRead F (firstDyadSite k) sg x t + y sg t ≤ g t ↔ _
    unfold v forwardAdjusted
    rw [ite_eq_left ht.2]
    constructor <;> intro H <;> linarith only [H]
  constructor
  · intro x hx
    exact (read x).mpr fun sg t ht => lower hx sg t ht.1
  refine measureReal_mono (fun x hx => upper ?_)
  intro sg t ht
  exact (read x).mp hx sg t ⟨ht.1,ht.2.trans hi⟩

#print axioms forward_initial_overlap
end KiwiLean.R033
