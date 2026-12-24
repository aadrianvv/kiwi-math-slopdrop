import KiwiLean.S0005.CutTrial
import KiwiLean.S0005.CutLimsup

/-! S0005. Compactness in the candidate time gives one simultaneous
success at all scales along a continuous path. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open Filter

def coord (s : ℝ) (p : Curve) := p s

theorem tube_closed (x y r : ℝ) : IsClosed (tube x y r) := by
  simp only [tube,ofPred_forall,ofPred_and]
  apply isClosed_iInter
  intro i
  apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

theorem pass_closed (a : ℝ) : IsClosed (pass a) := by
  simp only [pass,along,across,ofPred_and,ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply _))
  · exact isClosed_iInter (fun t => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply _))))
  · refine isClosed_iInter fun n => ?_
    apply isClosed_le <;> fun_prop

theorem block_closed {A : Set Curve} (a b : ℝ) (h : IsClosed A) : IsClosed (block a b A) := by
  refine h.preimage (continuous_pi fun r => ?_)
  exact continuous_const.mul ((continuous_apply _).sub (continuous_apply _))

theorem strategy_closed (ε r x y : ℝ) : IsClosed (strategy ε r x y) :=
  (block_closed _ _ (pass_closed _)).inter
    ((block_closed _ _ (tube_closed _ _ _)).inter
    ((block_closed _ _ (tube_closed _ _ _)).inter
    ((block_closed _ _ (tube_closed _ _ _)).inter
      (block_closed _ _ (pass_closed _)))))

private theorem front_cont {p : ℝ → ℂ} (hp : Continuous p) {a b : central → ℝ}
    (ca : Continuous a) (cb : Continuous b) (h : ∀ t, a t < b t) :
    Continuous (fun t => front coord (a t) (b t) p) := by
  refine continuous_pi fun r => ?_
  have n (t : central) : (Real.sqrt (b t - a t):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (h t))).ne'
  simp only [front,history,segment,coord]
  exact ((Complex.continuous_ofReal.comp (cb.sub ca).sqrt).inv₀ n).mul
    ((hp.comp (ca.add ((cb.sub ca).mul continuous_const))).sub (hp.comp ca))

private theorem back_cont {p : ℝ → ℂ} (hp : Continuous p) {a b : central → ℝ}
    (ca : Continuous a) (cb : Continuous b) (h : ∀ t, a t < b t) :
    Continuous (fun t => back coord (a t) (b t) p) := by
  have H (r : ℝ) : Continuous (fun t => segment coord (a t) (b t) r p) := by
    have n (t : central) : (Real.sqrt (b t - a t):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (h t))).ne'
    exact ((Complex.continuous_ofReal.comp (cb.sub ca).sqrt).inv₀ n).mul
      ((hp.comp (ca.add ((cb.sub ca).mul continuous_const))).sub (hp.comp ca))
  exact continuous_pi fun _ => (H 1).sub (H _)

namespace Plan
variable (P : Plan)
variable {p : ℝ → ℂ}

private theorem layer_closed (hp : Continuous p) (i : ℕ) :
    IsClosed {t : central | p ∈ P.layer coord t (P.R (i+1)) (P.R i)} := by
  have r := P.R_lt i
  have l := back_cont hp (a:=fun t => (t:ℝ)-P.R i) (b:=fun t => (t:ℝ)-P.R (i+1))
    (by fun_prop) (by fun_prop) (by intro; linarith)
  have f := front_cont hp (a:=fun t => (t:ℝ)+P.R (i+1)) (b:=fun t => (t:ℝ)+P.R i)
    (by fun_prop) (by fun_prop) (by intro; linarith)
  simp only [layer,mem_iUnion,ofPred_exists]
  exact isClosed_iUnion_of_finite (fun j => ((strategy_closed _ _ 0 0).preimage l).inter
    ((strategy_closed _ _ 5 10).preimage f))

private theorem trial_closed (hp : Continuous p) (n : ℕ) :
    IsClosed {t : central | p ∈ P.trial coord t n} := by
  have f := front_cont hp (a:=fun _ => 0) (b:=fun t => (t:ℝ)-P.R 0)
    continuous_const (by fun_prop) (by intro t; linarith [P.R_zero,t.2.1])
  have g := front_cont hp (a:=fun t => (t:ℝ)+P.R 0) (b:=fun _ => 3/4)
    (by fun_prop) continuous_const (by intro t; linarith [P.R_zero,t.2.2])
  simp only [trial,pile,mem_inter_iff,mem_iInter,ofPred_and,ofPred_forall]
  exact ((IsClosed.preimage f (tube_closed 0 0 (1/10))).inter
    (IsClosed.preimage g (tube_closed 0 0 (1/10)))).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => P.layer_closed hp i)

def frequent (W : ℝ → Ω → ℂ) := limsup (P.tries W) atTop

theorem compact (hp : Continuous p) (h : p ∈ P.frequent coord) :
    ∃ t ∈ central, ∀ n : ℕ, p ∈ P.trial coord t n := by
  let T (n : ℕ) := {t : central | p ∈ P.trial coord t n}
  have m : Antitone T := fun _ _ hle _ hw =>
    ⟨hw.1,P.pile_mono coord _ le_rfl hle hw.2⟩
  have hT : ∀ n, (T n).Nonempty := by
    intro n
    rw [frequent,limsup_eq_iInf_iSup_of_nat] at h
    obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp (mem_iInter.mp h n)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact ⟨⟨_,P.center_mem j⟩,m hi hj⟩
  let : CompactSpace central := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun _ => m (Nat.le_succ _)) hT (P.trial_closed hp 0).isCompact (P.trial_closed hp)
  exact ⟨t,t.2,fun n => mem_iInter.mp ht n⟩

end Plan
#print axioms Plan.compact
end KiwiLean.S0005.Cut
