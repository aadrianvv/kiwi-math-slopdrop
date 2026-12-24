import KiwiLean.R404.Dec24OpenStripWindow
/-! One common window on both colours and all near-critical paths with a
bounded normalized bias.  No finite list of paths and no auxiliary clock. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
def SmallBias (Λ:ℝ) (p:ℝ→Bias):Prop :=
  ∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2|≤Λ*R^(-(3/4:ℝ))

theorem smallBias_near {Λ:ℝ}{p:ℝ→Bias}(H:SmallBias Λ p){η:ℝ}(pos:0<η) :
    ∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2|<η := by
  have limit:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  filter_upwards [H,limit.eventually_lt_const pos] with R lo hi
  exact lo.trans_lt hi

theorem published_window {ε q g η Λ c:ℝ} (P:PublishedStrips ε q g η)
    (lp:0<Λ)(sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) c) :
    ∃ d:ℝ,0<d ∧ ∀ p:ℝ→Bias,SmallBias Λ p →
       ∀ᶠ R:ℝ in atTop,embeddedWindow (p R) (nolinLength ε) (d*R) := by
  obtain ⟨d,dpos,each⟩:=characteristic_uniform (L:=nolinLength ε) sharp lp P.positive_g
  refine ⟨d,dpos,?_⟩
  intro p h
  apply each p h
  filter_upwards [smallBias_near h P.near] with R tiny ne
  exact P.product _ ne tiny

theorem common_strip_windows {ε q g η Λ c:ℝ} (P:PublishedStrips ε q g η)
    (lp:0<Λ)(sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) c) :
    ∃ d:ℝ,0<d ∧ ∀ p:ℝ→Bias,SmallBias Λ p →
      ∀ᶠ R:ℝ in atTop,1≤⌊d*R⌋₊ ∧
        StripWindow (p R) q ⌊d*R⌋₊ ∧ StripWindow (unitInterval.symm (p R)) q ⌊d*R⌋₊ := by
  obtain ⟨d,hd,each⟩:=published_window P lp sharp
  refine ⟨d/2,half_pos hd,?_⟩
  intro p hp
  have raw (b:Bool):∀ᶠ R:ℝ in atTop,∀ n:ℕ,3≤n→(n:ℝ)≤d*R →
         q≤(siteLaw (if b then p R else unitInterval.symm (p R))).real (relaxedHorizontal (-1) (-1) (803*n) n) := by
    filter_upwards [each p hp] with R h n nn nr
    exact P.rsw _ b n nn (h.imp id (fun hh=>nr.trans hh))
  have window (b:Bool):∀ᶠ R:ℝ in atTop,∀ n:ℕ,1≤n→(n:ℝ)≤(d/2)*R →
         q≤(siteLaw (if b then p R else unitInterval.symm (p R))).real (horizontalRect 0 0 (803*n) n) :=
    strips_open (p:=fun R=>if b then p R else unitInterval.symm (p R)) hd (raw b)
  filter_upwards [window true,window false,eventually_ge_atTop (2/d)] with R W V large
  have lo:1≤d/2*R:=by have h:=(div_le_iff₀ hd).mp large;linarith only [h]
  have hi:(⌊d/2*R⌋₊:ℝ)≤d/2*R := Nat.floor_le (zero_le_one.trans lo)
  exact ⟨(Nat.le_floor_iff (zero_le_one.trans lo)).mpr (by simpa using lo),
    ⟨P.positive_q,fun n h h'=>W n h ((Nat.cast_le.mpr h').trans hi)⟩,
    ⟨P.positive_q,fun n h h'=>V n h ((Nat.cast_le.mpr h').trans hi)⟩⟩
#print axioms common_strip_windows
end KiwiLean.R404.Triangular.OrdinaryArms
