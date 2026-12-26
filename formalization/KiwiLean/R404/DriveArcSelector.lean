import KiwiLean.R404.DriveVariableTest
import KiwiLean.R404.DriveSubsequence
import KiwiLean.R404.DriveArcSignal
import KiwiLean.R404.DriveNormalSamples

/-! Two physical regions read from a common approximate signal and
a common intermediate time must agree on each fixed kernel test, to
arbitrary precision. The selector below uses no information about how
the target time was chosen. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)
    {E : ℕ → Set Config} (samples : RegularSamples P E)
    (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    {L : ℝ} (lp : 0 ≤ L)
    {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) {h : ℝ} (hp : 0 < h)
include samples tiny lp g hp

theorem consistent :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ n ≥ N, ∀ m ≥ N, ∀ ω ∉ E n, ∀ ν ∉ E m, ∀ t a Z W j k,
        Fit (P n) ω L δ t a Z j → Fit (P m) ν L δ t a W k → |H n Z-H m W| ≤ h := by
  by_contra! no
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have small : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose i hi j hj ω hw ν _ t a Z W u v first second gap using
    fun n => no n (d n) (by unfold d;positivity)
  have li := tendsto_atTop_mono hi tendsto_id
  have lj := tendsto_atTop_mono hj tendsto_id
  have bound (n) : t n ∈ Icc 0 L :=
    ⟨((P (i n)).clock_zero (ω n)).symm.trans_le
      (((P (i n)).clock_mono (ω n) (Nat.zero_le _)).trans (first n).span.1),(first n).bound⟩
  obtain ⟨s,_,l,inc,lim⟩ := isCompact_Icc.tendsto_subseq bound
  have large := inc.tendsto_atTop
  obtain ⟨k,f,high,cf,path⟩ := (samples.calm (i ∘ l) (li.comp large)
    (ω ∘ l) (fun n => hw _) L).extract lp
  let q := l ∘ k
  have big : Tendsto q atTop atTop := large.comp high
  have target : Tendsto (t ∘ q) atTop (𝓝 s) := lim.comp high
  have tracks := follow (fun n => P (i (q n))) (ω ∘ q) (u ∘ q) (Z ∘ q)
    (δ:=d ∘ q) (t:=t ∘ q) (a:=a ∘ q) (fun n => first (q n))
    (small.comp big) (tiny.comp (li.comp big)) cf path
  have one := fit_kernel (fun n => P (i (q n))) (ω ∘ q) (u ∘ q) (Z ∘ q)
    (δ:=d ∘ q) (t:=t ∘ q) (a:=a ∘ q) (fun n => first (q n))
    (small.comp big) (tiny.comp (li.comp big)) cf target tracks
  have two := fit_kernel (fun n => P (j (q n))) (ν ∘ q) (v ∘ q) (W ∘ q)
    (δ:=d ∘ q) (t:=t ∘ q) (a:=a ∘ q) (fun n => second (q n))
    (small.comp big) (tiny.comp (lj.comp big)) cf target tracks
  have a₁ := g.kernel _ (li.comp big) _ _ one
  have a₂ := g.kernel _ (lj.comp big) _ _ two
  have fail := ge_of_tendsto' (a₁.sub a₂).abs (fun n => (gap (q n)).le)
  rw [sub_self,abs_zero] at fail
  exact hp.not_ge fail

theorem select :
    ∃ (N : ℕ) (δ : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ), 0 < δ ∧
      (∀ t a, F t a ∈ Icc (0:ℝ) 1) ∧ ∀ n ≥ N, ∀ ω ∉ E n,
      ∀ t a Z j, Fit (P n) ω L δ t a Z j → |F t a-H n Z| ≤ h := by
  obtain ⟨N,δ,dp,cmp⟩ := consistent P samples tiny lp g hp
  have pick (t a) : ∃ v ∈ Icc (0:ℝ) 1, ∀ n ≥ N, ∀ ω ∉ E n,
      ∀ Z j, Fit (P n) ω L δ t a Z j → |v-H n Z| ≤ h := by
    by_cases found : ∃ n ≥ N, ∃ ω ∉ E n, ∃ Z j, Fit (P n) ω L δ t a Z j
    · obtain ⟨n,hn,ω,out,Z,j,fit⟩ := found
      exact ⟨H n Z,g.unit _ _,fun m hm ν good W k => cmp n hn m hm ω out ν good t a Z W j k fit⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun n hn ω out Z j fit =>
      (found ⟨n,hn,ω,out,Z,j,fit⟩).elim⟩
  choose F range ok using pick
  exact ⟨N,δ,F,dp,range,fun n hn ω out t a => ok t a n hn ω out⟩

#print axioms select

end Shadow

end
end KiwiLean.R404.Triangular.Drive
