import KiwiLean.R404.DriveArcLaw

/-! Universality for the physical component with one wired arc.
The limit of the means depends solely on the limiting angular
width and the limiting test. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

private structure Sample where
  sites : Set Site
  dom : Domain sites
  chart : Pointed sites
  mark : Mark chart
  test : Set ℂ → ℝ

namespace Sample

private def value (x : Sample) := mean x.mark x.test

private structure Good (w : ℝ) (G : Set ℂ → ℝ) (x : ℕ → Sample) : Prop where
  big : Tendsto (fun n => radius (x n).sites) atTop atTop
  size : Tendsto (fun n => (x n).mark.width) atTop (𝓝 w)
  read : VariableTest (fun n => (x n).test) G

private def weave (x y : ℕ → Sample) (n : ℕ) :=
  if n % 2 = 0 then x (n/2) else y (n/2)

private theorem half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  omega

private theorem combine {x y : ℕ → Sample} {α : Type} {l : Filter α}
    (i : ℕ → ℕ) (f : ℕ → Sample → α)
    (a : Tendsto (fun n => f n (x (i n/2))) atTop l)
    (b : Tendsto (fun n => f n (y (i n/2))) atTop l) :
    Tendsto (fun n => f n (weave x y (i n))) atTop l := by
  intro s hs
  change ∀ᶠ n in atTop, f n (weave x y (i n)) ∈ s
  filter_upwards [a hs,b hs] with n u v
  unfold weave
  split
  · exact u
  exact v

variable {w : ℝ} {G : Set ℂ → ℝ} {x y : ℕ → Sample}

private theorem mix (a : Good w G x) (b : Good w G y) : Good w G (weave x y) := by
  refine ⟨combine (x:=x) (y:=y) id (fun _ z => radius z.sites)
    (a.big.comp half) (b.big.comp half),
    combine (x:=x) (y:=y) id (fun _ z => z.mark.width) (a.size.comp half) (b.size.comp half),
    ?_,?_⟩
  · intro n D
    unfold weave
    split
    · exact a.read.unit _ _
    exact b.read.unit _ _
  intro i hi A D kernel
  exact combine (x:=x) (y:=y) i (fun n z => z.test (A n))
    (a.read.kernel _ (half.comp hi) _ _ kernel) (b.read.kernel _ (half.comp hi) _ _ kernel)

private theorem limit (a : Good w G x) : ∃ L, Tendsto (value ∘ x) atTop (𝓝 L) :=
  law (U:=fun n => (x n).sites) (D:=fun n => (x n).chart)
    (fun n => (x n).dom) a.big (fun n => (x n).mark) a.size a.read

private theorem unique_value (w : ℝ) (G : Set ℂ → ℝ) :
    ∃ L, ∀ x, Good w G x → Tendsto (value ∘ x) atTop (𝓝 L) := by
  by_cases some : ∃ x, Good w G x
  · obtain ⟨x,a⟩ := some
    obtain ⟨L,hL⟩ := limit a
    refine ⟨L,?_⟩
    intro y b
    obtain ⟨B,hB⟩ := limit (mix a b)
    have along (j : ℕ) : Tendsto (fun n : ℕ => 2*n+j) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n+j;omega) tendsto_id
    have left : Tendsto (value ∘ x) atTop (𝓝 B) := by
      apply (hB.comp (along 0)).congr
      intro n
      simp only [Function.comp_apply,weave,add_zero]
      rw [ite_eq_left (by omega),show 2*n/2=n by omega]
    rw [← tendsto_nhds_unique left hL]
    apply (hB.comp (along 1)).congr
    intro n
    simp only [Function.comp_apply,weave]
    rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]
  exact ⟨0,fun x a => (some ⟨x,a⟩).elim⟩

end Sample

theorem universal (w : ℝ) (G : Set ℂ → ℝ) :
    ∃ L : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ M : ∀ n, Mark (D n), Tendsto (fun n => (M n).width) atTop (𝓝 w) →
      ∀ H, VariableTest H G → Tendsto (fun n => mean (M n) (H n)) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := Sample.unique_value w G
  exact ⟨L,fun U dom big D M size H g => hL
    (fun n => ⟨U n,dom n,D n,M n,H n⟩) ⟨big,size,g⟩⟩

#print axioms universal

end Shadow

end
end KiwiLean.R404.Triangular.Drive
