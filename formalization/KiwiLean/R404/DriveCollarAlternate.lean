import KiwiLean.R404.DriveArcRepeat
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Alternate the colors of the successive wired exteriors. All layers
are read from one realization and have the same product limit as
the single-color construction. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

def reverseReading (g : Reading) : Reading :=
  fun n V ω => g n V (flipColors ω)

theorem Continuation.reverse (law : Continuation g L) :
    Continuation (reverseReading g) L := by
  refine ⟨?_,fun n B ω => law.unit _ _ _,law.bound,?_⟩
  · intro n V ω ν same
    exact law.read n V _ _ fun x m => congrArg Bool.not (same x m)
  intro ε ep
  obtain ⟨A,u⟩ := law.uniform _ ep
  refine ⟨A,?_⟩
  intro n late V d big
  have move := integral_map (f:=g n V) (μ:=crit) measurable_flipColors.aemeasurable
    (by rw [criticalLaw_map_flip];exact ((law.read n V).integrable d.1).aestronglyMeasurable)
  rw [criticalLaw_map_flip] at move
  unfold reverseReading
  rw [← move]
  exact u n late V d big

def alternate : ℕ → (ℕ → Charts) → (ℕ → Set ℂ → ℝ) → Reading
  | 0,_,_ => fun _ _ _ => 1
  | m+1,C,G => descend (fun _ V => Vᶜ) (layer (C 0) (G 0))
      (reverseReading (alternate m (fun i => C (i+1)) (fun i => G (i+1))))

theorem alternate_law (m : ℕ) {G : ℕ → Set ℂ → ℝ} {C : ℕ → Charts} {b : ℕ → ℝ}
    (law : ∀ i, Continuation (layer (C i) (G i)) (b i)) :
    Continuation (alternate m C G) (∏ i ∈ Finset.range m, b i) := by
  induction m generalizing C G b with
  | zero =>
    rw [alternate,Finset.range_zero,Finset.prod_empty]
    refine ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => ⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,?_⟩
    intro ε ep
    exact ⟨0,fun _ _ _ _ _ => by simpa using ep⟩
  | succ m ih =>
    rw [alternate,Finset.prod_range_succ',mul_comm]
    exact (law 0).descend
      (ih (C:=fun i => C (i+1)) (G:=fun i => G (i+1)) (b:=fun i => b (i+1))
        (fun i => law _)).reverse (fun _ _ _ => disjoint_compl_right) (layer_exterior _ _)

theorem alternate_limit {G : ℕ → Set ℂ → ℝ} (test : ∀ i, DomainTest (G i)) :
    ∃ b : ℕ → ℝ, ∀ C : ℕ → Charts, ∀ m : ℕ, ∀ U : ℕ → Set Site,
      (∀ n, Domain (U n)) → Tendsto (fun n => radius (U n)) atTop atTop →
        Tendsto (fun n => ∫ ω, alternate m C G n (U n) ω ∂crit) atTop
          (𝓝 (∏ i ∈ Finset.range m, b i)) := by
  choose b law using fun i => layer_law (test i)
  exact ⟨b,fun C m _ => (alternate_law m (fun i => law i (C i))).limit⟩

#print axioms alternate_limit

end Shadow

end
end KiwiLean.R404.Triangular.Drive
