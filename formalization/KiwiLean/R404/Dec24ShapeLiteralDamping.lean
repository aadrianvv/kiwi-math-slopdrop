import KiwiLean.R404.Dec24ShapeSumRecords
import KiwiLean.R404.Dec24ShapeLiteralRecords

/-! R404 / K1613, §2: actual short- and last-shell marked damping
from original unweighted wired-phase gaps. The shortage event, on which
the positive spatial observable is still integrated, only involves the
original unmarked exploration. The last exterior may be infinite. -/
noncomputable section
open Set MeasureTheory Filter Function Finset
open scoped ENNReal Classical BigOperators
namespace KiwiLean.R404.Triangular

theorem shapePoly_pos {m : ℕ} (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (ω : Config) :
    0 ≤ shapePoly L (fun x => ‖w x‖) ω :=
  Finset.sum_nonneg fun x _ => indicator_nonneg (fun _ _ => norm_nonneg (w x)) ω

theorem integrable_shapePoly {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → 𝕜) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (shapePoly L w) μ :=
  integrable_finsetSum L fun x _ => (integrable_const (w x)).indicator (measurableSet_jointOrigin x)

def shapePhase (θ : ℝ) (ω : Config) := latticePhase θ (clusterVolume ω).toNat

theorem integrable_shapeFourier {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) (p : Set.Icc (0:ℝ) 1) (θ : ℝ) :
    Integrable (fun ω => shapePoly L w ω * shapePhase θ ω) (siteLaw p) :=
  (integrable_shapePoly L w _).mul_bdd
    (((measurable_of_countable (fun k : ℕ∞ => latticePhase θ k.toNat)).comp
      measurable_clusterVolume).aestronglyMeasurable) (ae_of_all _ fun _ => (norm_latticePhase ..).le)

theorem weighted_of_tuple_price {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → ℂ) (p : Set.Icc (0:ℝ) 1) (θ : ℝ) (E : Set Config) (c : ℝ)
    (bound : ∀ x : Fin m → Site, ‖∫ ω in E ∩ jointOrigin x, shapePhase θ ω ∂siteLaw p‖
      ≤ (siteLaw p).real (E ∩ jointOrigin x) * c) :
    ‖∫ ω in E, shapePoly L w ω * shapePhase θ ω ∂siteLaw p‖ ≤
      (∫ ω in E, shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) * c := by
  have hp := integrable_latticePhase ((measurable_of_countable ENat.toNat).comp measurable_clusterVolume) θ
    (μ := siteLaw p)
  have wt := weighted_marked_integral L (fun x => ‖w x‖) E (fun _ => (1:ℝ)) (integrable_const 1 (μ := siteLaw p))
  simp only [mul_one,setIntegral_const,smul_eq_mul] at wt
  rw [weighted_marked_integral L w E (shapePhase θ) hp,wt,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound x) (norm_nonneg _)

namespace ReservoirExploration
variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

theorem short_weighted_shortage [Fintype M] (hr : 0 < r) (p : Set.Icc (0:ℝ) 1) {m : ℕ}
    (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (θ : ℝ) {a : ℝ}
    (ap : 0 ≤ a) (a1 : a ≤ 1) (N : ℕ)
    (gap : ∀ k : X.Code, ∀ i ∈ X.shortAttached k,
      ‖∫ z, latticePhase θ ((X.layoutOf k).wiredMass i z) ∂(X.layoutOf k).interiorLaw i p‖ ≤ a) :
    ‖∫ ω in finiteShell (radialShell clusterRadius (r:ℝ)) clusterVolume,
      shapePoly L w ω * shapePhase θ ω ∂siteLaw p‖ ≤
      (∫ ω in ⋃ k : {k : X.Code // (X.shortAttached k).card < N}, X.record k.val,
        shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) +
      (∫ ω in finiteShell (radialShell clusterRadius (r:ℝ)) clusterVolume,
        shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) * a^(N-m) := by
  apply Shape.countable_marked_shortage X.measurable_record X.disjoint_record (X.covers hr)
    (integrable_shapeFourier L w p θ).integrableOn (integrable_shapePoly L _ _).integrableOn
    (shapePoly_pos L w) (fun k => (X.shortAttached k).card) ap a1 N
  intro k
  exact weighted_of_tuple_price L w p θ _ _ (fun x => X.short_tuple_fourier hr p k x θ ap a1 (gap k))

theorem terminal_weighted_shortage [Countable M] (hr : 0 < r) (p : Set.Icc (0:ℝ) 1) {m : ℕ}
    (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (θ : ℝ) {a : ℝ}
    (ap : 0 ≤ a) (a1 : a ≤ 1) (N : ℕ)
    (gap : ∀ k : X.TerminalCode, ∀ i ∈ k.2.1,
      ‖∫ z, latticePhase θ ((X.terminalLayout k).wiredMass i z) ∂(X.terminalLayout k).interiorLaw i p‖ ≤ a) :
    ‖∫ ω in finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume,
        shapePoly L w ω * shapePhase θ ω ∂siteLaw p‖ ≤
      (∫ ω in ⋃ k : {k : X.TerminalCode // k.2.1.card < N}, X.terminalRecord k.val,
        shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) +
      (∫ ω in finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume,
        shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) * a^(N-m) := by
  apply Shape.countable_marked_shortage X.measurable_terminalRecord X.disjoint_terminalRecord X.terminalRecord_covers
    (integrable_shapeFourier L w p θ).integrableOn (integrable_shapePoly L _ _).integrableOn
    (shapePoly_pos L w) (fun k => k.2.1.card) ap a1 N
  intro k
  exact weighted_of_tuple_price L w p θ _ _ (fun x => X.terminal_tuple_fourier hr p k x θ ap a1 (gap k))

#print axioms short_weighted_shortage
#print axioms terminal_weighted_shortage
end ReservoirExploration
end KiwiLean.R404.Triangular
