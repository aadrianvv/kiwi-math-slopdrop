import KiwiLean.R552.ExposureTypes
import KiwiLean.R552.CompletionCounts

/-!
# From residual cells to the uniform vacancy-profile theorem

Only the large size and the missing-degree bound of the residual cells
are needed. The matching-existence and marked-edge hypotheses of the
abstract transfer are discharged here.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology
namespace KiwiLean.R552.Profile.Tile

variable {q s : ℕ} {D R : ℕ → ℕ} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (T : ∀ n, I n → Tile q s (D n) (R n))
    (hd : Tendsto D atTop atTop)
    (hr : Tendsto (fun n => (R n : ℝ) / D n) atTop (𝓝 0))
include hd hr

lemma size_limit (a : Label q s) (i : Fin q) :
    Tendsto (fun z : ℕ × (Σ n, I n) => (((atState T z.2).cell i).size : ℝ) / D z.1)
      (along (states T a)) (𝓝 1) := by
  have he : Tendsto (fun n => 1 - 8 * ((R n : ℝ) / D n)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.const_mul 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (he.comp (tendsto_along (states T a))) tendsto_const_nhds ?_ ?_ <;> rw [eventually_along]
  · filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    change 1 - 8 * ((R n : ℝ) / D n) ≤ ((T n x).cell i).size / (D n : ℝ)
    rw [sub_le_iff_le_add,← mul_div_assoc,← add_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (T n x).large i
  · filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    change ((T n x).cell i).size / (D n : ℝ) ≤ 1
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (T n x).small i

lemma steps (a : Label q s) (i : Fin q) :
    MarkedSteps (along (states T a)) (fun z => ((atState T z.2).cell i).size)
      (a.shape.gap i) (fun z => ((atState T z.2).cell i).count) := by
  let c (z : ℕ × (Σ n, I n)) := (atState T z.2).cell i
  have h := tendsto_along (states T a)
  have he : ∀ᶠ z in along (states T a), Near (c z).graph (R z.1) ∧
      Fintype.card (Fin ((c z).size + (c z).gap)) =
        Fintype.card (Fin (c z).size) + a.shape.gap i := by
    rw [eventually_along]
    refine Eventually.of_forall fun n p hp => ?_
    have hs := state_spec T hp
    change Near ((atState T p).cell i).graph (R n) ∧ _
    refine ⟨hs.1 ▸ (atState T p).near i,?_⟩
    rw [Fintype.card_fin,Fintype.card_fin,← hs.2,shape_gap]
  have hh : Tendsto (fun z => (Fintype.card (Fin (c z).size) : ℝ) / D z.1)
      (along (states T a)) (𝓝 1) := by
    simpa only [Fintype.card_fin] using size_limit T hd hr a i
  have hu := Near.marked_steps (A := fun z => Fin (c z).size)
    (B := fun z => Fin ((c z).size + (c z).gap))
    (fun z => (c z).graph) (hd.comp h) hh (hr.comp h) he
  simp only [Fintype.card_fin] at hu
  exact hu

def data (hd : Tendsto D atTop atTop)
    (hr : Tendsto (fun n => (R n : ℝ) / D n) atTop (𝓝 0)) :
    Completions q s D (Label q s) (Σ n, I n) where
  shape := Label.shape
  shifts := Label.shift
  states := states T
  size _ _ p i := ((atState T p).cell i).size
  count _ _ p i := ((atState T p).cell i).count
  saturated _ _ p _ i := Cell.count_zero ((atState T p).near i) ((atState T p).dense i)
  sizes := size_limit T hd hr
  steps := steps T hd hr

theorem retained (n b : ℕ) :
    (data T hd hr).retainedCount n b =
      ∑ x, contribution (T n x).cell (T n x).shift b := grouped T n b

#print axioms data
#print axioms retained
end KiwiLean.R552.Profile.Tile
