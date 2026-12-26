import KiwiLean.R404.RingRoughSignalPositive
import KiwiLean.R404.QuadJoint

/-! For a whole collection of slit tests the geometric
hypothesis is checked on each finite union of slits. All signed
patterns, including arbitrary failures on the same sample, then
have limits. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open KiwiLean.R404.GPSRoom.Signals

variable {ι : Type} {s : ℕ → ℕ} {B : ℕ → Set Site} {K : ι → ℕ → Set Site}

def test (s : ℕ → ℕ) (B : ℕ → Set Site) (K : ι → ℕ → Set Site) (i : ι) : Signal :=
  fun n => horizontal (s n) (B n \ K i n)

structure Family (s : ℕ → ℕ) (B : ℕ → Set Site) (K : ι → ℕ → Set Site) : Prop where
  pos : ∀ᶠ n in atTop, 0 < s n
  sky : ∀ i, ∀ᶠ n in atTop, TopMask (s n) (K i n)
  layout : ∀ F : Finset ι, F.Nonempty →
    ∃ z, Layout s (fun n => B n \ ⋃ i ∈ F, K i n) z

theorem Family.prices (h : Family s B K) : PositivePrices (range (test s B K)) := by
  intro F sub
  by_cases ne : F.Nonempty
  · have : Nonempty F := ne.to_subtype
    choose i eq using fun E : F => sub E E.property
    let A := Finset.univ.image i
    obtain ⟨z,g⟩ := h.layout A (Finset.univ_nonempty.image i)
    have geom : Layout s (fun n => B n \ ⋃ E : F, K (i E) n) z := by
      have u (n) : (⋃ j ∈ A, K j n) = ⋃ E : F, K (i E) n := by ext; simp [A]
      simpa only [u] using g
    have masks := eventually_all.mpr fun E : F => h.sky (i E)
    refine ⟨_,(joint_limit (K:=fun E : F => K (i E)) h.pos masks geom).congr ?_⟩
    intro n
    congr 1
    ext ω
    rw [mem_iInter]
    change (∀ E : F, ω ∈ test s B K (i E) n) ↔ _
    simp only [eq,common,Set.mem_ofPred_eq,Subtype.forall]
  have e (n) : common F n = univ := by ext; simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [e]
  exact ⟨_,tendsto_const_nhds⟩

theorem test_ms (i : ι) (n : ℕ) : MeasurableSet (test s B K i n) := by
  let T := {r : RectangleCrossing (s n) // r.vertices ⊆ B n \ K i n}
  have eq : test s B K i n = ⋃ r : T, {ω | r.val.allOpen ω} := by
    ext ω
    simp [test,horizontal,T]
  rw [eq]
  exact MeasurableSet.iUnion fun r => r.val.measurableSet_allOpen

theorem Family.all_patterns (h : Family s B K) (f : ℕ → ι) (m : ℕ) (u : Tape) :
    ∃ v, Tendsto (fun n => (siteLaw critical).real
      (answers (test s B K ∘ f) n ⁻¹' word m u)) atTop (𝓝 v) := by
  have eq (n) : common ∅ n = univ := by ext;simp [common]
  simpa only [eq,univ_inter] using signed_prices h.prices
    (E:=test s B K ∘ f) (fun i => ⟨f i,rfl⟩) (fun _ _ => test_ms _ _) m u ∅ (by simp)

#print axioms Family.all_patterns

end
end KiwiLean.R404.Triangular.QuadLimit
