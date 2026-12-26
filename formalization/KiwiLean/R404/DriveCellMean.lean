import KiwiLean.R404.DriveCellOdds

/-! Only arithmetic means on odd meshes in general position are
necessary. First remove signs on individual path tests, then use
one-sided regularity of the resulting probabilities. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

def OddPrices :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query), Query.Free F →
    ∃ v, Mean (fun k => Exact.mass (Query.panel F (odd k))) v

theorem single (T : Query)
    (avg : ∃ v, Mean (fun k => Exact.mass (T.vote (odd k))) v) : Steady T.vote := by
  obtain ⟨v,pay⟩ := avg
  obtain ⟨D,P,Q,b,h⟩ := T
  have sm := h.slow b
  cases b
  · have eq (n) : 1-Exact.mass (event D P Q false n) = Exact.mass (Exact.link D P Q false n) := by
      change 1-Exact.mass (Exact.link D P Q false n)ᶜ = _
      rw [Exact.link,mass_compl (path_ms ..),sub_sub_cancel]
    have avg : Mean (fun k => Exact.mass (Exact.link D P Q false (odd k))) (1-v) := by
      change Mean (fun k => Exact.mass (event D P Q false (odd k))) v at pay
      simpa only [eq] using pay.complement
    exact (h.steady (odd_limit sm avg)).neg
  exact h.steady (odd_limit sm pay)

theorem odd_iff : OddPrices ↔ AveragePrices := by
  rw [← Query.generic_iff]
  constructor
  · intro price ι _ F free
    have steady (i) : Steady (F i).vote := by
      let f : Unit → ι := fun _ => i
      have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
      apply single
      have eq : Query.panel (F ∘ f) = (F i).vote := by ext;simp [Query.panel,f]
      simpa only [eq] using price _ (free.restrict inj)
    obtain ⟨v,hv⟩ := price F free
    have full := odd_limit (Query.panel_steady F steady).slow hv
    exact ⟨v,full.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩
  intro price ι _ F free
  obtain ⟨v,hv⟩ := price.limit free
  have along : Tendsto odd atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ odd k;unfold odd;omega) tendsto_id
  exact ⟨v,(hv.comp along).cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms odd_iff

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
