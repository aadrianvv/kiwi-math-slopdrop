import KiwiLean.P6b.GraphRecordCore
import KiwiLean.P6b.IndependentUpper
import KiwiLean.P6b.SharpInterface

/-! The unrestricted sharp clique-volume estimate at every interior
point of an open entropy branch. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter Real
open scoped Topology
noncomputable section

theorem records_sharp {t : ℕ} {H : ℝ → ℝ} {p : ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) : RecordsSharp t H p := by
  intro g e ρ hρ hlrg hn hp hs he hr η hη
  let i₀ : Fin (t+1) := ⟨0,Nat.succ_pos t⟩
  have hI : Fintype.card (Fin (t+1)) = t+1 := Fintype.card_fin _
  obtain ⟨c,Δ,L,hΔ,hc,hind⟩ := graph_record_core h ht hl hu i₀ hI g hlrg e he hr hn hp hρ
    (Eventually.of_forall hs)
  have hnR : Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have U := graphB_upper_of_independent h ht hl hu i₀ hI (fun j ↦ (g j).graph) c Δ
    hnR hp L.1 hΔ hc hind (1+η) (by linarith)
  filter_upwards [U,hp.eventually_const_lt hl,hp.eventually_lt_const hu]
    with j hu' hlo hhi
  exact (div_le_iff₀ ((g j).C_pos (H:=H) ht hlo hhi)).mp hu'

theorem sharp_graph_volume {t : ℕ} {H : ℝ → ℝ} {p : ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) : Extremes.SharpAt t H p :=
  sharpAt_from_records h ht hl hu (records_sharp h ht hl hu)

#print axioms sharp_graph_volume
end
end KiwiLean.P6b
