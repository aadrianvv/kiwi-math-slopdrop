import KiwiLean.R412.PanelJump

/-!
# R412: the exact comparison with both collars

When x is pinned on the noncrossing channels, every leg of the
starting block except the crossing link contributes zero. Apply
(8) on the literal stay and hop itineraries to bound the noise
separately by the available deterministic space on either side.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests) (U : R.Pins) {l : L} {x : X}

include H

theorem side_vanish (hl : R.atlas.graph.src l = R.atlas.tag x)
    (hp : R.plan.pinned (S := R.sheet) l x) {t : E × X × X}
    (ht : t ∈ R.plan.side l x (R.atlas.gate l)) :
    T.Bscore t.1 t.2.1 = T.Bscore t.1 t.2.2 := by
  obtain ⟨he,hx,hy⟩ := R.plan.mem_block.mp ht
  rw [hx,hy,T.projected_score H,T.projected_score H]
  have hu : l ∈ StarData.outgoing R.atlas (R.atlas.graph.src l) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  apply T.pinned_score H hp _ _ _ hl
  · rw [StarPlan.incident,← hl]
    exact he.imp_right fun ⟨k,hk,h⟩ => ⟨k,(mem_erase.mp hk).2,h⟩
  intro hn
  rcases he with he|⟨k,hk,h⟩
  · exact H.incidence.fresh _ l hu (hn ▸ he)
  exact (mem_erase.mp hk).1 (H.incidence.injective _ (mem_erase.mp hk).2 hu (h.trans hn))

include U

theorem pinned_distances (hl : R.atlas.graph.src l = R.atlas.tag x)
    (hp : R.plan.pinned (S := R.sheet) l x) :
    (pdist T.D x (R.atlas.gate l) ≤
      |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.gate l)|) ∧
    (pdist T.D x (R.atlas.head l) ≤
      |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)|) := by
  constructor
  · have hh : R.plan.NearGate T.Bscore x l 0 := by
      intro f hf he
      simp only [T.pinned_score H hp f hf he hl,sub_self,abs_zero,le_refl]
    exact (T.near_gate H U hl hh).trans (max_le (abs_nonneg _) le_rfl)
  have ha : R.atlas.path x (R.atlas.head l) (.single l) :=
    ⟨hl,(R.atlas.head_tag l).symm⟩
  apply T.aux_bound H (local_choice (o := some l) ha) (U.gate (R.atlas.rev l)) (abs_nonneg _)
  intro t ht
  change t ∈ R.plan.side l x (R.atlas.gate l) ++ [R.plan.leg (R.plan.long l) x (R.atlas.head l)] ++
    R.plan.side (R.atlas.rev l) (R.atlas.head l) (R.atlas.head l) at ht
  rcases List.mem_append.mp ht with h|h
  · rcases List.mem_append.mp h with h|h
    · rw [T.side_vanish H hl hp h,sub_self,abs_zero]
      exact abs_nonneg _
    obtain rfl := List.mem_singleton.mp h
    simp only [StarPlan.leg,T.projected_score H,le_refl]
  exact R.plan.side_self T.Bscore _ _ (abs_nonneg _) h

end KiwiLean.R412.Routing.Scheme.Trial
