import KiwiLean.P5e.ChildPieces
import KiwiLean.P5e.Lineage
import KiwiLean.P5d.SegmentLaw

/-! Discard the designated child's increments; concatenate all siblings
with that cell frozen. This path is independent of the child. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Finset
noncomputable section

variable {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def siblings (hn : 0 < N) (b : Fin N) (f : WalkPath d) :=
  ∑ i ∈ univ.erase b, insertPiece i (segment hn i f)

theorem siblings_meas (hn : 0 < N) (b : Fin N) :
    Measurable (siblings (d := d) hn b) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (insert_meas i).comp (segment_measurable hn i)

theorem siblings_add (hn : 0 < N) (b : Fin N) (f : WalkPath d) (hf : f 0 = 0) :
    siblings hn b f + insertPiece b (segment hn b f) = f :=
  (sum_erase_add _ _ (mem_univ b)).trans (restore_all hn f hf)

theorem sibling_fresh (H : BrownianMesh X μ B) (hn : 0 < N) (b : Fin N) :
    IndepFun (siblings hn b) (segment hn b) (B : Measure (WalkPath d)) := by
  have hi : iIndepFun (fun i ↦ segment (d := d) hn i) (B : Measure (WalkPath d)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (segment_measurable hn i).aemeasurable)).mpr ?_
    rw [(H.segment_law hn).map_eq,Measure.map_id]
    simp_rw [H.segment_map hn]
  let S := univ.erase b
  let T : Finset (Fin N) := {b}
  have hd : Disjoint S T := by simp [S,T]
  have hu := hi.indepFun_finset S T hd (segment_measurable hn)
  let F (z : S → WalkPath d) := ∑ i : S, insertPiece i.val (z i)
  have hm : Measurable F :=
    Finset.measurable_fun_sum _ fun i _ ↦ (insert_meas i.val).comp (measurable_pi_apply i)
  refine (hu.comp hm (measurable_pi_apply (show T from ⟨b,mem_singleton_self b⟩))).congr
    ?_ (ae_of_all _ fun _ ↦ rfl)
  exact ae_of_all _ fun f ↦ sum_attach S (fun i ↦ insertPiece i (segment hn i f))

def childSplit (H : BrownianMesh X μ B) (hn : 0 < N) (b : Fin N) :
    Split (B : Measure (WalkPath d)) (segment hn b) (siblings hn b) where
  glue y := y.1 + insertPiece b y.2
  good := Set.univ
  full := measure_univ
  child_meas := segment_measurable hn b
  other_meas := siblings_meas hn b
  glue_meas := measurable_fst.add ((insert_meas b).comp measurable_snd)
  child_law := H.segment_map hn b
  fresh := sibling_fresh H hn b
  restore := H.start.mono fun f hf ↦ siblings_add hn b f hf

theorem uniform_failures (H : BrownianMesh X μ B) (hn : 0 < N)
    (S : Set (WalkPath d)) (hs : (B : Measure (WalkPath d)).real S ≤ (1/(4*(N:ℝ)))^20) :
    ∀ᵐ f ∂(B : Measure (WalkPath d)), ∀ᶠ n in Filter.atTop, ∀ u : ℕ → Fin N,
      Split.failures (childSplit H hn) S u f n ≤ n/20 :=
  Split.sparse_failures (childSplit H hn) S hn hs

#print axioms uniform_failures
end
end KiwiLean.P5e.Pieces