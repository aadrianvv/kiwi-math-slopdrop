import KiwiLean.R412.SearchNumberedTrial
import KiwiLean.R412.RationalTerminal

/-! The terminal distance matrix computed after completing the random
clock is an actual joint pseudometric. This holds for every successful
full stage under the source-supplied vertex order, row order and column
numbering; it does not depend on identical LP bases or paths under those
renamings. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock Shifts.Exact

variable {X J I B L E : Type} [Fintype L] [Fintype X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) [DecidableEq X]

theorem listed_metric (H : R.LocalTests) (xs : List X) (all : ∀ x,x ∈ xs)
    {y : Point m} {C : Clock X (J×I×X) R.M R.N m}
    (O : R.sheet.Aligned Jc.toEmbedding R.aux R.b y C) {W : History X R.M}
    {s : Stage X R.M} (hs : Scores s.previous (C.delta W R.N))
    (raw : E → X → ℚ) (hr : ∀ e x,(raw e x:ℝ)=(R.ruler e).ρ x) :
    ∃ d : PseudoMetricSpace X, R.plan.Joint O.vector R.b (C.delta W R.N) d ∧
      Scores ((R.listedTables Jc xs).terminal R.D raw y s) d := by
  obtain ⟨d,hj⟩ := O.final_choice R.plan H.paths W
  let T := R.numberedTables Jc
  have B := (R.numbered_match Jc H).terminal_eq (V := R.plan) rfl (D := R.D) (raw := raw)
    (by rw [Rat.cast_natCast]; rfl) hr O hj hs
  have hu : ∀ x : X,x ∈ T.vertices := fun _ => mem_toList.mpr (mem_univ _)
  have he : (R.listedTables Jc xs).terminal R.D raw y s=T.terminal R.D raw y s := by
    unfold Tables.terminal
    rw [square_eq (show ∀ x, x ∈ (R.listedTables Jc xs).vertices from all),square_eq hu]
    rfl
  exact ⟨d,hj,he.symm ▸ B⟩

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} [DecidableEq (R.sheet.Rows (m := m))]

theorem listed_stage (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)
    (xs : List X) (all : ∀ x,x ∈ xs) (rows : List (R.sheet.Rows (m := m))) (hr : ∀ i,i ∈ rows)
    (raw : E → X → ℚ) (hp : ∀ e x,(raw e x:ℝ)=(R.ruler e).ρ x) :
    let S := R.sheet
    let P := S.matrix Jc.toEmbedding
    let T₀ := R.listedTables Jc xs
    let B := Tests.blockBits R.enc
    let K := cutBound R.N (Fintype.card X)
    ∀ (T₁ : ℕ) (u : RandomClock.Tape X R.M R.N m T₁) (s : Progress (Stage X R.M) m),
      RandomClock.solveFull P rows B (S.coor Jc.toEmbedding) xs (T₀.kit R.M) x (Program.pos R x) T₁ u=some s →
      P.feasible s.x ∧ Precision s.x (solutionBits m (Fintype.card (S.Rows (m := m))) B K) ∧
      s.charge ≤ lpInspections m (Fintype.card (S.Rows (m := m))) rows.length B K ∧
      ∃ (r : Stage X R.M) (C : Clock X (J×I×X) R.M R.N m) (W : History X R.M)
        (O : S.Aligned Jc.toEmbedding R.aux R.b s.x C) (d : PseudoMetricSpace X),
        s.found=some r ∧ C.Complete W ∧ C.Passing W ∧ W.previous 0=Clock.initial X ∧
        W.tower=r.tower ∧ r.tower.SelfNamed ∧ R.plan.Joint O.vector R.b (C.delta W R.N) d ∧
        Scores (T₀.terminal R.D raw s.x r) d := by
  intro S P Q B K T₁ u s hs
  have ss := R.listed_supplies Jc H G x xs all
  have n := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  let : Nonempty X := ⟨x⟩
  obtain ⟨a,b,c,d,e⟩ := R.precision n
  have bits := R.sheet.short Jc.toEmbedding a b c d ((H.toChecks.schedule x).charts.local_size e)
  obtain ⟨z,hz,hbase⟩ := U.printed_witness G Jc
  have he := ((Fintype.card_congr Jc).trans (Fintype.card_fin m)).symm.trans R.sheet.columns_card
  have hm : 0 < m := he.symm ▸ R.sheet.size_pos
  obtain ⟨hy,hp',hc,A,ha,C,W,_,⟨D,O,eq⟩,_,_,hw,h₀,tw,nam,pass,ds⟩ :=
    ss.solved_full hr (S.boxed _) bits hbase hz hm hs
  subst C
  have de : Scores A.previous (D.delta W R.N) := (D.relist_delta xs all W R.N) ▸ ds
  obtain ⟨d,hj,hd⟩ := R.listed_metric Jc H xs all O de raw hp
  exact ⟨hy,hp',hc,A,D,W,O,d,ha,(D.relist_complete xs all W).mp hw,
    (D.relist_passing xs all W).mp pass,h₀,tw,nam,hj,hd⟩

#print axioms listed_metric
#print axioms listed_stage
end KiwiLean.R412.Routing.Scheme
