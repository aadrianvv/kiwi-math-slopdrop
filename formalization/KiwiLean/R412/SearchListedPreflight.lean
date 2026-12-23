import KiwiLean.R412.SearchNumberedTrial
import KiwiLean.R412.GuardRound

/-! No true accepted row can be rejected as malformed by the raw clock
preflight, on any tape. This is proved for its own printed row order,
column numbers, and vertex list, not by comparing internal LP iterates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock Perturbation.Exact
variable {X J I B L E V : Type} [Fintype L] [Fintype X] [DecidableEq X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) {Y : Type*} [MetricSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E} [MeasurableSpace Y] [BorelSpace Y]
  [DecidableEq (R.sheet.Rows (m:=m))]

theorem listed_preflight (Z : Menu X (J×I×X) E V) (H : R.LocalTests) (G : R.sheet.Data F R.b)
    (U : R.sheet.Transport F T) (x : X) (xs : List X) (all : ∀z,z∈xs)
    (rows : List (R.sheet.Rows (m:=m))) (hr : ∀i,i∈rows) :
    let S:=R.sheet
    let Q:=R.listedTables Jc xs
    let P:=S.matrix Jc.toEmbedding
    let b:=Tests.blockBits R.enc
    ∀ {t : ℕ} (l : ℕ) (u : RandomClock.Tape X R.M R.N m t),
      Z.tryGenerate Q P rows b x l (Program.pos R x) u =
        (Z.generate Q l P rows b x (Program.pos R x) u).map some := by
  intro S Q P b t l u
  let ss := R.listed_supplies Jc H G x xs all
  have n := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  let : Nonempty X := ⟨x⟩
  obtain ⟨a,b₀,c,d,e⟩ := R.precision n
  have bits := R.sheet.short Jc.toEmbedding a b₀ c d ((H.toChecks.schedule x).charts.local_size e)
  obtain ⟨z,hz,hbase⟩ := U.printed_witness G Jc
  have he := ((Fintype.card_congr Jc).trans (Fintype.card_fin m)).symm.trans R.sheet.columns_card
  have hm : 0 < m := he.symm ▸ R.sheet.size_pos
  refine Z.tryGenerate_eq Q P rows b x (Program.pos R x) u (ss.guarded_eq hr (S.boxed _) bits hbase hz hm _ _ _) ?_
  intro p h
  obtain ⟨_,_,_,q,hq,_⟩ := ss.solved_full hr (S.boxed _) bits hbase hz hm h
  exact ⟨q,hq⟩

#print axioms listed_preflight
end KiwiLean.R412.Routing.Scheme
