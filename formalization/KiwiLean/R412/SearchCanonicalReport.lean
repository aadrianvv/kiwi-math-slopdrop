import KiwiLean.R412.SearchCanonicalSignals
import KiwiLean.R412.SearchFullTrial

/-! Full-state semantic bridge: readdress a successful full stage and keep
the computed terminal rational distance and signals, not an arbitrary
coherent metric obtained after discarding its stage. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 240000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock Perturbation Perturbation.Exact Shifts.Exact
variable {X J I B L E : Type} [Fintype L] [Fintype X] [DecidableEq X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) {Y : Type*} [MetricSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E} [MeasurableSpace Y] [BorelSpace Y]
  [DecidableEq (R.sheet.Rows (m := m))]

theorem listed_canonical_stage (H:R.LocalTests) (G:R.sheet.Data F R.b) (U:R.sheet.Transport F T) (x:X)
    (xs:List X) (all:∀z,z∈xs) (rows:List (R.sheet.Rows (m:=m))) (hr:∀i,i∈rows)
    (raw:E→X→ℚ) (read:∀e z,(raw e z:ℝ)=(R.ruler e).ρ z) :
    let S:=R.sheet
    let Q:=R.listedTables Jc xs
    let B:=Tests.blockBits R.enc
    let K:=cutBound R.N (Fintype.card X)
    ∀ (t:ℕ) (u:RandomClock.Tape X R.M R.N m t) (s:Progress (Stage X R.M) m),
      RandomClock.solveFull (S.matrix Jc.toEmbedding) rows B (S.coor Jc.toEmbedding) xs (Q.kit R.M)
        x (Program.pos R x) t u=some s →
      s.charge≤lpInspections m (Fintype.card (S.Rows (m:=m))) rows.length B K ∧
      ∃ (r:Stage X R.M) (A:R.Trial),s.found=some r ∧ A.W.tower=r.tower ∧ A.W.tower.SelfNamed ∧
        A.y=R.canonicalPoint Jc s.x ∧ Scores (Q.terminal R.D raw s.x r) A.D := by
  intro S Q B K t u s hs
  obtain ⟨hy,hp,charge,r,C,W,O,d,hf,hc,pass,h0,ht,hn,hj,scores⟩:=R.listed_stage Jc H G U x xs all rows hr raw read t u s hs
  let A:=Trial.ofNumbered R Jc s.x C W O hy hp hc h0 pass d hj
  exact ⟨charge,r,A,hf,ht,ht.symm ▸ hn,rfl,scores⟩

variable [DecidableEq B] [DecidableEq E] (C:R.Catalogue) {A : Type} (Z:Menu X (J×I×X) E A)

/-- Before any paint or final grid bits are used, a report produced on the
*specified LP row and vertex orders* is explained by one genuine canonical
trial. The tested menu's names need not be the same type as `C.Test`;
only its static numerical fields matter at the report stage. -/
theorem listed_generated_report (H:R.LocalTests) (G:R.sheet.Data F R.b) (U:R.sheet.Transport F T) (x:X)
    (xs:List X) (all:∀z,z∈xs) (rows:List (R.sheet.Rows (m:=m))) (hr:∀i,i∈rows)
    (mask:X→Bool) (hu:∀x,mask x=true ↔ R.aux x)
    (read:∀e z,(Z.raw e z:ℝ)=(R.ruler e).ρ z)
    (hD:Z.D=R.D) (hΔ:Z.Δ=R.Δ) (hf:Z.forbidden=(C.menu Z.raw mask).forbidden)
    {t:ℕ} (u:RandomClock.Tape X R.M R.N m t) (s:Report X E R.M m) :
    let Q:=R.listedTables Jc xs
    let S:=R.sheet
    let B:=Tests.blockBits R.enc
    Z.generate Q (levels (Fintype.card X)) (S.matrix Jc.toEmbedding) rows B x (Program.pos R x) u=some s →
    s.charge≤lpInspections m (Fintype.card (S.Rows (m:=m))) rows.length B (cutBound R.N (Fintype.card X)) ∧
    ∃A:R.Trial,A.Explains (R.canonicalReport Jc s) := by
  intro Q S B gen
  obtain ⟨p,r,hs,hpr,rfl⟩:=(Z.generate_iff Q).mp gen
  obtain ⟨charge,r',K,found,tower,named,pt,scores⟩:=R.listed_canonical_stage Jc H G U x xs all rows hr Z.raw read t u p hs
  have equal : r'=r := Option.some.inj (found.symm.trans hpr)
  subst r'
  refine ⟨charge,K,⟨pt,tower,named,?_,?_⟩⟩
  · change Scores (Q.terminal Z.D Z.raw p.x r) K.D
    rwa [hD]
  · change K.Reads (signals Q R.M (levels (Fintype.card X)) Z.D (ampScale Z.Δ R.M) Z.raw Z.forbidden p.x)
    rw [hD,hΔ,hf]
    exact R.listed_reads Jc xs p.x C K H read hu pt

#print axioms listed_canonical_stage
#print axioms listed_generated_report
end KiwiLean.R412.Routing.Scheme
