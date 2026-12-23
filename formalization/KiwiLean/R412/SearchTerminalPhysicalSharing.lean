import KiwiLean.R412.SearchTerminalChart
import KiwiLean.R412.SearchTerminalChannel
import KiwiLean.R412.SearchTerminalShield
import KiwiLean.R412.GuardNames

/-! Literal guarded sharing from the real fixed-host chart and real
shared grid. The separate wire equalities describe the actual
dynamic report and paint output, not a geometric correctness premise. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact
open Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n v f j l M k : ℕ} {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem cellCuts_cert (s : FormCells E v f j) (length : E→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (hl : CertifiedTape longer.1) : ∀ i,CertifiedTape ((cellCuts s length amp longer).cost i).1 :=
  fun i=>(terminalCutCost_spec (cellBack s i) (cellFront s i) amp (cellLength s length i) longer hl).1

omit [Fintype E] [DecidableEq E] in
theorem physicalShield_read (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag forbid aux : Fin n→Bool×ℕ) (x : Fin n)
    (hd : ∀ i j,CertifiedTape (d i j).1) (s : FormCells E v f j)
    (S : Signals (Fin n) E) (Y : Finset (Fin n))
    (hf : ∀ x,(forbid x).1=true ↔ x∈S.forbidden ((thawForm s).2.2.2.1 s.g))
    (ha : ∀ x,(aux x).1=true ↔ x∈Y) :
    (terminalShield d C tag forbid aux x).1 =
      (PanelForms.interpret (thawForm s) (fun x=>(tag x).1)).shield S Y C.read (fun i j=>(d i j).1.read) x := by
  apply Bool.eq_iff_iff.mpr
  rw [terminalShield_read _ _ _ _ _ _ hd]
  unfold Name.shield
  simp only [Bool.and_eq_true,decide_eq_true_iff,hf,ha]
  rfl

theorem physicalSharing_read (s : FormCells E v f j) (length : E→Fraction×ℕ)
    (score : E→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ) (forbid : E→Finset (Fin n))
    (tag : Fin n→Bool) (z : Fin n→Fin f→Fraction×ℕ) (shield : Fin n→Bool×ℕ)
    (r : Fraction×ℕ) (aux : Finset (Fin n)) (C : ℚ) (d : Fin n→Fin n→ℚ)
    (paint : Paint (Fin n) l M) (σ : Slots (Fin n) E l M→Fin k)
    (x y : Fin n) (hl : CertifiedTape longer.1)
    (hz : ∀ x i,CertifiedTape (z x i).1)
    (hs : ∀ x, (shield x).1=(PanelForms.interpret (thawForm s) tag).shield
      ⟨fun e x=>(score e x).1.read,fun e=>(length e).1.read,forbid,amp.1.read,longer.1.read⟩ aux C d x)
    (hr : ∀ x i,(z x i).1.read=((PanelForms.interpret (thawForm s) tag).channels
      ⟨fun e x=>(score e x).1.read,fun e=>(length e).1.read,forbid,amp.1.read,longer.1.read⟩).scores d paint x σ i) :
    (terminalSharing (cellCuts s length amp longer) z shield r x y).1=
      (PanelForms.interpret (thawForm s) tag).sharingSafe
        ⟨fun e x=>(score e x).1.read,fun e=>(length e).1.read,forbid,amp.1.read,longer.1.read⟩ aux C d paint r.1.read σ x y := by
  rw [terminalSharing_read _ _ _ _ _ _ (cellCuts_cert s length amp longer hl) hz]
  rw [cellCuts_read s length score amp longer forbid tag hl]
  unfold Name.sharingSafe Cuts.sharing Cuts.eligible Cuts.slot
  simp only [hs,hr]
  rfl

#print axioms physicalShield_read
#print axioms physicalSharing_read
end KiwiLean.R412.BitWork
