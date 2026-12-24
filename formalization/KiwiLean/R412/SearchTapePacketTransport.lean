import KiwiLean.R412.SearchTapePacketRetry
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
private theorem transport_valid {k l:ℕ} {A:Type} (e:k=l)
    (F G:Word→Guarded A) (eq:∀w,F w=G w) (P:A→Prop)
    (valid:∀(v:CoinField l)(u:A),G (List.ofFn v)=some (some u)→P u):
    ∀(v:CoinField k)(u:A),F (List.ofFn v)=some (some u)→P u:=by
  subst l
  rw [funext eq]
  exact valid
private theorem transport_good {k l:ℕ} {A:Type} (e:k=l)
    (F G:Word→Guarded A) (eq:∀w,F w=G w) (P:A→Prop)
    (good:∀(v:CoinField l),G (List.ofFn v)≠none→∃u,G (List.ofFn v)=some (some u) ∧ P u):
    ∀(v:CoinField k),F (List.ofFn v)≠none→∃u,F (List.ofFn v)=some (some u) ∧ P u:=by
  subst l
  rw [funext eq]
  exact good
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (ps:List (ActualPage H h n)) (bits:Word) (i:Fin ps.length)
set_option quotPrecheck false
local notation "f" => fieldRun (deckWidth ps) (deckRun ps (physicalSubmit bits)) i
set_option linter.unusedSectionVars false
theorem positive_valid_all (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r))
    (pred:WireOffer DiskFrame→Prop)
    (valid:∀(v:CoinField m.regs.fairBits)(u:WireOffer DiskFrame),
      (m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u)→pred u):
    ∀(v:CoinField (deckWidth ps i).1)(u:WireOffer DiskFrame),(f v).1=some (some u)→pred u:=by
  let F : Word→Guarded (WireOffer DiskFrame):=fun w=>(deckRun ps (physicalSubmit bits) i w).1
  let G : Word→Guarded (WireOffer DiskFrame):=fun w=>(m.tryPositive r w (m.storedSubmit bits)).1
  have equal (w:Word):F w=G w:=by
    change (deckRun ps (physicalSubmit bits) i w).1=_
    rw [deckRun_read]
    simp only [printedRun,physicalSubmit,yes,G]
  exact @transport_valid (deckWidth ps i).1 m.regs.fairBits (WireOffer DiskFrame)
    (positive_width ps i m r yes) F G equal pred valid

theorem positive_good_all (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r))
    (pred:WireOffer DiskFrame→Prop)
    (good:∀(v:CoinField m.regs.fairBits),(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1≠none→
      ∃u,(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u) ∧ pred u):
    ∀(v:CoinField (deckWidth ps i).1),(f v).1≠none→∃u,(f v).1=some (some u) ∧ pred u:=by
  let F : Word→Guarded (WireOffer DiskFrame):=fun w=>(deckRun ps (physicalSubmit bits) i w).1
  let G : Word→Guarded (WireOffer DiskFrame):=fun w=>(m.tryPositive r w (m.storedSubmit bits)).1
  have equal (w:Word):F w=G w:=by
    change (deckRun ps (physicalSubmit bits) i w).1=_
    rw [deckRun_read]
    simp only [printedRun,physicalSubmit,yes,G]
  exact @transport_good (deckWidth ps i).1 m.regs.fairBits (WireOffer DiskFrame)
    (positive_width ps i m r yes) F G equal pred good
#print axioms positive_valid_all
#print axioms positive_good_all
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
