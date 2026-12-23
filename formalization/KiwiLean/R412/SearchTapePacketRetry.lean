import KiwiLean.R412.SearchTapeDispatchRows
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
private theorem transport_retry {k l:ℕ} {A:Type} (e:k=l)
    (F G:Word→Guarded A) (eq:∀w,F w=G w)
    (bound:prob (fun v:CoinField l=>G (List.ofFn v)=none)≤7/8):
    prob (fun v:CoinField k=>F (List.ofFn v)=none)≤7/8:=by
  subst l
  have p:F=G:=funext eq
  exact p.symm ▸ bound
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (ps:List (ActualPage H h n)) (bits:Word) (i:Fin ps.length)
set_option quotPrecheck false
attribute [local irreducible] sourceScan copyU
local notation "call" => fieldRun (deckWidth ps) (deckRun ps (physicalSubmit bits)) i
theorem positive_retry (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r))
    (bound:prob (fun v:CoinField m.regs.fairBits=>(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=none)≤7/8):
    prob (fun v=>(call v).1=none)≤7/8:=by
  let F : Word→Guarded (WireOffer DiskFrame):=fun w=>(deckRun ps (physicalSubmit bits) i w).1
  let G : Word→Guarded (WireOffer DiskFrame):=fun w=>(m.tryPositive r w (m.storedSubmit bits)).1
  have equal (w:Word):F w=G w:=by
    change (deckRun ps (physicalSubmit bits) i w).1=_
    rw [deckRun_read]
    simp only [printedRun,physicalSubmit,yes,G]
  exact @transport_retry (deckWidth ps i).1 m.regs.fairBits (WireOffer DiskFrame)
    (positive_width ps i m r yes) F G equal bound

#print axioms positive_retry
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
