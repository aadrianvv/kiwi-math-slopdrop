import KiwiLean.R412.SearchTapeDispatchRows
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid Stretch.Cone.Run
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem read_fee_at {ps:List (ActualPage H h n)} (bits:Word) (i:Fin ps.length)
    (b:CoinField (deckWidth ps i).1) (k:ℕ)
    (pay:∀(m:PageMeta H ps[i].1.1 ps[i].1.2.1)(raw:List RawLine),ps[i].2=some (m,raw) →
      ∀v:CoinField m.regs.fairBits,(m.tryPositive raw (List.ofFn v) (m.storedSubmit bits)).2 ≤ k):
    (printedRun (physicalSubmit bits) ps[i] (List.ofFn b)).2 ≤ k+3:=by
  rcases Q:ps[i].2 with _|⟨imageV,raw⟩
  · simp only [printedRun,Q];omega
  let v:=alignCoins (positive_width ps i imageV raw Q) b
  have B:=pay imageV raw Q v
  simpa only [printedRun,physicalSubmit,Q,v,alignBits] using Nat.add_le_add_right B 3

#print axioms read_fee_at
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
