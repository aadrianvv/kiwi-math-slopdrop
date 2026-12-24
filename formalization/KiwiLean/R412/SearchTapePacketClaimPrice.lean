import KiwiLean.R412.SearchTapePageLawTypes
set_option autoImplicit false
set_option maxHeartbeats 130000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable [DecidableEq E]
variable {z:SerialCell h (Fin n)} {s:z.2.key.Script}
variable (bits:Word) (m:PageMeta H z s) (r:List RawLine) (C:Code (Fin n) H)
theorem pageClaim_price (law:PageClaims bits m r C) (K:ℝ) (good:C.Wins (flatAdj bits) K):
    ∀(v:CoinField m.regs.fairBits),(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1≠none→
      ∃u,(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u) ∧ (u.2.read:ℝ)≤K:=
  by
    have same:(‹DecidableEq E›:DecidableEq E)=(fun a b=>Classical.propDecidable (a=b)):=Subsingleton.elim _ _
    have cv:@Code.Wins (Fin n) V E H (Fin.fintype n) (instDecidableEqFin n) ‹Fintype E›
        (fun a b=>Classical.propDecidable (a=b)) C (flatAdj bits) K := same ▸ good
    exact law.good K cv
#print axioms pageClaim_price
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
