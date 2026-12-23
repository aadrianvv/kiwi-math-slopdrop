import KiwiLean.R412.SearchTapeGraphExit
import KiwiLean.R412.SearchTapeAllArchiveWidths
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (bits:Word) (pages:List (ActualPage H h n))
local notation "f" => fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits))
def fundedLap (U R W:ℕ):ℕ:=1+U*(U+(2+3*U)+R+6)+(1+U*(40000*(W+2)^3+5*(3*W+2)+16))+U*U+4
theorem physical_exit_funded (start U R W bound:ℕ)
    (setup:start≤U) (count:pages.length≤U) (wb:bound≤W)
    (widths:∀i,(deckWidth pages i).1≤U ∧ (deckWidth pages i).2≤U)
    (sized:∀i v,Sized bound (f i v).1) (budget:∀i v,(f i v).2≤R)
    (retry:∀i,prob (fun v=>(f i v).1=none)≤7/8):
    Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
    ∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
      (start:ℝ)+c≤(U+(fundedLap U R W+4)*(8*U):ℕ):=by
  obtain ⟨_,tail,c,E,meanBound⟩:=machine_exit_cost bits pages bound U R U widths sized budget retry
  have lapCap:rawLapBill pages.length bound U R U≤fundedLap U R W:=by
    change 1+pages.length*(U+(2+3*U)+R+6)+
      (1+pages.length*(40000*(bound+2)^3+5*(3*bound+2)+16))+pages.length*U+4≤
      1+U*(U+(2+3*U)+R+6)+(1+U*(40000*(W+2)^3+5*(3*W+2)+16))+U*U+4
    gcongr
  have liveC:(rawLapBill pages.length bound U R U+4)*(8*pages.length)≤
      (fundedLap U R W+4)*(8*U):=by gcongr
  have mc:c≤((fundedLap U R W+4)*(8*U):ℕ):=meanBound.trans (by exact_mod_cast liveC)
  have sa:(start:ℝ)≤(U:ℝ):=by exact_mod_cast setup
  exact ⟨tail,c,E,by exact_mod_cast add_le_add sa mc⟩
#print axioms physical_exit_funded
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
