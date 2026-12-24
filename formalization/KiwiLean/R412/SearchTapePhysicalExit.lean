import KiwiLean.R412.SearchTapePhysicalFunded
import KiwiLean.R412.SearchTapePhysicalQuality
import KiwiLean.R412.SearchTapeGraphClaim
import KiwiLean.R412.SearchTapeGraphSetupCost
import KiwiLean.R412.SearchTapeFlatPrize
import KiwiLean.R412.SearchTapeGraphExit
import KiwiLean.R412.SearchTapePacketClaims
import KiwiLean.R412.SearchTapeAllArchiveWidths
import KiwiLean.R412.SearchTapeGraphHistory
import KiwiLean.R412.GuessApproximation
/-! Final physical-program composition. `GraphClaim` concerns the
actual retained state, raw adjacency square, flat fair tape, signed
path/length output and sum of its live bit charges. Static computation
occurs once, before the random experiment, even if it immediately
stops on the first sweep. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 220000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
attribute [local irreducible] bareCode sourceScan copyU Code.Wins PageMeta.tryPositive Fintype.card Executable.stock
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
theorem physical_exit_claim (H:Diagram V E) (hh:H.Whole) (raw:OriginalClaims H (hostCatalogueSize H))
    (charged:PhysicalFieldFees H (hostCatalogueSize H)):∃K:ℕ,GraphClaim H K:=by
  let h:=hostCatalogueSize H
  obtain ⟨i,I⟩:=initial_uniform H h
  obtain ⟨p,P⟩:=charged
  obtain ⟨a,A⟩:=archive_price_growth (H:=H) h
  let v:=Growing.source (id:ℕ→ℕ);let U:Growing (id:ℕ→ℕ):=(v+2)^i
  let R:Growing (id:ℕ→ℕ):=(v+2)^p;let W:Growing (id:ℕ→ℕ):=(v+2)^a
  let op:=U+(2+3*U)+R+6
  let unit:=Growing.constant 40000*(W+2)^3
  let lap:=1+U*op+(1+U*(unit+5*(3*W+2)+16))+U*U+4
  let bill:=U+(lap+4)*(8*U)
  obtain ⟨K,Hk⟩:=bill.bound
  refine ⟨K,?_⟩
  intro n bits L len hn con
  let G:=sourceGraph n bits L;let start:=machineOpen H h n bits L len hn con
  let pages:=(bareCode H h n bits L len hn con).1
  let width:=deckWidth pages;let run:=deckRun pages (physicalSubmit bits)
  have st:=I n bits L len hn con
  have count:pages.length≤U.read n:=st.2.1
  have budget:∀(j:Fin pages.length)(b:CoinField (width j).1),(fieldRun width run j b).2≤R.read n:=P n bits L len hn con
  let bound:=PageMeta.topPriceWidth H h n
  have wa:bound≤W.read n:=A n
  have sized:=all_fields_sized (H:=H) pages bits
  obtain ⟨retry,valid,win⟩:=packet_laws_of_claims bits hh L len hn con raw
  have widths (j:Fin pages.length):(width j).1≤U.read n ∧ (width j).2≤U.read n:=by
    have q:(width j).1+(width j).2≤U.read n:=st.2.2 j;omega
  have startCap:start.2≤U.read n:=st.1
  obtain ⟨tail,c,E,meanBound⟩:=physical_exit_funded bits pages start.2 (U.read n) (R.read n) (W.read n) bound
    startCap count wa widths sized budget retry
  change Filter.Tendsto _ _ _ ∧ (∃x:ℝ,HasSum _ x ∧ (start.2:ℝ)+x≤_) ∧ _
  refine ⟨tail,⟨c,E,?_⟩,?_⟩
  · have hb:U.read n+(fundedLap (U.read n) (R.read n) (W.read n)+4)*(8*U.read n)≤(n+2)^K:=Hk n
    exact meanBound.trans (by exact_mod_cast hb)
  let : Nontrivial (Fin n):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  exact physical_answer_quality bits pages G con bound (2*price h*H.optimum G*Real.log (2*(n:ℝ))^31) sized valid win
#print axioms physical_exit_claim
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
