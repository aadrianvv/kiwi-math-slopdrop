import KiwiLean.R412.SearchTapeAllFieldFees
import KiwiLean.R412.SearchTapeGraphExit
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
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
def hostCharge (_H:Diagram V E):ℕ:=100*(1+Fintype.card V+Fintype.card E)^2
def GraphClaim (H:Diagram V E) (K:ℕ) : Prop :=
  ∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
    let h:=hostCharge H;let G:=sourceGraph n bits L
    let start:=machineOpen H h n bits L len hn con
    let pages:=start.1.pages
    Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
    (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
      (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
    ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
      ∃p,machineAnswer bits pages t history=some(some p) ∧
        (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
        (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31
theorem physical_closure (H:Diagram V E) (hh:H.Whole) (raw:AllReceipts H (hostCharge H)) (J:ℕ)
    (charged:AllSendFees H (hostCharge H) J):∃K:ℕ,GraphClaim H K:=by
  let h:=hostCharge H
  obtain ⟨i,I⟩:=initial_uniform H h
  obtain ⟨p,P⟩:=all_field_fees h J charged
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
  obtain ⟨retry,valid,win⟩:=bare_packet_laws bits hh L len hn con raw
  have widths (j:Fin pages.length):(width j).1≤U.read n ∧ (width j).2≤U.read n:=by
    have q:(width j).1+(width j).2≤U.read n:=st.2.2 j;omega
  obtain ⟨_,tail,c,E,price⟩:=machine_exit_cost bits pages bound (U.read n) (R.read n) (U.read n)
    widths sized budget retry
  have lapCap:rawLapBill pages.length bound (U.read n) (R.read n) (U.read n)≤lap.read n:=by
    change 1+pages.length*(U.read n+(2+3*U.read n)+R.read n+6)+
      (1+pages.length*(40000*(bound+2)^3+5*(3*bound+2)+16))+pages.length*U.read n+4≤
      1+U.read n*(U.read n+(2+3*U.read n)+R.read n+6)+
      (1+U.read n*(40000*(W.read n+2)^3+5*(3*W.read n+2)+16))+U.read n*U.read n+4
    gcongr
  have startCap:start.2≤U.read n:=st.1
  have liveC:(rawLapBill pages.length bound (U.read n) (R.read n) (U.read n)+4)*(8*pages.length)≤
      (lap.read n+4)*(8*U.read n):=by gcongr
  change Filter.Tendsto _ _ _ ∧ (∃x:ℝ,HasSum _ x ∧ (start.2:ℝ)+x≤_) ∧ _
  refine ⟨tail,⟨c,E,?_⟩,?_⟩
  · have mc:c≤((lap.read n+4)*(8*U.read n):ℕ):=price.trans (by exact_mod_cast liveC)
    exact (add_le_add (by exact_mod_cast startCap) mc).trans (by exact_mod_cast Hk n)
  intro t u stop
  have yes:flatAnswer width run t u≠none:=(machineAnswer_flat bits pages t u) ▸ stop
  obtain ⟨p,hp,truth,near⟩:=flatAnswer_quality width run bound sized (fun disk q=>(disk.interpret n).Valid H G q)
    valid (2*price h*H.optimum G*Real.log (2*(n:ℝ))^31) win t u yes
  letI : Nontrivial (Fin n):=Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Fintype.card_fin] using hn)
  have attained:=truth.admits
  have lower:BddBelow {c|H.Admits G c}:=⟨1,fun _ test=>Diagram.Admits.one_le test con⟩
  exact ⟨p,(machineAnswer_flat bits pages t u).trans hp,truth,attained,csInf_le lower attained,near⟩
#print axioms physical_closure
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
