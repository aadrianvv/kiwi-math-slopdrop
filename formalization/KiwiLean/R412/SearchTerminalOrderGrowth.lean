import KiwiLean.R412.SearchTerminalLaneGrowth

/-! Uniform order-stage polynomial, including the actual finite search
through the original printed names and the measured occupied-key lane. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem screen_growth (f j : ℕ) {n e l M slots cap w W K : α→ℕ}
    (hn : VisitGrowth s n) (he : VisitGrowth s e) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hs : VisitGrowth s slots) (hc : VisitGrowth s cap) (hw : VisitGrowth s w)
    (hW : VisitGrowth s W) (hK : VisitGrowth s K) :
    VisitGrowth s (fun i=>screenWidth f (W i) (l i) (M i) (slots i)) ∧
    VisitGrowth s (fun i=>screenCandidateBill f j (e i) (W i) (K i) (n i) (l i) (M i) (slots i) (cap i) (w i)) ∧
    VisitGrowth s (fun i=>screenDataBill (cap i) (w i) (W i) (K i)) := by
  have H:=chartFull_growth hn he hl hM hs hW hK
  have L:=localSignal_growth hW hK
  have C:=candidateUniform_growth f j he (H.1.add (VisitGrowth.const 1)) H.2 L.1 L.2
  have B:=candidateWidth_growth f (H.1.add (VisitGrowth.const 1))
  have J:VisitGrowth s (fun i=>2*K i+2):=((VisitGrowth.const 2).mul hK).add (VisitGrowth.const 2)
  have S₄:=stage_growth hW J 4
  have F:VisitGrowth s (fun i=>(3*cap i+1)*(w i+1)):=
    (((VisitGrowth.const 3).mul hc).add (VisitGrowth.const 1)).mul (hw.add (VisitGrowth.const 1))
  exact ⟨(ConstantCost.growthMax B L.1).add (VisitGrowth.const 3),
    (((C.add L.2).add (VisitGrowth.const 3)).add F).add (VisitGrowth.const 7),
    (((F.add (VisitGrowth.const 4)).add ((VisitGrowth.const 2).mul hK)).add S₄.2).add (VisitGrowth.const 6)⟩

theorem display_growth {e w k l : α→ℕ} (he : VisitGrowth s e) (hw : VisitGrowth s w)
    (hk : VisitGrowth s k) (hl : VisitGrowth s l) :
    VisitGrowth s (fun i=>displayBill (e i) (w i) (k i) (l i)) := by
  have S:=stage_growth hw hk 2
  have G:VisitGrowth s (fun i=>1+e i*(k i+3)):=(VisitGrowth.const 1).add (he.mul (hk.add (VisitGrowth.const 3)))
  exact ((((G.add hl).add ((VisitGrowth.const 2).mul hk)).add S.2).add he).add (VisitGrowth.const 5)

theorem order_budget_growth (f j : ℕ) {n e l M slots cap w W K D rows picks tests Wscale Kscale : α→ℕ}
    (hn : VisitGrowth s n) (he : VisitGrowth s e) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hs : VisitGrowth s slots) (hc : VisitGrowth s cap) (hw : VisitGrowth s w)
    (hW : VisitGrowth s W) (hK : VisitGrowth s K) (hD : VisitGrowth s D)
    (hr : VisitGrowth s rows) (hp : VisitGrowth s picks) (ht : VisitGrowth s tests)
    (hsw : VisitGrowth s Wscale) (hsk : VisitGrowth s Kscale) :
    let U:=fun i=>screenWidth f (W i) (l i) (M i) (slots i)
    let T:=fun i=>localSignalCost (W i) (K i)+1
    let C:=fun i=>screenCandidateBill f j (e i) (W i) (K i) (n i) (l i) (M i) (slots i) (cap i) (w i)
    let F:=fun i=>screenDataBill (cap i) (w i) (W i) (K i)
    let V:=fun i=>max (stageW (U i) 2) (Wscale i)+6
    let L:=fun i=>max (displayBill (e i) (U i) (T i) (1+picks i*(C i+2)+tests i*(F i+2)+5)) (Kscale i)
    VisitGrowth s (fun i=>laneBill (n i) (rows i) (rows i) (V i) (L i) (D i)+L i) := by
  dsimp only
  let U:=fun i=>screenWidth f (W i) (l i) (M i) (slots i)
  let T:=fun i=>localSignalCost (W i) (K i)+1
  let C:=fun i=>screenCandidateBill f j (e i) (W i) (K i) (n i) (l i) (M i) (slots i) (cap i) (w i)
  let F:=fun i=>screenDataBill (cap i) (w i) (W i) (K i)
  let V:=fun i=>max (stageW (U i) 2) (Wscale i)+6
  let L:=fun i=>max (displayBill (e i) (U i) (T i) (1+picks i*(C i+2)+tests i*(F i+2)+5)) (Kscale i)
  have H:=screen_growth f j hn he hl hM hs hc hw hW hK
  have U₀:VisitGrowth s U:=H.1
  have T₀:VisitGrowth s T:=(localSignal_growth hW hK).2.add (VisitGrowth.const 1)
  have C₀:VisitGrowth s C:=H.2.1
  have F₀:VisitGrowth s F:=H.2.2
  have V₀:VisitGrowth s V:=(ConstantCost.growthMax (stage_growth U₀ (VisitGrowth.const 0) 2).1 hsw).add (VisitGrowth.const 6)
  have J:VisitGrowth s (fun i=>1+picks i*(C i+2)+tests i*(F i+2)+5):=
    (((VisitGrowth.const 1).add (hp.mul (C₀.add (VisitGrowth.const 2)))).add (ht.mul (F₀.add (VisitGrowth.const 2)))).add (VisitGrowth.const 5)
  have L₀:VisitGrowth s L:=ConstantCost.growthMax (display_growth he U₀ T₀ J) hsk
  exact (lane_growth hn hr hr V₀ L₀ hD).add L₀

#print axioms order_budget_growth
end KiwiLean.R412.BitWork
