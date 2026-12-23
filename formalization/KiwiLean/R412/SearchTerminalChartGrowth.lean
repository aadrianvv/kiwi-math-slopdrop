import KiwiLean.R412.SearchTerminalShareGrowth
import KiwiLean.R412.SearchTerminalChartUniformCost

/-! The bit capacity and work of actual chart coordinates are uniform
polynomials even when the dyadic level or number of tested slots grows.
Only the number of literal arithmetic stages is fixed. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem inv_growth {a : α→ℕ} (ha : VisitGrowth s a) :
    VisitGrowth s (fun i=>invBill (a i)):=((VisitGrowth.const 500).mul ((ha.add (VisitGrowth.const 2)).pow 3)).add (VisitGrowth.const 3)

theorem qu_growth {a : α→ℕ} (ha : VisitGrowth s a) :
    VisitGrowth s (fun i=>qUnit (a i)):=(VisitGrowth.const 40000).mul ((ha.add (VisitGrowth.const 2)).pow 3)

theorem intTape_growth {a b : α→ℕ} (ha : VisitGrowth s a) (hb : VisitGrowth s b) :
    VisitGrowth s (fun i=>intTapeBill (a i) (b i)) := by
  have K:=inv_growth (ha.add (VisitGrowth.const 1))
  have J:VisitGrowth s (fun i=>1+a i*(25*(a i+3)+4)) :=
    (VisitGrowth.const 1).add (ha.mul (((VisitGrowth.const 25).mul (ha.add (VisitGrowth.const 3))).add (VisitGrowth.const 4)))
  exact ((hb.add J).add K).add (VisitGrowth.const 3)

theorem capOutput_growth {l M : α→ℕ} (hl : VisitGrowth s l) (hM : VisitGrowth s M) :
    VisitGrowth s (fun i=>capOutputW (l i) (M i)) ∧ VisitGrowth s (fun i=>capOutputK (l i) (M i)) := by
  let W:=fun i=>capInputW (l i) (M i)
  let K:=fun i=>capInputK (l i) (M i)
  have Wg:VisitGrowth s W:=(hl.add hM).add (VisitGrowth.const 8)
  have Kg:VisitGrowth s K:=((((hl.add hM).add (VisitGrowth.const 9)).add (intTape_growth hM (VisitGrowth.const 1))).add
      (inv_growth (hl.add (VisitGrowth.const 4)))).add (VisitGrowth.const 5)
  have H := stage_growth Wg Kg 1
  have WG:VisitGrowth s (fun i=>growW (W i)):=H.1
  have KG:VisitGrowth s (fun i=>growK (W i) (K i)):=H.2
  have J:VisitGrowth s (fun i=>quotCap (growW (W i))):=((inv_growth WG).add (qu_growth (WG.add (VisitGrowth.const 1)))).add (VisitGrowth.const 3)
  exact ⟨((VisitGrowth.const 3).mul (WG.add (VisitGrowth.const 1))).add (VisitGrowth.const 1),
    ((Kg.add KG).add J).add (VisitGrowth.const 3)⟩

theorem noise_growth {n w k : α→ℕ} (hn : VisitGrowth s n) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>terminalNoiseTermBill (n i) (w i) (k i)) := by
  have C:=terminalCompare_growth hw
  have P:VisitGrowth s (fun i=>2+n i*(2*k i+terminalCompareBill (w i)+7)) :=
    (VisitGrowth.const 2).add (hn.mul ((((VisitGrowth.const 2).mul hk).add C).add (VisitGrowth.const 7)))
  exact (((((VisitGrowth.const 4).mul hk).add P).add (inv_growth hw)).add
    (qu_growth (hw.add (VisitGrowth.const 1)))).add (VisitGrowth.const 7)

theorem mixed_growth {n e l M p w k : α→ℕ}
    (hn : VisitGrowth s n) (he : VisitGrowth s e) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hp : VisitGrowth s p) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>chartMixedWidth (w i) (l i) (M i) (p i)) ∧
    VisitGrowth s (fun i=>chartMixedCost (k i) (w i) (n i) (e i) (l i) (M i) (p i)) := by
  have H:=capOutput_growth hl hM
  have J:VisitGrowth s (fun i=>2*k i+2):=((VisitGrowth.const 2).mul hk).add (VisitGrowth.const 2)
  have s₅:=stage_growth hw J 5
  let W:=fun i=>chartNoiseW (w i) (l i) (M i)
  let K:=fun i=>chartNoiseK (k i) (n i) (e i) (l i) (M i)
  have Wg:VisitGrowth s W:=ConstantCost.growthMax hw H.1
  have KK:VisitGrowth s (fun i=>2*k i+n i+e i+5):=((((VisitGrowth.const 2).mul hk).add hn).add he).add (VisitGrowth.const 5)
  have Kg:VisitGrowth s K:=ConstantCost.growthMax H.2 KK
  have D:VisitGrowth s (fun i=>3*(W i+1)+2):=((VisitGrowth.const 3).mul (Wg.add (VisitGrowth.const 1))).add (VisitGrowth.const 2)
  exact ⟨ConstantCost.growthMax s₅.1 (pathWidth_growth D hp),
    ConstantCost.growthMax s₅.2 (crowdedSum_growth hp D (noise_growth hn Wg Kg) (VisitGrowth.const 1))⟩

theorem chartFull_growth {n e l M p w k : α→ℕ}
    (hn : VisitGrowth s n) (he : VisitGrowth s e) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hp : VisitGrowth s p) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>chartFullWidth (w i) (l i) (M i) (p i)) ∧
    VisitGrowth s (fun i=>chartFullCost (k i) (w i) (n i) (e i) (l i) (M i) (p i)) := by
  have C:=mixed_growth hn he hl hM hp hw hk
  have J:VisitGrowth s (fun i=>2*k i+2):=((VisitGrowth.const 2).mul hk).add (VisitGrowth.const 2)
  have s₅:=stage_growth hw J 5
  have s₃:=stage_growth (C.1.add (VisitGrowth.const 3)) (C.2.add hk) 3
  exact ⟨(ConstantCost.growthMax s₅.1 s₃.1).add (VisitGrowth.const 3),
    ((ConstantCost.growthMax s₅.2 ((s₃.2.add hk).add (VisitGrowth.const 3))).add hk).add (VisitGrowth.const 3)⟩

#print axioms chartFull_growth
end KiwiLean.R412.BitWork
