import KiwiLean.R412.SearchFairSupply
import KiwiLean.R412.GuessSearch
import KiwiLean.R412.SearchTapeNamedValid
import KiwiLean.R412.SearchTapeOutputViews
import KiwiLean.R412.SearchTapeRestart

/-! Transfer not just an intermediate table but every final outcome of a
physical page: pending mass, soundness of the serialized proposal on the
original graph, and the genuine winning-price assertion for the same
random input. Distinct layouts are permitted; equality of their costs
comes from decoding the same rational word. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run PrivateGrid
variable {n w:ℕ} {Y E X F:Type} {H:Diagram Y E} [Fintype E] [DecidableEq E]
abbrev FrameCall (C:Code (Fin n) H) (g:Adj (Fin n)) (u:C.Tape) :=
  C.print.submit C.chart C.scales C.problem C.order C.bits C.base C.aux C.diagram C.vertex g C.includeV C.positive u
def CodeView (C:Code (Fin n) H) (i:(C.X⊕C.Z)≃X) (j:C.split.Gap≃F) (g:Adj (Fin n)) (u:C.Tape) :=
  (FrameCall C g u).map (Option.map (C.namedBox i j))
variable (C:Code (Fin n) H) (i:(C.X⊕C.Z)≃X) (j:C.split.Gap≃F) (g:Adj (Fin n))
    (roll:CoinField w≃C.Tape) (run:CoinField w→Guarded (DiskFrame×Fraction))
    (same:∀v,offerView n (run v)=CodeView C i j g (roll v))
include same
theorem page_retry_law : prob (fun v=>run v=none)≤7/8:=by
  have E:(fun v=>run v=none)=(fun v=>C.run g (roll v)=none):=by
    funext v
    have Q:=congrArg (fun z=>z=none) (same v)
    simpa only [offerView,CodeView,Routing.Code.run,Option.map_eq_none_iff] using Q
  rw [E,prob_transport roll (fun u=>C.run g u=none)]
  exact C.retry g

theorem page_win_law {K:ℝ} (win:C.Wins g K) (v:CoinField w) (live:run v≠none):
    ∃p,run v=some (some p) ∧ (p.2.read:ℝ)≤K:=by
  have E:=same v
  have lr:C.run g (roll v)≠none:=by
    have Q:=congrArg (fun z=>z=none) E
    simp only [CodeView,offerView,Routing.Code.run,Option.map_eq_none_iff] at Q ⊢
    intro bad
    exact live (Q.mpr (Option.map_eq_none_iff.mp bad))
  obtain ⟨p,hp,pBound⟩:=win (roll v) lr
  obtain ⟨s,hs,r⟩:=Option.map_eq_some_iff.mp hp
  obtain ⟨a,ha,ep⟩:=Option.map_eq_some_iff.mp r
  have O:FrameCall C g (roll v)=some (some a):=hs.trans (congrArg some ha)
  rw [show CodeView C i j g (roll v)=some (some (C.namedBox i j a)) by
    simp only [CodeView,O,Option.map_some]] at E
  obtain ⟨t,rt,pt⟩:=Option.map_eq_some_iff.mp E
  obtain ⟨b,bt,rb⟩:=Option.map_eq_some_iff.mp pt
  refine ⟨b,rt.trans (congrArg some bt),?_⟩
  have x:b.2.read=a.2:=congrArg Prod.snd rb
  have y:a.2=p.2:=congrArg Prod.snd ep
  have eq:b.2.read=p.2:=x.trans y
  rwa [eq]
theorem page_valid_law [Fintype X] [DecidableEq X] {G:SimpleGraph (Fin n)} (hg:Represents g G) (hc:G.Connected)
    (v:CoinField w) (p:DiskFrame×Fraction) (live:run v=some (some p)):
    (p.1.interpret n).Valid H G p.2.read:=by
  have E:=same v
  rw [live] at E
  obtain ⟨s,hs,r⟩:=Option.map_eq_some_iff.mp E.symm
  obtain ⟨a,ha,ep⟩:=Option.map_eq_some_iff.mp r
  have O:FrameCall C g (roll v)=some (some a):=hs.trans (congrArg some ha)
  let truth:=C.named_output_valid i j g hg hc (roll v) O
  have carry (x y:Proposal (Fin n)×ℚ) (e:x=y) (valid:x.1.Valid H G x.2):y.1.Valid H G y.2:=by
    subst y;exact valid
  exact carry _ _ ep truth
#print axioms page_retry_law
#print axioms page_win_law
#print axioms page_valid_law
end KiwiLean.R412.BitWork
