import KiwiLean.R412.SearchTapeGraphMachine
import KiwiLean.R412.SearchStaticPhysicalCapacity
import KiwiLean.R412.SearchStaticJointOrdered
import KiwiLean.R412.SearchStaticJointCost
/-! Preparation plus every indexed fair-packet allocation are bounded
uniformly on the original raw binary input, including absent pages and
the cost of walking the input's complete heterogeneous catalogue. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter
variable {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
theorem bare_total_count (h n:ℕ) (bits:Word) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected):
    (bareCode H h n bits L len hn con).1.length≤(n+2)^degree h*scriptBound h:=by
  let o:=firstVertex n hn
  have E:=congrArg List.length (bareCode_original H h n bits L len hn con)
  simp only [List.length_map] at E
  have A:=(stock_and_scripts (h:=h) o (List.finRange n) List.mem_finRange
    (by simp only [List.length_finRange,Fintype.card_fin])).2
  rw [E];simpa only [Fintype.card_fin] using A

theorem initial_uniform (h:ℕ):∃k:ℕ,∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)
    (len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
    let pages:=(bareCode H h n bits L len hn con).1
    let B:=(n+2)^k
    (machineOpen H h n bits L len hn con).2≤B ∧ pages.length≤B ∧ ∀i,(deckWidth pages i).1+(deckWidth pages i).2≤B:=by
  obtain ⟨a,P⟩:=bareCode_polynomial H h
  obtain ⟨b,R⟩:=bareCode_coin_capacity (V:=V) (E:=E) h
  let v:=Growing.source (id:ℕ→ℕ)
  let c:Growing (id:ℕ→ℕ):=⟨fun _=>scriptBound h,VisitGrowth.const _⟩
  let size:=(v+2)^(degree h)*c
  let setupBill:=(3*size+1)*(size+2)+8*(size+1)^2+size*(size+3)+5
  let fetch:=3+size*(2*size+4)
  let start:=(v+2)^a+setupBill+5
  let call:=fetch+(v+2)^b+6
  obtain ⟨k,cap⟩:=(start+size+call).bound
  refine ⟨k,?_⟩;intro n bits L len hn con pages B
  have C:pages.length≤size.read n:=bare_total_count H h n bits L len hn con
  have openTime:(machineOpen H h n bits L len hn con).2≤start.read n:=by
    let initReceipt:=initialRefs_spec pages
    have setupBound:(initialRefs pages).2≤setupBill.read n:=initReceipt.2.trans (by
      change _≤(3*size.read n+1)*(size.read n+2)+8*(size.read n+1)^2+size.read n*(size.read n+3)+5
      gcongr)
    exact Nat.add_le_add_right (Nat.add_le_add (P n bits L len hn con) setupBound) 5
  have K:start.read n+size.read n+call.read n≤B:=cap n
  refine ⟨openTime.trans (by omega),C.trans (by omega),?_⟩
  intro i
  have Q:refBill pages.length≤fetch.read n:=by change 3+pages.length*(2*pages.length+4)≤3+size.read n*(2*size.read n+4);gcongr
  let p:=pages[i]
  have A:(printedWidth p).1+(printedWidth p).2≤(n+2)^b+3:=by
    rcases F:p.2 with _|⟨u,raw⟩
    · simp [printedWidth,F]
    have T:=R H n bits L len hn con p (List.getElem_mem ..) u raw F
    simp only [printedWidth,F];omega
  have O:(deckWidth pages i).1=(printedWidth p).1:=deckWidth_read pages i
  have T:(deckWidth pages i).2≤refBill pages.length+(printedWidth p).2+3:=deckWidth_toll pages i
  have J:(deckWidth pages i).1+(deckWidth pages i).2≤call.read n:=by
    change _≤fetch.read n+(n+2)^b+6
    rw [O]
    omega
  exact J.trans (by omega)
#print axioms bare_total_count
#print axioms initial_uniform
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
