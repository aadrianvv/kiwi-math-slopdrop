import KiwiLean.S0047.NarrowFlatContraction
import KiwiLean.S0047.NarrowLayoutMasks
import KiwiLean.S0047.NarrowPhysicalTransport
/-! Genuine both-sign cyclic constituents from a literal layout of the target
diagram's columns. Only integer margins and the prescribed hook slots remain. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Matrix Finset Slonim
open scoped BigOperators Classical

theorem signed_tableau_layout {m j d:ℕ} (jp:0<j) (dim:d+j=m) {μ:YoungDiagram}
    (t:Tableau (staircase m).card μ)
    (F:Fin μ.transpose.transpose.rowLens.length→Finset (Fin d))
    (U:Fin μ.transpose.transpose.rowLens.length→Finset (Fin j))
    (he:∀k,(F k).card+(U k).card=μ.transpose.transpose.rowLens.get k)
    (rmax:∀k,(U k).card<j)
    (topcount:∀c,(univ.filter (fun k=>c∈U k)).card=m-c.val)
    (counts:∀c:Fin (d+j),slotDemand (fun k=>(F k).card) (fun k=>slotColor (F k)) (fun p:Fin j=>m-p.val) c=c.val+1)
    (k₀:Fin μ.transpose.transpose.rowLens.length)
    (lo:Fin j↪Fin (F k₀).card) (lob:∀i,(slotColor (F k₀) (lo i)).val<j):
    ∀p:Bool,HasSignedCyclic t p:=by
  let θ:=μ.transpose
  let rs:=θ.transpose.rowLens
  let a:=fun k=>(F k).card
  let r:=fun k=>(U k).card
  let f:=fun k=>slotColor (F k)
  let v:=fun k=>a k+r k
  let e:=placeIndex rs v he
  let φ:Fin (d+j)→ℝ:=fun x=>(x.val:ℝ)
  let A:=φ∘upperCode d
  let N:=flatWeights a r e A f
  let T:=upperSlots a r e
  let s:=columnTableau θ
  let u:Fin j↪Fin rs.sum :=
    ⟨fun i=>e ⟨k₀,Fin.castAdd (r k₀) (lo i)⟩,by
     intro i l eq
     have H:=e.injective eq
     have G:(lo i).val=(lo l).val:=congrArg (fun x:Σc,Fin (v c)=>x.2.val) H
     exact lo.injective (Fin.ext G)⟩
  have size:rs.sum=(staircase m).card:=by
    have H:=Fintype.card_congr t
    simpa [rs,θ] using H.symm
  have alph:d+j=(staircase m).colLen 0:=by simpa [staircase_colLen] using dim
  let L:=fun i:Fin (θ.colLen 0)=>powerLetters φ i.val
  apply signed_of_raw_layout size alph t s L N u T k₀.val
  · apply Set.disjoint_left.mpr;rintro x ⟨i,rfl⟩;exact lowerSlot a r e k₀ (lo i)
  · intro i;exact place_col θ v he k₀ (Fin.castAdd (r k₀) (lo i))
  · intro i c nz
    have H:gateWeight a r A f k₀ (Fin.castAdd (r k₀) (lo i)) c≠0:=by
      have E:=congrArg (fun x:Σc,Fin (v c)=>gateWeight a r A f x.1 x.2 c≠0) (e.symm_apply_apply ⟨k₀,Fin.castAdd (r k₀) (lo i)⟩)
      exact E.mp nz
    rw [fixedGate a r A f k₀ (lo i) c H]
    exact lob i
  · intro i no c nz
    have H:=lowerGate_below a r e A f i no c nz
    omega
  · exact repeated_free_weight a r e jp A f rmax
  · intro w hw
    obtain ⟨seed,mono,content⟩:=genuine_content U (fun p:Fin j=>m-p.val) topcount
    have hs:StrictMono φ:=by intro i l h;change (i.val:ℝ)<(l.val:ℝ);exact_mod_cast (show i.val<l.val from h)
    exact flag_projection_pair θ a r he f (fun k=>slot_mono _) _ ⟨seed,content⟩ (fun k=>(mono k).injective)
      φ hs w (fun c=>(hw c).trans (counts c).symm)

#print axioms signed_tableau_layout
end
end KiwiLean.S0047.NarrowGate
