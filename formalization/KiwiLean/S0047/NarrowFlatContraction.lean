import KiwiLean.S0047.NarrowFullWordContraction
import KiwiLean.S0047.NarrowSlotCoordinates
import KiwiLean.S0047.NarrowIndexedContent
/-! Deliver the positive alternating-column sum as a nonzero dot product against
the literal complex polytabloid and orbit projection. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns Slonim Matrix Finset
open scoped BigOperators Classical

theorem cast_det {x y:ℕ} (h:x=y) (f:Fin y→ℝ):
    (vandermonde (f∘finCongr h)).det=(vandermonde f).det:=by subst y;rfl

theorem flat_count {K:Type*} [Fintype K] {v:K→ℕ} {n l:ℕ} (e:(Σk,Fin (v k))≃Fin n)
    (w:Fin n→Fin l) (c:Fin l):countWord w c=totalTopCount v ((unflatten e) w) c:=by
  rw [countWord_sum,reindex_sum e];rfl

def flatWeights {K:Type*} {n d j:ℕ} (a r:K→ℕ) (e:(Σk,Fin (a k+r k))≃Fin n)
    (A:Fin j→ℝ) (f:ColWord a d) (i:Fin n) (c:Fin (d+j)):ℝ:=
  gateWeight a r A f (e.symm i).1 (e.symm i).2 c

theorem flat_product {K:Type*} [Fintype K] {n d j:ℕ} (a r:K→ℕ) (e:(Σk,Fin (a k+r k))≃Fin n)
    (A:Fin j→ℝ) (f:ColWord a d) (w:Fin n→Fin (d+j)):
    (∏i, flatWeights a r e A f i (w i))=wordWeight a r A f ((unflatten e) w):=by
  rw [reindex_prod e]
  apply prod_congr rfl;intro k _;apply prod_congr rfl;intro i _
  exact congrArg (fun x:Σl,Fin (a l+r l)=>gateWeight a r A f x.1 x.2 (w (e ⟨k,i⟩))) (e.symm_apply_apply ⟨k,i⟩)

theorem literal_column_det {rs:List ℕ} (v:Fin rs.length→ℕ) (h:∀k,v k=rs.get k)
    {l:ℕ} (φ:Fin l→ℝ) (w:Fin rs.sum→Fin l) (k):
    (vandermonde (fun i=>φ (w (slot rs k i)))).det=(vandermonde (φ∘((unflatten (placeIndex rs v h)) w k))).det:=by
  symm
  exact cast_det (h k) (fun i=>φ (w (slot rs k i)))

theorem flag_projection_pair {d j:ℕ} (θ:YoungDiagram)
    (a r:Fin θ.transpose.rowLens.length→ℕ) (h:∀k,a k+r k=θ.transpose.rowLens.get k)
    (f:ColWord a d) (hf:∀k,StrictMono (f k)) (b:Fin j→ℕ) (u₀:TopFamily r b) (hu:∀k,Function.Injective (u₀.val k))
    (φ:Fin (d+j)→ℝ) (hφ:StrictMono φ) (w₀:Fin θ.transpose.rowLens.sum→Fin (d+j))
    (mc:∀c,countWord w₀ c=slotDemand a f b c):
    let e:=placeIndex θ.transpose.rowLens (fun k=>a k+r k) h
    let N:=flatWeights a r e (φ∘upperCode d) f
    dotProduct (wordMap (fun i c=>powerLetters φ i.val c) (polytabloid (columnTableau θ)))
      (orbitProjection w₀ (pure (fun i c=>(N i c:ℂ))))≠0:=by
  intro e N
  let eval:=fun w:ColWord (fun k=>a k+r k) (d+j)=>if ∀c,totalTopCount _ w c=slotDemand a f b c then
       wordWeight a r (φ∘upperCode d) f w*(∏k,(vandermonde (φ∘w k)).det) else 0
  have P:0<∑w,eval w:=whole_word_flag_positive a r φ hφ f hf b u₀ hu
  have terms (w:Fin θ.transpose.rowLens.sum→Fin (d+j)):
      wordMap (fun i c=>powerLetters φ i.val c) (polytabloid (columnTableau θ)) w*
        orbitProjection w₀ (pure (fun i c=>(N i c:ℂ))) w = (eval ((unflatten e) w):ℂ):=by
    rw [flag_polytabloid_value]
    have check:wordOrbit w₀ w ↔ ∀c,totalTopCount _ ((unflatten e) w) c=slotDemand a f b c:=by
      rw [wordOrbit_counts];simp_rw [mc,flat_count e w]
    have factor (k): (vandermonde (fun i=>φ (w (slot θ.transpose.rowLens k i)))).det=(vandermonde (φ∘((unflatten e) w k))).det:=
      literal_column_det _ h φ w k
    simp_rw [factor]
    change _*(if wordOrbit w₀ w then ∏i,(N i (w i):ℂ) else 0)=_
    by_cases ok:wordOrbit w₀ w
    · have yes:=check.mp ok
      rw [ite_eq_left ok];dsimp only [eval];rw [ite_eq_left yes]
      rw [←flat_product a r e (φ∘upperCode d) f w]
      push_cast;change _*_= _*_;ring
    · have no:=fun hh=>ok (check.mpr hh)
      rw [ite_eq_right ok];dsimp only [eval];rw [ite_eq_right no];simp
  unfold dotProduct
  simp_rw [terms]
  rw [(unflatten e).sum_comp (fun w=>(eval w:ℂ)),←Complex.ofReal_sum]
  exact_mod_cast P.ne'

#print axioms flag_projection_pair
end
end KiwiLean.S0047.NarrowGate
