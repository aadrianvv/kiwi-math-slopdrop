import KiwiLean.R404.Dec23NolinMinimumStart
/-! Classify the actual color words forced by the four real paths.
Up to cyclic order there are just two balanced four-arm words:
alternating or adjacent equal colors. No independence of arms.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

theorem tracked_relaxed_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s+1<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, (∃f:Fin j≃ι,∀i,w.val i=col (f i)) ∧ shiftConfig z ω ∈ relaxedEvent w s t := by
  let I:={q:Site|siteRadius q≤s}
  let O:={q:Site|siteRadius q<t}
  let V (i:Fin j):={q:Site|z+q∈W.region (e i)}
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have clip (i:Fin j):Crosses (G:=latticeWalkGraph) I O (V i) := by
    apply crop (a:=-z+W.source (e i)) (b:=-z+W.target (e i))
    · exact (eq _).trans_le (W.starts _)
    · change ¬siteRadius (-z+W.target (e i))<t
      rw [eq,W.ends];omega
    · exact fun _ h=>(show siteRadius _≤s from h).trans_lt (by omega)
    · intro a ha b edge
      change siteRadius b<t
      have := adjacent_siteRadius_le edge
      change siteRadius a≤s at ha
      omega
    · apply (W.walk (e i)).add_left (-z)
      intro q hq
      change z+(-z+q) ∈ W.region (e i)
      simpa only [add_neg_cancel_left] using hq
  choose x y inn out P simpP good using clip
  choose a aI ax using inn
  choose b bO yb using out
  have boundaries (i:Fin j) :
      (siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1) ∧
      siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t := by
    have hi:=good i (x i) (P i).start_mem_support
    have ho:=good i (y i) (P i).end_mem_support
    have al:siteRadius (a i)≤s := aI i
    have ol:¬siteRadius (b i)<t := bO i
    have xl:¬siteRadius (x i)≤s := hi.2.2
    have yl:siteRadius (y i)<t := ho.2.1
    have ei:=adjacent_siteRadius_le (ax i)
    have eo:=adjacent_siteRadius_le (yb i)
    exact ⟨⟨by omega,ax i,by omega⟩,by omega,yb i,by omega⟩
  let key(i:Fin j):=rimKey (2*s+1) (a i+x i)
  have mm(i:Fin j):siteRadius (a i+x i)=2*s+1 :=
    midpoint_layer (boundaries i).1.1 (boundaries i).1.2.2 (ax i)
  have ki : Injective key := by
    intro i k same
    have mids := rimKey_inj (2*s+1) (mm i) (mm k) same
    rcases midpoint_determines_edge (ax i) (ax k) mids with ⟨_,xx⟩|⟨bad,_⟩
    · by_contra ne
      have iS := (good i (x i) (P i).start_mem_support).1
      have kS := (good k (x k) (P k).start_mem_support).1
      exact Set.disjoint_left.mp (W.disjoint (e.injective.ne ne)) iS (xx.symm ▸ kS)
    · have h:siteRadius (a i)=siteRadius (x k):=congrArg siteRadius bad
      rw [(boundaries i).1.1,(boundaries k).1.2.2] at h;omega
  let orderPerm:=Tuple.sort key
  let w:Fin j→Bool:=fun i=>col (e (orderPerm i))
  have mixed (v:Bool) (h:∃i,col i=v):∃i,w i=v := by
    obtain ⟨i,hi⟩:=h
    exact ⟨orderPerm.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨orderPerm.trans e,fun _=>rfl⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    a:=a ∘ orderPerm, x:=x ∘ orderPerm,y:=y ∘ orderPerm,b:=b ∘ orderPerm
    first:=fun i=>(boundaries (orderPerm i)).1
    last:=fun i=>(boundaries (orderPerm i)).2
    order:=(Tuple.monotone_sort key).strictMono_of_injective (ki.comp orderPerm.injective)
    path:=fun i=>P (orderPerm i)
    simple:=fun i=>simpP (orderPerm i)
    disjoint:=?_,colored:=?_
    }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp
      (W.disjoint (e.injective.ne (orderPerm.injective.ne ne))) (good _ q hi).1 (good _ q hk).1
  · intro i q hq
    have g:=good (orderPerm i) q hq
    exact ⟨lt_of_not_ge g.2.2,g.2.1,color _ _ (W.colored _ g.1).1⟩


def checker : MixedWord 4:=⟨fun i=>decide (i.val%2=0),⟨0,rfl⟩,⟨1,rfl⟩⟩
def paired : MixedWord 4:=⟨fun i=>decide (i.val<2),⟨0,rfl⟩,⟨2,rfl⟩⟩

theorem balanced_four_necklace : ∀w:Fin 4→Bool,(∑i,if w i then (1:ℕ) else 0)=2 →
    ∃r:Fin 4,(∀i,w i=checker.val (i+r)) ∨ (∀i,w i=paired.val (i+r)):=by
  decide

theorem shift_four_word {v w:MixedWord 4}{s t:ℕ}{r:Fin 4}(he:∀i,v.val i=w.val (i+r)):
    relaxedEvent v s t⊆relaxedEvent w s t:=by
  rintro ω ⟨H⟩
  let rot:=H.rot.trans (Equiv.addRight r)
  refine ⟨⟨rot,?_,H.a,H.x,H.y,H.b,H.first,H.last,H.order,H.path,H.simple,H.disjoint,?_⟩⟩
  · obtain ⟨k,old⟩:=H.cyclic
    refine ⟨k+r.val,fun i=>?_⟩
    change ((H.rot i)+r).val=_
    rw [Fin.val_add,old];omega
  · intro i x mem
    have q:=H.colored i x mem
    exact ⟨q.1,q.2.1,q.2.2.trans (he _)⟩

theorem cyclic_four_weight (p:Icc (0:ℝ) 1){v w:MixedWord 4}(s t:ℕ){r:Fin 4}
    (he:∀i,v.val i=w.val (i+r)):weight p v s t=weight p w s t:=by
  have inv:∀i,w.val i=v.val (i+(-r)):=by
    intro i
    simpa only [add_assoc,neg_add_cancel,add_zero] using (he (i+(-r))).symm
  have equality:relaxedEvent v s t=relaxedEvent w s t:=Subset.antisymm (shift_four_word he) (shift_four_word inv)
  exact congrArg (siteLaw p).real equality

theorem two_patterns_of_four {N t:ℕ}(N1:1≤N)(gap:N+1<t)(z:Site):
    {ω|Pivotal.FourBox ω z t}⊆shiftConfig z ⁻¹' (relaxedEvent checker N t ∪ relaxedEvent paired N t):=by
  rintro ω ⟨W⟩
  let c:Fin 2⊕Fin 2→Bool:=Sum.elim (fun _=>true) (fun _=>false)
  let en:(Fin 2⊕Fin 2)≃Fin 4:=finSumFinEquiv
  let W':ColorArmBundle (Fin 2⊕Fin 2) (Pivotal.pivotalColors ω) z N t:=
    {W with starts:=fun i=>(show latticeDist z (W.source i)≤1 from W.starts i).trans N1}
  obtain ⟨w,⟨f,comp⟩,hit⟩:=tracked_relaxed_of_bundle en.symm gap (Pivotal.pivotalColors ω) W' c
    ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) q h <;> exact h)
  have count:(∑i,if w.val i then (1:ℕ) else 0)=2:=by
    calc _=∑i:Fin 4,(if c (f i) then (1:ℕ) else 0):=Finset.sum_congr rfl (fun i _=>by rw [comp i])
         _=∑k:Fin 2⊕Fin 2,(if c k then (1:ℕ) else 0):=f.sum_comp (fun k : Fin 2⊕Fin 2 => if c k then (1:ℕ) else 0)
         _=2:=by decide
  obtain ⟨r,H|H⟩:=balanced_four_necklace w.val count
  · exact Or.inl (shift_four_word H hit)
  · exact Or.inr (shift_four_word H hit)

#print axioms balanced_four_necklace
#print axioms cyclic_four_weight
#print axioms two_patterns_of_four
end KiwiLean.R404.Triangular.Nolin