import KiwiLean.S0047.CriticalHookTabCutWeight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-! The coefficient in an arbitrary product of complete symmetric functions
started at the Schur function of a nonempty inner partition. This is the
skew analogue of `TauCeti/…/Schur/HsymmPart.lean` (Apache-2.0). -/
namespace KiwiLean.S0047.CriticalHook.SkewPieri
open TauCeti Finset MvPolynomial
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

set_option maxHeartbeats 65000
lemma count_next {t:ℕ} (a z:YoungDiagram) (d:Fin (t+1)→ℕ) (k:ℕ) (sz:z.card=k+d (Fin.last t)) :
  Nat.card (WeightedTabs a z d)=∑q:Nat.Partition k with z.InterlacedBy (ofPartition q),
    Nat.card (WeightedTabs a (ofPartition q) (fun i=>d i.castSucc)) := by
  let I:={q:Nat.Partition k // z.InterlacedBy (ofPartition q)}
  let proj (T:WeightedTabs a z d):I:=⟨(cut T.val).toPartition (cut_card d T k sz),by
    rw [YoungDiagram.ofPartition_toPartition];exact cut_interlaces T.val⟩
  have eval (T:WeightedTabs a z d) : ofPartition (proj T).val=cut T.val := YoungDiagram.ofPartition_toPartition (cut_card d T k sz)
  have each (q:I) : {T:WeightedTabs a z d // proj T=q} ≃ WeightedTabs a (ofPartition q.val) (fun i=>d i.castSucc) := by
    have E:{T:WeightedTabs a z d // proj T=q} ≃ {T:WeightedTabs a z d // cut T.val=ofPartition q.val} :=
      Equiv.subtypeEquivRight (fun T=>by
        constructor
        · intro H;rw [← eval,H]
        · intro H;apply Subtype.ext;apply YoungDiagram.ofPartition_injective;exact (eval T).trans H)
    exact E.trans (weightedFiber d q.property (by rwa [YoungDiagram.card_ofPartition]))
  calc
    Nat.card (WeightedTabs a z d)=Nat.card (Σq:I,{T:WeightedTabs a z d // proj T=q}):=
      Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm
    _ = ∑q:I,Nat.card (WeightedTabs a (ofPartition q.val) (fun i=>d i.castSucc)):=by
      simp only [Nat.card_eq_fintype_card,Fintype.card_sigma];apply sum_congr rfl;intro q _;exact Fintype.card_congr (each q)
    _ = _ :=by
      simpa using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
        (fun q:Nat.Partition k=>Nat.card (WeightedTabs a (ofPartition q) (fun i=>d i.castSucc)))
        (p:=fun q=>z.InterlacedBy (ofPartition q)))

lemma empty_alphabet (a z:YoungDiagram) (d:Fin 0→ℕ) :
    Nat.card (WeightedTabs a z d)=if a=z then 1 else 0 := by
  by_cases e:a=z
  · subst z;rw [ite_eq_left rfl,Nat.card_eq_one_iff_unique]
    have ex:BoundedSkewSSYT 0 a a:=default
    exact ⟨⟨fun v w=>by apply Subtype.ext;apply BoundedSkewSSYT.ext;intros i j h;simp at h⟩,
      ⟨⟨ex,fun i=>Fin.elim0 i⟩⟩⟩
  · rw [ite_eq_right e];let F:IsEmpty (WeightedTabs a z d):=⟨fun T=>by
      apply e;apply le_antisymm T.val.1.le;intro v vz
      by_contra va;have f:=T.val.entry_lt (mem_sdiff.mpr ⟨vz,va⟩);omega⟩
    exact Nat.card_of_isEmpty

#print axioms count_next
#print axioms empty_alphabet
end
end KiwiLean.S0047.CriticalHook.SkewPieri
