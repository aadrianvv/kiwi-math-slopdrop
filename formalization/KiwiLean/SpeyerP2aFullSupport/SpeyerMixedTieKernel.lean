module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedPairLocalize

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

theorem tied_telescoping {A B : Type*} [PartialOrder A]
    (x : Fin (n+1) → A) (d : Fin (n+1) → B) (hx : Antitone x)
    (H : ∀ i : Fin n, x i.castSucc=x i.succ → d i.castSucc=d i.succ)
    (i j : Fin (n+1)) (h : i≤j) (E : x i=x j) : d i=d j := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    by_cases h' : i=j
    · exact congrArg d h'
    have hlt : i<j := lt_of_le_of_ne h h'
    have h0 : j ≠ 0 := by intro H; exact (not_lt_of_ge (Fin.zero_le i)) (H ▸ hlt)
    let k := j.pred h0
    have Hk : k.succ=j := Fin.succ_pred j h0
    have hi : i≤k.castSucc := by
      have hh := congrArg Fin.val Hk
      change k.val+1=j.val at hh
      change i.val≤k.val
      omega
    have hj : k.castSucc<j := by simpa only [Hk] using (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
    have X : x k.castSucc = x j := le_antisymm ((hx hi).trans_eq E) (hx hj.le)
    exact (ih _ hj hi (E.trans X.symm)).trans (Hk ▸ H k (Hk.symm ▸ X))

def refinesPoint (s : FinOrder (n+1)) (x : RealZeroSum n) : Prop :=
  Antitone (fun i => x.val (s i))

theorem tied_order_kernel (s : FinOrder (n+1)) (x d : RealZeroSum n)
    (hx : refinesPoint s x)
    (H : ∀ j : Fin n, orderRow s j x=0 → orderRow s j d=0) :
    ∀ i j : Fin (n+1), x.val i=x.val j → d.val i=d.val j := by
  intro i j E
  let f (k : Fin (n+1)) := x.val (s k)
  let g (k : Fin (n+1)) := d.val (s k)
  have Hv (k : Fin n) (h : f k.castSucc=f k.succ) : g k.castSucc=g k.succ :=
    sub_eq_zero.mp (H k (sub_eq_zero.mpr h))
  have EE : f (s.symm i)=f (s.symm j) := by simpa [f] using E
  rcases le_total (s.symm i) (s.symm j) with hh | hh
  · simpa [g] using tied_telescoping f g hx Hv _ _ hh EE
  · simpa [g] using (tied_telescoping f g hx Hv _ _ hh EE.symm).symm

theorem pair_vertex_refinements (s t u v : FinOrder (n+1)) (d x : RealZeroSum n)
    (h : isCellVertex (pairRows s t) (pairLevels t d) x)
    (hu : refinesPoint u x) (hv : refinesPoint v (x-d)) :
    isCellVertex (pairRows u v) (pairLevels v d) x := by
  have K₁ (i) : 0 ≤ orderRow u i x := sub_nonneg.mpr (hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)
  have K₂ (i) : orderRow v i d ≤ orderRow v i x := by
    have H : 0 ≤ orderRow v i (x-d) := sub_nonneg.mpr (hv (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)
    rw [map_sub] at H
    exact sub_nonneg.mp H
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact K₁ i
    · exact K₂ i
  · intro w hw
    have X (i : Fin n) (H : orderRow u i x=0) : orderRow u i w=0 :=
      hw (.inl i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    have Y (i : Fin n) (H : orderRow v i (x-d)=0) : orderRow v i w=0 :=
      hw (.inr i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_eq_zero.mp (by simpa only [pairRows,pairLevels,Sum.elim_inr,map_sub] using H)⟩)
    apply h.2 w
    rintro (i|i) hi
    · have h' : orderRow s i x=0 := (Finset.mem_filter.mp hi).2
      exact sub_eq_zero.mpr (tied_order_kernel u x w hu X _ _ (sub_eq_zero.mp h'))
    · have h' : orderRow t i x=orderRow t i d := (Finset.mem_filter.mp hi).2
      have hh : orderRow t i (x-d)=0 := by rw [map_sub,h',sub_self]
      exact sub_eq_zero.mpr (tied_order_kernel v (x-d) w hv Y _ _ (sub_eq_zero.mp hh))

#print axioms pair_vertex_refinements
end KiwiLean.Speyer.Structure.Cells
