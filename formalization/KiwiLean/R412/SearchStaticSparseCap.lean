import KiwiLean.R412.SearchStaticRhsNames
/-! Raw sparse-column length is polynomial, not just 2 to the coefficient
precision. This counts actual duplicate terms, active or inactive. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
variable {X I E L A B:Type} {n:E→ℕ} {N m k:ℕ} [DecidableEq X] [DecidableEq I]
def AdrOK (k:ℕ) (r:SparseRow m) := r.left.length≤k ∧ r.right.length≤k
def Fits (k:ℕ) (T:Tests A m) := ∀a,AdrOK k (T a)
private theorem guarded (p:Prop) [Decidable p] (r:SparseRow m) (H:AdrOK k r) : AdrOK k (Tests.guard p r) := by
  by_cases h:p <;> simp [Tests.guard,h,AdrOK] at H ⊢; assumption
private theorem mergeFit {u:Tests A m} {v:Tests B m} (H:Fits k u) (K:Fits k v) : Fits k (Tests.merge u v) :=
  fun i=>by rcases i with a|b;exact H a;exact K b
private theorem everyFit (u:A→Tests B m) (h:∀a,Fits k (u a)) : Fits k (Tests.each u) := fun ⟨a,b⟩=>h a b
private theorem betweenFit (f:A→Fin m) (a b:ℚ) (H:3≤k) : Fits k (Tests.between f a b) := by
  apply mergeFit <;> intro i <;> simp only [AdrOK,List.length_cons,List.length_nil] <;> omega
omit [DecidableEq X] in
private theorem metricFit (f:X→X→Fin m) (H:3≤k) : Fits k (Tests.metric f) := by
  unfold Tests.metric;apply mergeFit (betweenFit _ _ _ H);apply mergeFit <;> try apply mergeFit
  all_goals intro i;simp only [AdrOK,List.length_cons,List.length_nil];omega
private theorem diamFit (T:RawMatrix X I L E n) (f:X→X→Fin m) (u:I→Fin m) (a:ℚ)
    (H:3≤k) (W:T.labels.length≤k) : Fits k (T.diameter f u a) := by
  unfold RawMatrix.diameter;apply mergeFit (betweenFit _ _ _ H);apply mergeFit
  · intro i;apply guarded;simp only [AdrOK,List.length_cons,List.length_nil];omega
  · intro i;simpa [AdrOK] using W
private theorem swingFit (T:RawMatrix X I L E n) (e:E) (v:X→Fin m) (u:I→Fin m)
    (H:3≤k) (W:T.labels.length≤k) : Fits k (T.swing e v u) := by
  unfold RawMatrix.swing;apply mergeFit (betweenFit _ _ _ H);apply mergeFit
  · intro i;apply guarded;simp only [AdrOK,List.length_cons,List.length_nil];omega
  · intro i;simpa [AdrOK] using W
omit [DecidableEq X] in
private theorem edgeFit (g:X→X→Bool) (f:X→X→Fin m) (s:ℚ) (H:3≤k) : Fits k (RawMatrix.edgeRows g f s) := by
  intro i;apply guarded;simp only [AdrOK,List.length_cons,List.length_nil];omega
theorem all_sparse_sizes (T:RawMatrix X I L E n) (J:RawMatrix.Columns X I n N ↪ Fin m)
    (H:3≤k) (W:T.labels.length≤k) (parts:∀x y l,T.route x y l=true→(T.parts x y l).n≤k) :
    Fits k (T.tests J) := by
  unfold RawMatrix.tests;dsimp only;apply mergeFit
  · unfold RawMatrix.baseRows;apply mergeFit (betweenFit _ _ _ H);apply mergeFit <;> apply everyFit
    · intro j;unfold RawMatrix.current
      apply mergeFit (metricFit _ H);apply mergeFit (edgeFit _ _ _ H);apply mergeFit _ (diamFit _ _ _ _ H W)
      intro x;simpa [RawMatrix.measures,AdrOK] using W
    · intro p i;apply guarded;apply (mergeFit (metricFit _ H) (mergeFit _ (diamFit _ _ _ _ H W))) i
      intro q;simp only [Tests.dominates,AdrOK,List.length_cons,List.length_nil];omega
  · apply everyFit;intro j;apply mergeFit
    · rintro ⟨e,i⟩;change AdrOK k (T.rulerRows e _ _ i)
      apply (mergeFit _ _) i
      · unfold RawMatrix.orderRows
        apply mergeFit (metricFit _ H);apply mergeFit (edgeFit _ _ _ H);apply mergeFit
        all_goals try apply mergeFit
        all_goals intro a;apply guarded;simp only [AdrOK,List.length_cons,List.length_nil];omega
      · apply everyFit;intro v;apply mergeFit _ (swingFit T _ _ _ H W);unfold RawMatrix.scalarRows
        repeat' apply mergeFit
        all_goals intro a;try apply guarded
        all_goals simp only [AdrOK,List.length_cons,List.length_nil];omega
    · rintro ⟨x,y,l⟩;unfold RawMatrix.linkRows
      by_cases good:T.route x y l=true
      · simp only [Tests.guard,good,ite_true,RawMatrix.visit,AdrOK,List.length_cons,List.length_nil,List.length_map,List.length_finRange]
        exact ⟨by omega,parts x y l good⟩
      · simp [Tests.guard,good,AdrOK]
#print axioms all_sparse_sizes
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
