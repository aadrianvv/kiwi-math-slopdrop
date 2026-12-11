import KiwiLean.ClumsyPacking.AuditA4Run

namespace KiwiLean.AuditA4
open SimpleGraph

variable {k : ℕ}

theorem walk_crosses_int {V : Type*} {A : SimpleGraph V} (f : V → ℤ)
    (h : ∀ ⦃u v⦄, A.Adj u v → f v≤f u+1) {u v : V} (p : A.Walk u v)
    (m : ℤ) (hu : f u≤m) (hv : m<f v) :
    ∃ a b, A.Adj a b ∧ f a=m ∧ f b=m+1 := by
  induction p with
  | nil => omega
  | @cons a b c hab p ih =>
    by_cases H : f b≤m
    · exact ih H hv
    · have hstep := h hab
      exact ⟨a,b,hab,by omega,by omega⟩

theorem along_step_bound (b : Bool) {x y : Point} (h : unitStep (y-x)) :
    along b y≤along b x+1 := by
  have H := unitStep_inBox h
  cases b
  · exact by
      change along false y≤along false x+1
      have E := (abs_le.mp H.2).2
      change y.2-x.2≤1 at E
      change y.2≤x.2+1
      omega
  · exact by
      have E := (abs_le.mp H.1).2
      change y.1-x.1≤1 at E
      change y.1≤x.1+1
      omega

theorem along_growth_forces_dir (b : Bool) {x y : Point} (h : unitStep (y-x))
    (h₁ : along b y=along b x+1) : y-x=dir b := by
  cases b <;> rcases h with H|H|H|H
  all_goals try exact H
  all_goals
    exfalso
    have P := congrArg Prod.fst H
    have Q := congrArg Prod.snd H
    norm_num [along,east,north,Prod.fst_sub,Prod.snd_sub] at h₁ P Q
    omega

theorem direction_bounds_span (C : Shape k) (b : Bool) (x y : ↥C.cells) :
    along b y.val-along b x.val≤
      directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) (dir b) := by
  classical
  by_cases h : along b x.val≤along b y.val
  · let J := Finset.Ico (along b x.val) (along b y.val)
    let E := {a : OrientedEdge (shapeTree C) (treeRank C) //
      edgeStep (fun u : ↥C.cells => u.val) a = dir b}
    obtain ⟨p⟩ := (shapeTree_isTree C).connected x y
    have H (j : ↥J) : ∃ a : E, along b a.val.val.1.val=j.val := by
      have hj := Finset.mem_Ico.mp j.prop
      obtain ⟨u,v,huv,hu,hv⟩ := walk_crosses_int (fun w : ↥C.cells => along b w.val)
        (fun {_ _} a => along_step_bound b (shapeTree_le C a)) p j.val hj.1 hj.2
      have hStep := along_growth_forces_dir b (shapeTree_le C huv) (hv.trans (congrArg (·+1) hu.symm))
      have ht : treeRank C u<treeRank C v := by
        have HE := congrArg height hStep
        rw [map_sub] at HE
        have H₂ : height (dir b)=1 := by cases b <;> rfl
        rw [H₂] at HE
        change height u.val<height v.val
        omega
      exact ⟨⟨⟨(u,v),huv,ht⟩,hStep⟩,hu⟩
    let f (j : ↥J) := (H j).choose
    have hi : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      exact (H i).choose_spec.symm.trans ((congrArg (fun w : E => along b w.val.val.1.val) h).trans (H j).choose_spec)
    have H₁ := Nat.card_le_card_of_injective f hi
    rw [Nat.card_eq_fintype_card (α:=↥J), Fintype.card_coe] at H₁
    change J.card ≤ _ at H₁
    unfold J at H₁
    rw [Int.card_Ico] at H₁
    change _≤(Nat.card E:ℤ)
    omega
  · have H : 0≤(directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) (dir b):ℤ) := by positivity
    omega

#print axioms direction_bounds_span
end KiwiLean.AuditA4
