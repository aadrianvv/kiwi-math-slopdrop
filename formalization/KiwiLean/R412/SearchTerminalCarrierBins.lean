import KiwiLean.R412.SearchTerminalCarrierTransport
import KiwiLean.R412.GuardBudget

/-! Literal density, weight and crowding invariance under the physically
emitted ordinal name lists. No assumption of a correct guess is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Perturbation.Exact.Carrier
open Finset Bump.Exact
variable {X X' E E' I I' A : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype A]
variable (i : X≃X') (j : E≃E')
variable {l M k : ℕ}

def labels (q : I≃I') (B : Weights I X) : Weights I' X' :=
  ⟨B.labels.map q.toEmbedding,B.mass∘q.symm,fun x=>(B.points (q.symm x)).map i.toEmbedding⟩

theorem diameter_map (d : X→X→ℚ) (U : Finset X) :
    diameter (metric i d) (U.map i.toEmbedding)=diameter d U := by
  by_cases h : (U×ˢU).Nonempty
  · have h' : (U.map i.toEmbedding×ˢU.map i.toEmbedding).Nonempty:=by
      obtain ⟨⟨x,y⟩,hxy⟩:=h
      exact ⟨(i x,i y),by simpa using hxy⟩
    rw [diameter,dite_eq_left h',diameter,dite_eq_left h]
    congr 1
    apply le_antisymm
    · apply Finset.sup'_le
      intro z hz
      obtain ⟨z,t⟩:=z
      obtain ⟨x,hx,E⟩:=mem_map.mp (mem_product.mp hz).1
      obtain ⟨y,hy,F⟩:=mem_map.mp (mem_product.mp hz).2
      change i x=z at E
      change i y=t at F
      subst z t
      have P : (x,y)∈U×ˢU:=mem_product.mpr ⟨hx,hy⟩
      change d (i.symm (i x)) (i.symm (i y))≤_
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact Finset.le_sup' (fun p : X×X=>d p.1 p.2) P
    · apply Finset.sup'_le
      intro z hz
      have H : (i z.1,i z.2)∈U.map i.toEmbedding×ˢU.map i.toEmbedding:=by simpa using hz
      have P := Finset.le_sup' (fun p : X'×X'=>metric i d p.1 p.2) H
      change d (i.symm (i z.1)) (i.symm (i z.2))≤_ at P
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at P
      exact P
  · have h':¬(U.map i.toEmbedding×ˢU.map i.toEmbedding).Nonempty:=by simpa using h
    simp [diameter,h,h']

theorem weight_map (q : I≃I') (B : Weights I X) (z : I→X) (d : X→X→ℚ) (r : ℚ) (x : X) :
    weight (labels i q B) (i∘z∘q.symm) (metric i d) r (i x)=weight B z d r x := by
  classical
  unfold weight
  symm
  apply Finset.sum_bij (fun a _=>q a)
  · intro a ha
    simpa [labels,Function.comp_def,diameter_map] using ha
  · intro a b ha hb h
    exact q.injective h
  · intro a ha
    obtain ⟨a,rfl⟩:=q.surjective a
    exact ⟨a,by simpa [labels,Function.comp_def,diameter_map] using ha,rfl⟩
  · intro a ha
    simp [labels,Function.comp_def]

theorem verifyBalls_map (d : X→X→ℚ) (w : X→ℚ) (r B : ℚ) :
    verifyBalls (metric i d) (w∘i.symm) r B=verifyBalls d w r B := by
  apply Bool.eq_iff_iff.mpr
  rw [verifyBalls,verifyBalls,decide_eq_true_iff,decide_eq_true_iff]
  have sums (c : X) (t : ℚ) :
      ∑ x' with metric i d x' (i c)≤t,(w∘i.symm) x' = ∑ x with d x c≤t,w x := by
    symm
    apply Finset.sum_bij (fun a _=>i a)
    · intro a ha;simpa [metric] using ha
    · intro a b _ _ h;exact i.injective h
    · intro a ha
      obtain ⟨a,rfl⟩:=i.surjective a
      exact ⟨a,by simpa [metric] using ha,rfl⟩
    · intro a _;simp
  constructor
  · intro h c y
    have H:=h (i c) (i y)
    change r*(∑ x with metric i d x (i c)≤max r (metric i d (i y) (i c)),(w∘i.symm) x)≤
      max r (metric i d (i y) (i c))*B at H
    rw [show metric i d (i y) (i c)=d y c by simp [metric],sums] at H
    exact H
  · intro h c y
    obtain ⟨c,rfl⟩:=i.surjective c
    obtain ⟨y,rfl⟩:=i.surjective y
    change r*(∑ x with metric i d x (i c)≤max r (metric i d (i y) (i c)),(w∘i.symm) x)≤
      max r (metric i d (i y) (i c))*B
    rw [show metric i d (i y) (i c)=d y c by simp [metric],sums]
    exact h c y

def bins (Z : Bins X E A) : Bins X' E' A :=
  ⟨fun a=>name i j (Z.names a),Z.width,sig i j Z.S,Z.aux.map i.toEmbedding,
    metric i Z.d,fun a=>Z.w a∘i.symm,Z.C,Z.B,Z.limit⟩

theorem bins_permit (Z : Bins X E A) (l M k : ℕ) :
    (bins i j Z).permit l M k=Z.permit l M k := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bins.permit,decide_eq_true_iff,bins,name_cuts,verifyBalls_map]
  simp only [metric,Function.comp_def]
  constructor
  · rintro ⟨hC,hB,hd,h⟩
    refine ⟨hC,hB,fun x y=>by simpa using hd (i x) (i y),fun a=>?_⟩
    obtain ⟨hr,hp,hw,hm,hb⟩:=h a
    exact ⟨hr,hp,fun x=>by simpa using hw (i x),fun x y=>by simpa using hm (i x) (i y),hb⟩
  · rintro ⟨hC,hB,hd,h⟩
    refine ⟨hC,hB,fun x y=>hd _ _,fun a=>?_⟩
    obtain ⟨hr,hp,hw,hm,hb⟩:=h a
    exact ⟨hr,hp,fun x=>hw _,fun x y=>hm _ _,hb⟩

theorem bins_crowded (Z : Bins X E A) (c : Paint X l M) (σ : Slots X E l M→Fin k) :
    (bins i j Z).crowded (paint i c) (grid i j σ)=Z.crowded c σ := by
  have H (a : A) (x : X) :
      bill ((bins i j Z).w a) ((bins i j Z).share (paint i c) a) (grid i j σ) (i x)=
        bill (Z.w a) (Z.share c a) σ x := by
    unfold bill
    symm
    apply Fintype.sum_equiv i
    intro y
    simp [Bins.share,bins,name_sharing,Function.comp_def]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [Bins.crowded,Bins.crowded,Perturbation.Exact.over,Perturbation.Exact.over,decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨a,x,h⟩
    obtain ⟨x,rfl⟩:=i.surjective x
    rw [H a x] at h
    exact ⟨a,x,h⟩
  · rintro ⟨a,x,h⟩
    refine ⟨a,i x,?_⟩
    rw [H a x]
    exact h

#print axioms weight_map
#print axioms bins_permit
#print axioms bins_crowded
end KiwiLean.R412.Perturbation.Exact.Carrier
