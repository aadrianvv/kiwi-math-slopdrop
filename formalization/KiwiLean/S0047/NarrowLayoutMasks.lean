import KiwiLean.S0047.NarrowPhysicalWeights
import KiwiLean.S0047.NarrowColumnSlots
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open scoped Classical
variable {K:Type*} {n d j:ℕ} (a r:K→ℕ) (e:(Σk,Fin (a k+r k))≃Fin n)

def upperSlots:Set (Fin n):={i | a (e.symm i).1≤(e.symm i).2.val}

theorem upperSlot (k:K) (s:Fin (r k)):e ⟨k,Fin.natAdd (a k) s⟩∈upperSlots a r e:=by
  have E:=congrArg (fun x:Σl,Fin (a l+r l)=>a x.1≤x.2.val) (e.symm_apply_apply ⟨k,Fin.natAdd (a k) s⟩)
  exact E.mpr (Nat.le_add_right _ _)
theorem lowerSlot (k:K) (s:Fin (a k)):e ⟨k,Fin.castAdd (r k) s⟩∉upperSlots a r e:=by
  have E:=congrArg (fun x:Σl,Fin (a l+r l)=>a x.1≤x.2.val) (e.symm_apply_apply ⟨k,Fin.castAdd (r k) s⟩)
  exact fun H=>Nat.not_le_of_lt s.isLt (E.mp H)

theorem fixedGate (A:Fin j→ℝ) (f:ColWord a d) (k:K) (s:Fin (a k)) (c:Fin (d+j))
    (nz:gateWeight a r A f k (Fin.castAdd (r k) s) c≠0):c=Fin.castAdd j (f k s):=by
  by_contra opposite;simp [gateWeight,Fin.append_left,opposite] at nz

def maskWeights (A:Fin j→ℝ) (f:ColWord a d) (i:Fin n) (c:Fin (d+j)):ℝ:=
  gateWeight a r A f (e.symm i).1 (e.symm i).2 c

theorem lowerGate_below (A:Fin j→ℝ) (f:ColWord a d) (i) (hi:i∉upperSlots a r e) (c:Fin (d+j))
    (nz:maskWeights a r e A f i c≠0): c.val<d:=by
  obtain ⟨⟨k,s⟩,rfl⟩:=e.surjective i
  induction s using Fin.addCases with
  | left s=>
    have H:gateWeight a r A f k (Fin.castAdd (r k) s) c≠0:=by
      exact (congrArg (fun x:Σl,Fin (a l+r l)=>gateWeight a r A f x.1 x.2 c≠0) (e.symm_apply_apply ⟨k,Fin.castAdd (r k) s⟩)).mp nz
    rw [fixedGate a r A f k s c H]
    exact (f k s).isLt
  | right s=>exact (hi (upperSlot a r e k s)).elim

theorem repeated_free_weight (jp:0<j) (A:Fin j→ℝ) (f:ColWord a d) (bound:∀k,r k<j)
    (u:Fin j↪Fin n) (hu:Set.range u⊆upperSlots a r e):
    ∃x y:Fin j,x≠y ∧ maskWeights a r e A f (u x)=maskWeights a r e A f (u y):=by
  let I:=fun x:Fin j=>e.symm (u x)
  have gr(x):a (I x).1≤(I x).2.val:=hu (Set.mem_range_self x)
  have high(x):(I x).2.val<a (I x).1+r (I x).1:=(I x).2.isLt
  let v:=fun x:Fin j=>(⟨(I x).2.val-a (I x).1,by have b:=bound (I x).1;have g:=gr x;have t:=high x;omega⟩:Fin (j-1))
  have small:¬Function.Injective v:=by
    intro Hv;have cap:=Fintype.card_le_of_injective v Hv
    simp only [Fintype.card_fin] at cap
    omega
  obtain ⟨x,y,hxy,ne⟩:=Function.not_injective_iff.mp small
  have E(t):maskWeights a r e A f (u t) = fun c:Fin (d+j)=>
      Fin.addCases (fun _:Fin d=>(0:ℝ)) (fun l:Fin j=>(A (Fin.rev l))^(v t).val) c:=by
    have pos: (I t).2=Fin.natAdd (a (I t).1) ⟨(v t).val,by have:=high t;have:=gr t;dsimp [v];omega⟩:=by
      apply Fin.ext;dsimp [v];have:=gr t;omega
    funext c;change gateWeight a r A f (I t).1 (I t).2 c=_
    rw [pos];exact Fin.append_right _ _ _
  exact ⟨x,y,ne,by rw [E x,E y,hxy]⟩

#print axioms lowerGate_below
#print axioms repeated_free_weight
end
end KiwiLean.S0047.NarrowGate
