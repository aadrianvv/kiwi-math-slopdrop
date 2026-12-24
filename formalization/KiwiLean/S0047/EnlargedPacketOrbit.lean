import KiwiLean.S0047.EnlargedAllocationCriterion

/-! The selected allocation packets span an actual subrepresentation, not
just a set of test tensors. All top, bottom and alternating label sets move
together under the physical symmetric-group action. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {n : ℕ} {μ : YoungDiagram}
variable (a:Tableau n μ)
abbrev Permut (n:ℕ) := Equiv.Perm (Fin n)

def relabel (g:Permut n) (s:Tableau n μ) : Tableau n μ := g.symm.trans s

lemma relabel_pv (g:Permut n) (s:Tableau n μ) : spechtRep a g (pv a s)=pv a (relabel g s):=by
  have E:tableauMove s (relabel g s)=g:=by ext i;simp [tableauMove,relabel]
  apply Subtype.ext;change wordRep _ _ g (polytabloid s)=polytabloid (relabel g s)
  simpa only [E] using (polytabloid_move s (relabel g s)).symm

lemma relabel_atom (g:Permut n) (s t:Tableau n μ) :
    sqRep a g (atom a s t)=atom a (relabel g s) (relabel g t):=by
  change (spechtRep a g (pv a s)) ⊗ₜ[ℂ] (spechtRep a g (pv a t))=_
  rw [relabel_pv,relabel_pv];rfl

def moved (g:Permut n) (s:Set (Fin n)) : Set (Fin n):=fun i=>g.symm i∈s

lemma packet_move (g:Permut n) {k:ℕ} {B T:Set (Fin n)} {x:Sq a} (hx:x∈packetSpace a k B T) :
    sqRep a g x∈packetSpace a k (moved g B) (moved g T):=by
  induction hx using Submodule.span_induction with
  | mem x h=>
    obtain ⟨s,t,rfl,L,R⟩:=h
    apply Submodule.subset_span
    exact ⟨relabel g s,relabel g t,relabel_atom a g s t,fun i hi=>L (g.symm i) hi,fun i hi=>R (g.symm i) hi⟩
  | zero=>rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ u v=>rw [map_add];exact Submodule.add_mem _ u v
  | smul c x _ u=>rw [map_smul];exact Submodule.smul_mem _ c u

lemma relabel_swap (g:Permut n) (i j:Fin n) (x:Sq a) :
    sqRep a (Equiv.swap (g i) (g j)) (sqRep a g x)=sqRep a g (sqRep a (Equiv.swap i j) x):=by
  rw [←Module.End.mul_apply,←map_mul,←Module.End.mul_apply,←map_mul,Equiv.mul_swap_eq_swap_mul]

lemma low_move (g:Permut n) {h:ℕ} (u v:Fin h ↪ Fin n) (e:∀i,g (u i)=v i) {y:Sq a}
    (hy:y∈low a u) : sqRep a g y∈low a v:=by
  induction hy using Submodule.span_induction with
  | mem y hy=>
    obtain ⟨i,j,ne,fix⟩:=hy
    apply Submodule.subset_span
    exact ⟨i,j,ne,by rw [←e i,←e j,relabel_swap,fix]⟩
  | zero=>rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ u v=>rw [map_add];exact Submodule.add_mem _ u v
  | smul c x _ u=>rw [map_smul];exact Submodule.smul_mem _ c u

lemma selected_move (g:Permut n) {k h:ℕ} {x:Sq a} (hx:selected a k h x) :
    selected a k h (sqRep a g x):=by
  obtain ⟨B,T,u,Bu,pack,anti,lower⟩:=hx
  refine ⟨moved g B,moved g T,u.trans g.toEmbedding,?_,packet_move a g pack,?_,?_⟩
  · rintro _ ⟨i,rfl⟩;change g.symm (g (u i))∈B;rw [g.symm_apply_apply];exact Bu ⟨i,rfl⟩
  · intro i j ne
    change sqRep a (Equiv.swap (g (u i)) (g (u j))) (sqRep a g x)=_
    rw [relabel_swap,anti i j ne]
    exact map_neg (sqRep a g) x
  · intro v hv
    let u':=v.trans g.symm.toEmbedding
    apply low_move a g u' v (fun i=>g.apply_symm_apply _)
    apply lower; rintro _ ⟨i,rfl⟩;exact hv ⟨i,rfl⟩

def selectedRep (k h:ℕ) : Subrepresentation (sqRep a) where
  toSubmodule:=selectedSpan a k h
  apply_mem_toSubmodule g :=by
    intro x h'
    induction h' using Submodule.span_induction with
    | mem x hx=>exact Submodule.subset_span (selected_move a g hx)
    | zero=>rw [map_zero];exact Submodule.zero_mem _
    | add x y _ _ u v=>rw [map_add];exact Submodule.add_mem _ u v
    | smul c x _ u=>rw [map_smul];exact Submodule.smul_mem _ c u

#print axioms selectedRep
end
end KiwiLean.S0047.Allocation
