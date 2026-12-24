import KiwiLean.S0047.EnlargedLocalProduct
import KiwiLean.S0047.EnlargedPacketWeightAverage
/-! Raw tensors on a genuine first block have fixed total weight even when
their coordinates leak outside the intervals used to detect the projected
types. Only a *single* witnessing word per factor must meet the interval. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation Equiv Finset
open scoped TensorProduct Classical
variable {n k r d:ℕ} (e:Fin n ≃ Fin k ⊕ Fin r)

def footEmb : Fin k ↪ Fin n := Function.Embedding.inl.trans e.symm.toEmbedding
def foot : Finset (Fin n):=univ.map (footEmb e)

lemma foot_iff (i:Fin n): i∈foot e ↔ (e i).isLeft=true:=by
  obtain ⟨j,rfl⟩:=e.symm.surjective i
  cases j with
  | inl j=>simp [foot,footEmb]
  | inr j=>simp [foot,footEmb]
lemma foot_sum (w:Fin n→Fin d) (W:Fin d→ℕ):
    (∑i∈foot e,W (w i))=∑i:Fin k,W (leftWord e w i):=by
  rw [foot,Finset.sum_map];rfl

theorem joined_mass {X Y:Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d) (W:Fin d→ℕ) (s:ℕ)
    (fixed:∀x w,u x w≠0→(∑i,W (w i))=s)
    (z:X⊗[ℂ]Y) (w:Fin n→Fin d) (nz:joined e u v z w≠0):(∑i∈foot e,W (w i))=s :=by
  by_contra bad;apply nz;clear nz
  rw [foot_sum] at bad
  induction z using TensorProduct.inductionOn with
  | tmul x y=>
    rw [joined_pure]
    change u x (leftWord e w)*v y (rightWord e w)=0
    by_contra ne
    exact bad (fixed x _ (left_ne_zero_of_mul ne))
  | add z t ih jh=>rw [map_add,Pi.add_apply,ih,jh,add_zero]

theorem joined_witness (u:Fin k→Fin d) (v:Fin r→Fin d) (W:Fin d→ℕ) (T:ℕ)
    (lo:∀i,W (u i)<T) (hi:∀j,T≤W (v j)):
    (∀i∈foot e,W (joinPositions e u v i)<T) ∧ (∀i∉foot e,T≤W (joinPositions e u v i)):=by
  constructor
  · intro i mem
    obtain ⟨q,rfl⟩:=e.symm.surjective i
    cases q with
    | inl j=>simpa [joinPositions] using lo j
    | inr j=>simp [foot_iff] at mem
  · intro i notmem
    obtain ⟨q,rfl⟩:=e.symm.surjective i
    cases q with
    | inl j=>simp [foot_iff] at notmem
    | inr j=>simpa [joinPositions] using hi j

theorem raw_into_subrep {X:Type*} [AddCommGroup X] [Module ℂ X]
    (ρ:Representation ℂ (Perm (Fin n)) X) (S:Subrepresentation (wordRep n d))
    (W:Fin d→ℕ) (T s:ℕ) (f:X→ₗ[ℂ]WordSpace n d)
    (equiv:∀g∈fiberGroup (side e),∀x,f (ρ g x)=wordRep n d g (f x))
    (fixed:∀x v,f x v≠0→(∑i∈foot e,W (v i))=s) (mem:∀x,f x∈S)
    (x:X) (w:Fin n→Fin d) (nz:f x w≠0)
    (lo:∀i∈foot e,W (w i)<T) (hi:∀i∉foot e,T≤W (w i)):
    ∃F:Representation.IntertwiningMap ρ S.toRepresentation,F≠0 :=by
  have equ (g:Perm (Fin n)) (hg:g∈sectorGroup (·∈foot e)):g∈fiberGroup (side e):=by
    intro i
    have H:=hg i
    change (g i∈foot e ↔ i∈foot e) at H
    rw [foot_iff,foot_iff] at H
    exact Bool.eq_iff_iff.mpr H
  have nf:=raw_average_nonzero ρ (foot e) W T s f (fun g hg=>equiv g (equ g hg)) fixed x w nz lo hi
  let A:=averagedMap ρ (wordRep n d) f
  have holds (y:X): A y∈S:=by
    rw [show A y=_ from averagedMap_apply ρ (wordRep n d) f y]
    exact Submodule.sum_mem _ (fun g _=>S.apply_mem_toSubmodule g (mem _))
  let F : Representation.IntertwiningMap ρ S.toRepresentation := {
    toLinearMap:=A.toLinearMap.codRestrict _ holds
    isIntertwining' g:=by apply LinearMap.ext;intro y;exact Subtype.ext (LinearMap.congr_fun (A.isIntertwining' g) y) }
  refine ⟨F,?_⟩
  intro eq;apply nf;apply Representation.IntertwiningMap.ext;apply LinearMap.ext;intro y
  exact congrArg Subtype.val (congrArg (fun q=>q y) eq)
#print axioms raw_into_subrep
end
end KiwiLean.S0047.IntervalPacket
