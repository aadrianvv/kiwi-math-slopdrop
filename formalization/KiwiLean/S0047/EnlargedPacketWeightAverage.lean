import KiwiLean.S0047.EnlargedPacketWeightOrder
import OAI.RepresentationTheory.Saxl.CyclicSector
/-! A genuinely raw block map may leak outside the requested alphabet sector.
The fixed sum of the letters kills all its other allocating translates on a
single witnessing word. This is the two-interval separation in the enlarged
construction and needs no assumption of global coordinate support. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl Finset
theorem nonstabilizer_changes {n:ℕ} (A:Finset (Fin n)) (g:Equiv.Perm (Fin n))
    (out:g∉sectorGroup (·∈A)) : A.map g.toEmbedding≠A :=by
  intro eq;apply out;intro i
  calc g i∈A ↔ g i ∈ A.map g.toEmbedding :=by rw [eq]
       _ ↔ i∈A :=by simp

theorem raw_average_nonzero {n d:ℕ} {X:Type*} [AddCommGroup X] [Module ℂ X]
    (ρ:Representation ℂ (Equiv.Perm (Fin n)) X)
    (A:Finset (Fin n)) (W:Fin d→ℕ) (T s:ℕ)
    (f:X→ₗ[ℂ]WordSpace n d)
    (equiv:∀g∈sectorGroup (·∈A),∀x,f (ρ g x)=wordRep n d g (f x))
    (mass:∀x v,f x v≠0→(∑i∈A,W (v i))=s)
    (x:X) (w:Fin n→Fin d) (nz:f x w≠0)
    (lo:∀i∈A,W (w i)<T) (hi:∀i∉A,T≤W (w i)) :
    averagedMap ρ (wordRep n d) f≠0:=by
  classical
  let H:=sectorGroup (·∈A)
  have original:=mass x w nz
  have kill (g:Equiv.Perm (Fin n)) (out:g∉H) (y:X) :
      wordRep n d g (f y) w=0 :=by
    change f y (w ∘ g)=0
    by_contra nf
    have rhs:=mass y (w ∘ g) nf
    let B:=A.map g.toEmbedding
    have diff:B≠A:=nonstabilizer_changes A g out
    have inequ:=unique_low_set A B (fun i=>W (w i)) T (by simp [B]) diff lo hi
    have eqw : (∑i∈B,W (w i))=s:=by simpa only [B,Finset.sum_map,Equiv.coe_toEmbedding,Function.comp_apply] using rhs
    omega
  have hx (g : Equiv.Perm (Fin n)) :
    wordRep n d g (f (ρ g⁻¹ x)) w=(if g∈H then f x w else 0):=by
    by_cases h:g∈H
    · rw [ite_eq_left h,←equiv g h,←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one]
      rfl
    · rw [ite_eq_right h];exact kill g h _
  have P:(averagedMap ρ (wordRep n d) f x) w=
        ((univ.filter (fun g:Equiv.Perm (Fin n)=>g∈H)).card:ℂ)*f x w:=by
    rw [averagedMap_apply]
    simp only [Finset.sum_apply,hx]
    simp [Finset.sum_ite,nsmul_eq_mul]
  have card : ((univ.filter (fun g:Equiv.Perm (Fin n)=>g∈H)).card:ℂ)≠0:=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_pos.mpr ⟨1,by simp [H]⟩))
  intro e;rw [e] at P
  exact (mul_ne_zero card nz) P.symm
#print axioms raw_average_nonzero
end
end KiwiLean.S0047.IntervalPacket
