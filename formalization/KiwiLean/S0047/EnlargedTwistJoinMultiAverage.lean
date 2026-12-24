import KiwiLean.S0047.EnlargedPacketWeightAverage
/-! Raw maps whose actual letters have fixed masses on several ordered
prefix blocks: one witnessing coordinate with strictly separated
thresholds kills every allocation outside the simultaneous stabilizer.
The proof never requires the full raw image to stay in the intervals. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl Finset
def orderedCuts {n:ℕ}{I:Type*}(A:I→Finset (Fin n)):Subgroup (Equiv.Perm (Fin n)):=
  ⨅ i, sectorGroup (·∈A i)

theorem raw_multi_average_nonzero {n d:ℕ}{I X:Type*}[AddCommGroup X][Module ℂ X]
    (ρ:Representation ℂ (Equiv.Perm (Fin n)) X)
    (A:I→Finset (Fin n))(W:Fin d→ℕ)(T s:I→ℕ)(f:X→ₗ[ℂ]WordSpace n d)
    (equiv:∀g∈orderedCuts A,∀x,f (ρ g x)=wordRep n d g (f x))
    (mass:∀i x v,f x v≠0→(∑j∈A i,W (v j))=s i)
    (x:X)(w:Fin n→Fin d)(nz:f x w≠0)
    (lo:∀i j,j∈A i→W (w j)<T i)(hi:∀i j,j∉A i→T i≤W (w j)):
    averagedMap ρ (wordRep n d) f≠0:=by
  classical
  let H:=orderedCuts A
  have kill (g:Equiv.Perm (Fin n)) (out:g∉H) (y:X) :
      wordRep n d g (f y) w=0 :=by
    change f y (w ∘ g)=0
    by_contra nf
    have Hout:¬∀i,g∈sectorGroup (·∈A i):=by
      intro G;apply out;exact Subgroup.mem_iInf.mpr G
    push Not at Hout
    obtain ⟨i,gi⟩:=Hout
    have rhs:=mass i y (w ∘ g) nf
    have original:=mass i x w nz
    let B:=(A i).map g.toEmbedding
    have diff:B≠A i:=nonstabilizer_changes (A i) g gi
    have inequ:=unique_low_set (A i) B (fun j=>W (w j)) (T i) (by simp [B]) diff (lo i) (hi i)
    have eqw : (∑j∈B,W (w j))=s i:=by simpa only [B,Finset.sum_map,Equiv.coe_toEmbedding,Function.comp_apply] using rhs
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
    Nat.cast_ne_zero.mpr (ne_of_gt (card_pos.mpr ⟨1,by simp [H,orderedCuts]⟩))
  intro e;rw [e] at P
  exact (mul_ne_zero card nz) P.symm

theorem raw_multi_into_subrep {n d:ℕ}{I X:Type*}[AddCommGroup X][Module ℂ X]
    (ρ:Representation ℂ (Equiv.Perm (Fin n)) X)(S:Subrepresentation (wordRep n d))
    (A:I→Finset (Fin n))(W:Fin d→ℕ)(T s:I→ℕ)(f:X→ₗ[ℂ]WordSpace n d)
    (equiv:∀g∈orderedCuts A,∀x,f (ρ g x)=wordRep n d g (f x))
    (mass:∀i x v,f x v≠0→(∑j∈A i,W (v j))=s i)
    (image:∀x,f x∈S)(x:X)(w:Fin n→Fin d)(nz:f x w≠0)
    (lo:∀i j,j∈A i→W (w j)<T i)(hi:∀i j,j∉A i→T i≤W (w j)):
    ∃F:Representation.IntertwiningMap ρ S.toRepresentation,F≠0:=by
  classical
  have nf:=raw_multi_average_nonzero ρ A W T s f equiv mass x w nz lo hi
  let G:=averagedMap ρ (wordRep n d) f
  have holds (y:X):G y∈S:=by
    rw [show G y=_ from averagedMap_apply ρ (wordRep n d) f y]
    exact Submodule.sum_mem _ (fun g _=>S.apply_mem_toSubmodule g (image _))
  let F : Representation.IntertwiningMap ρ S.toRepresentation:={
    toLinearMap:=G.toLinearMap.codRestrict _ holds
    isIntertwining' g:=by apply LinearMap.ext;intro y;exact Subtype.ext (LinearMap.congr_fun (G.isIntertwining' g) y) }
  refine ⟨F,?_⟩
  intro eq;apply nf;apply Representation.IntertwiningMap.ext;apply LinearMap.ext;intro y
  exact congrArg Subtype.val (congrArg (fun q=>q y) eq)

#print axioms raw_multi_average_nonzero
#print axioms raw_multi_into_subrep
end
end KiwiLean.S0047.IntervalPacket
