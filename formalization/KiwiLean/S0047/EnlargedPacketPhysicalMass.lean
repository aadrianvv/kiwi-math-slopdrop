import OAI.RepresentationTheory.Saxl.HighProjection
import OAI.RepresentationTheory.UniversalSquare.Contraction.SquareDetection
/-! Genuine fixed packet masses: every Specht row-word has exactly the
tableau's row-letter weight. For the tensor square, the pair-letter sum is
therefore fixed on **every** vector in the genuine physical Specht product,
not merely on a chosen nonzero test word. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl Finset
open scoped TensorProduct
def rowMass {n:ℕ} {a:YoungDiagram} (t:Tableau n a) (W:Fin (a.colLen 0)→ℕ):ℕ:=
   ∑i,W (rowWord t i)

lemma specht_mass {n:ℕ} {a:YoungDiagram} (t:Tableau n a) (W:Fin (a.colLen 0)→ℕ)
    (x:Specht t) (w:Fin n→Fin (a.colLen 0)) (nz:x.val w≠0) :
    (∑i,W (w i))=rowMass t W :=by
  by_contra wrong
  apply nz
  have span : ∀y∈(spechtSub t).toSubmodule,y w=0 := by
    intro y hy
    change y∈Submodule.span ℂ (Set.range (fun g:Equiv.Perm (Fin n)=>wordRep _ _ g (polytabloid t))) at hy
    induction hy using Submodule.span_induction with
    | mem y hy=>
      obtain ⟨g,rfl⟩:=hy
      change polytabloid t (w ∘ g)=0
      by_contra ng
      obtain ⟨h,E⟩:=polytabloid_support t (w ∘ g) ng
      apply wrong
      calc (∑i,W (w i)) = ∑i,W ((w ∘ g) i):=(Equiv.sum_comp g (fun j=>W (w j))).symm
           _ = ∑i,W ((rowWord t ∘ (h:Equiv.Perm (Fin n))) i):=by rw [E]
           _ = rowMass t W:=Equiv.sum_comp (h:Equiv.Perm (Fin n)) (fun j=>W (rowWord t j))
    | zero=>rfl
    | add x y _ _ hx hy=>change x w+y w=0;rw [hx,hy,add_zero]
    | smul c x _ hx=>change c*(x w)=0;rw [hx,mul_zero]
  exact span x.val x.property

def pairWeight {d e:ℕ} (u:Fin d→ℕ) (v:Fin e→ℕ) (i:Fin (d*e)):ℕ:=
  u (finProdFinEquiv.symm i).1+v (finProdFinEquiv.symm i).2

theorem physical_mass {n:ℕ} {a b:YoungDiagram} (t:Tableau n a) (s:Tableau n b)
    (u:Fin (a.colLen 0)→ℕ) (v:Fin (b.colLen 0)→ℕ) (x:Specht t⊗[ℂ]Specht s)
    (w:Fin n→Fin (a.colLen 0*b.colLen 0)) (nz:spechtTensorMap t s x w≠0) :
    (∑i,pairWeight u v (w i))=rowMass t u+rowMass s v :=by
  by_contra wrong
  apply nz;clear nz
  induction x using TensorProduct.inductionOn with
  | tmul x y=>
    have ex:spechtTensorMap t s (x⊗ₜ[ℂ]y)=wordTensor _ _ _ (x.val⊗ₜ[ℂ]y.val):=by unfold spechtTensorMap;rfl
    rw [ex,wordTensor_tmul]
    by_contra bad
    have X:=specht_mass t u x (splitLeft w) (left_ne_zero_of_mul bad)
    have Y:=specht_mass s v y (splitRight w) (right_ne_zero_of_mul bad)
    apply wrong
    change (∑i,(u (splitLeft w i)+v (splitRight w i)))=_
    rw [Finset.sum_add_distrib,X,Y]
  | add z a hz ha=>rw [map_add,Pi.add_apply,hz,ha,add_zero]
#print axioms physical_mass
end
end KiwiLean.S0047.IntervalPacket
