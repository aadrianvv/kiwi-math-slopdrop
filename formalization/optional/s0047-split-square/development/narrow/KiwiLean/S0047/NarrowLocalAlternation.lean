import KiwiLean.S0047.SlonimSelectedInvariance
/-! True local column alternation. An alternating polytabloid flag gains precisely the finite subgroup size. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl
open scoped Classical

def localGroup {n : ℕ} (S : Set (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ i,i∉S→g i=i}
  one_mem' := fun _ _=>rfl
  mul_mem' := fun {g h} hg hh i hi=>by change g (h i)=i; rw [hh i hi,hg i hi]
  inv_mem' := fun {g} hg i hi=>by apply g.injective; exact (g.apply_symm_apply _).trans (hg i hi).symm

lemma localGroup_preserves {n : ℕ} {S : Set (Fin n)} (g : localGroup S) (i : Fin n) : g.val i∈S ↔ i∈S := by
  constructor
  · intro h; by_contra hn; rw [g.property i hn] at h; exact hn h
  · intro h; by_contra hn; have e := (g⁻¹).property (g.val i) hn
    change g.val.symm (g.val i)=g.val i at e; rw [g.val.symm_apply_apply] at e; exact hn (e ▸ h)
lemma localGroup_swap {n : ℕ} {S : Set (Fin n)} {a b : Fin n} (ha : a∈S) (hb : b∈S) : Equiv.swap a b∈localGroup S := by
  intro i hi; exact Equiv.swap_apply_of_ne_of_ne (fun h=>hi (h ▸ ha)) (fun h=>hi (h ▸ hb))
lemma localGroup_le_column {n : ℕ} {S : Set (Fin n)} {μ : YoungDiagram} (t : Tableau n μ) (k : ℕ) (h : ∀ i∈S,(t i).val.2=k) : localGroup S≤columnGroup t := by
  intro g hg i; by_cases hi : i∈S
  · exact (h _ ((localGroup_preserves ⟨g,hg⟩ i).mpr hi)).trans (h i hi).symm
  · rw [hg i hi]

def localAnti {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (H : Subgroup (Equiv.Perm (Fin n))) (x : V) : V := let := Fintype.ofFinite H; ∑ g:H,signC g.val • ρ g.val x

lemma localAnti_eigen {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (H : Subgroup (Equiv.Perm (Fin n))) (x : V) (s : H) : ρ s.val (localAnti ρ H x)=signC s.val • localAnti ρ H x := by
  let := Fintype.ofFinite H
  unfold localAnti; rw [map_sum,Finset.smul_sum]
  apply Eq.trans _ (Equiv.sum_comp (Equiv.mulLeft s) (fun g:H=>signC s.val • signC g.val • ρ g.val x))
  apply Finset.sum_congr rfl; intro g _
  change ρ s.val (signC g.val • ρ g.val x)=signC s.val • signC (s.val*g.val) • ρ (s.val*g.val) x
  rw [map_smul,map_mul,map_mul,Module.End.mul_apply,smul_smul,←mul_assoc,signC_mul_self,one_mul]

lemma localAnti_commutes {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (H : Subgroup (Equiv.Perm (Fin n))) (x : V) (z : Equiv.Perm (Fin n)) (hc : ∀ g:H,z*g.val=g.val*z) :
    ρ z (localAnti ρ H x)=localAnti ρ H (ρ z x) := by
  let := Fintype.ofFinite H; unfold localAnti; rw [map_sum]; apply Finset.sum_congr rfl; intro g _
  rw [map_smul,←Module.End.mul_apply,←map_mul,hc,map_mul,Module.End.mul_apply]

lemma localAnti_coe {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Equiv.Perm (Fin n)) V}
    {S : Subrepresentation ρ} (H : Subgroup (Equiv.Perm (Fin n))) (x : S.toSubmodule) : (localAnti S.toRepresentation H x).val=localAnti ρ H x.val := by
  let := Fintype.ofFinite H; simp only [localAnti,Submodule.coe_sum,Submodule.coe_smul_of_tower]; rfl
lemma localAnti_real {n d : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (x : WordSpace n d) (hx : star x=x) :
    star (localAnti (wordRep n d) H x)=localAnti (wordRep n d) H x := by
  let := Fintype.ofFinite H; simp only [localAnti,star_sum,star_smul,wordRep_star,hx,signC_def,star_intCast]

lemma localAnti_flag {n d : ℕ} {μ : YoungDiagram} (L : Fin (μ.colLen 0)→Fin d→ℂ) (t : Tableau n μ) (x : WordSpace n d)
    {H : Subgroup (Equiv.Perm (Fin n))} (h : H≤columnGroup t) :
    dotProduct (wordMap L (polytabloid t)) (localAnti (wordRep n d) H x)=(Nat.card H:ℂ)*dotProduct (wordMap L (polytabloid t)) x := by
  let := Fintype.ofFinite H
  have W (g : H) : dotProduct (wordMap L (polytabloid t)) (wordRep _ _ g.val x)=signC g.val*dotProduct (wordMap L (polytabloid t)) x := by
    have E := wordPair_move g.val⁻¹ (wordMap L (polytabloid t)) x
    rw [inv_inv,←(wordMap L).isIntertwining,polytabloid_alternating t ⟨g.val⁻¹,h (H.inv_mem g.property)⟩,map_smul,smul_dotProduct,signC_inv] at E
    exact E.symm
  simp only [localAnti,dotProduct_sum,dotProduct_smul,W,smul_eq_mul,←mul_assoc,signC_mul_self,one_mul,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]

#print axioms localAnti_eigen
#print axioms localAnti_flag
end
end KiwiLean.S0047.Slonim
