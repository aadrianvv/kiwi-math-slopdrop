import KiwiLean.S0047.EnlargedAllocationPairing

/-! A contained allocation block is killed by actual bottom alternation
versus the restriction of a strictly lower-height top type. The proof uses
transposition-fixed spans of row words, without any LR branching oracle. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {n : ℕ} {μ : YoungDiagram}
abbrev Sq (a : Tableau n μ) := Specht a⊗[ℂ]Specht a
abbrev sqRep (a : Tableau n μ) := (spechtRep a).tprod (spechtRep a)
variable (a : Tableau n μ) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))

lemma mixed_add_l (x z y : Sq a) : mixed a J (x+z) y=mixed a J x y+mixed a J z y :=by
  simp [mixed,add_dotProduct]
lemma mixed_add_r (x y z : Sq a) : mixed a J x (y+z)=mixed a J x y+mixed a J x z :=by
  simp [mixed,dotProduct_add]
lemma mixed_smul_l (c:ℂ) (x y : Sq a) : mixed a J (c • x) y=c*mixed a J x y :=by
  simp [mixed,smul_dotProduct]
lemma mixed_smul_r (c:ℂ) (x y : Sq a) : mixed a J x (c • y)=star c*mixed a J x y :=by
  simp [mixed,dotProduct_smul]
lemma mixed_zero_l (y : Sq a) : mixed a J 0 y=0 :=by
  unfold mixed;rw [(leftSignTwist (spechtRep a) J).map_zero,(TensorProduct.comm ℂ _ _).map_zero,map_zero (spechtTensorMap a a),zero_dotProduct]
lemma mixed_zero_r (x : Sq a) : mixed a J x 0=0 :=by
  unfold mixed;rw [(leftSignTwist (spechtRep a) J).map_zero,map_zero (spechtTensorMap a a),star_zero,dotProduct_zero]

def wordTwist (x : Sq a) := spechtTensorMap a a (leftSignTwist (spechtRep a) J x)
lemma mixed_eq (x y : Sq a) : mixed a J x y=
    dotProduct (pairFlip _ _ (wordTwist a J x)) (star (wordTwist a J y)) := by
  unfold mixed wordTwist;rw [pairFlip_spechtTensorMap]
lemma wordTwist_move (g : Equiv.Perm (Fin n)) (x : Sq a) :
    wordTwist a J (sqRep a g x)=signC g • wordRep _ _ g (wordTwist a J x) :=by
  unfold wordTwist sqRep; rw [leftSignTwist_act,map_smul,(spechtTensorMap a a).isIntertwining]

lemma mixed_move (g : Equiv.Perm (Fin n)) (x y : Sq a) :
    mixed a J (sqRep a g x) y=mixed a J x (sqRep a g⁻¹ y) :=by
  rw [mixed_eq,mixed_eq,wordTwist_move,wordTwist_move,map_smul,(pairFlip _ _).isIntertwining,
    smul_dotProduct,wordPair_move,star_smul,wordRep_star,dotProduct_smul,signC_inv]
  simp only [signC_def,star_intCast]

def low {h:ℕ} (u: Fin h ↪ Fin n) : Submodule ℂ (Sq a) :=
  Submodule.span ℂ {y | ∃i j, i≠j ∧ sqRep a (Equiv.swap (u i) (u j)) y=y}

theorem mixed_low {h:ℕ} (u:Fin h ↪ Fin n) (x y : Sq a)
    (anti : ∀i j,i≠j → sqRep a (Equiv.swap (u i) (u j)) x = -x)
    (small : y ∈ low a u) : mixed a J x y=0 :=by
  induction small using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,j,ne,fixed⟩:=hy
    have E:=mixed_move a J (Equiv.swap (u i) (u j)) x y
    rw [anti i j ne,Equiv.swap_inv,fixed,←neg_one_smul ℂ x,mixed_smul_l,neg_one_mul] at E
    exact CharZero.neg_eq_self_iff.mp E
  | zero => exact mixed_zero_r a J x
  | add y z _ _ hy hz => rw [mixed_add_r,hy,hz,add_zero]
  | smul c y _ hy => rw [mixed_smul_r,hy,mul_zero]

/-- Every local image of a genuinely lower-height Specht representation lies
in the fixed-by-some-swap span. The relabelled subgroup is embedded solely
on the selected h labels, not assumed to be the full symmetric group. -/
theorem low_of_top_specht {N h : ℕ} {ν : YoungDiagram} (t : Tableau N ν) (small : ν.colLen 0<h)
    (u : Fin h ↪ Fin n) (v : Fin h ↪ Fin N) (A : Specht t →ₗ[ℂ] Sq a)
    (equiv : ∀i j,i≠j → ∀x,sqRep a (Equiv.swap (u i) (u j)) (A x)=
        A (spechtRep t (Equiv.swap (v i) (v j)) x)) (x : Specht t) :
    A x ∈ low a u :=by
  classical
  let pr := subrepProject (spechtSub t) (fun _ hz=>cyclic_star _ (polytabloid_real t) hz)
  let F:=A.comp pr.toLinearMap
  have equ (i j) (ne:i≠j) (y) : sqRep a (Equiv.swap (u i) (u j)) (F y)=F (wordRep _ _ (Equiv.swap (v i) (v j)) y) :=by
    change sqRep a _ (A (pr y)) = A (pr (wordRep N (ν.colLen 0) (Equiv.swap (v i) (v j)) y))
    rw [equiv i j ne];exact congrArg A (LinearMap.congr_fun (pr.isIntertwining' (Equiv.swap (v i) (v j))) y).symm
  have base (w : Fin N → Fin (ν.colLen 0)) : F (Pi.single w 1) ∈ low a u :=by
    obtain ⟨i,j,ne,c⟩ : ∃i j,i≠j ∧ w (v i)=w (v j) := by
      by_contra hn;push Not at hn
      have inj : Function.Injective (w ∘ v) :=by intro i j e;by_contra ne;exact hn i j ne e
      have H:=Fintype.card_le_of_injective (w ∘ v) inj;simp only [Fintype.card_fin] at H;omega
    refine Submodule.subset_span ⟨i,j,ne,?_⟩
    rw [equ i j ne,wordRep_single,Equiv.swap_inv]
    congr 2;funext z;by_cases l:z=v i
    · subst z;simpa only [Function.comp_apply,Equiv.swap_apply_left] using c.symm
    by_cases r:z=v j
    · subst z;simpa only [Function.comp_apply,Equiv.swap_apply_right] using c
    simp [l,r,Equiv.swap_apply_of_ne_of_ne]
  have H : x.val=∑w,x.val w • (Pi.single w 1 : WordSpace N (ν.colLen 0)) :=by funext w;simp [Pi.single_apply]
  have mem : F x.val∈low a u :=by
    rw [H,map_sum];exact Submodule.sum_mem _ (fun w _=> map_smul F _ _ ▸ (low a u).smul_mem _ (base w))
  suffices q:F x.val=A x from q ▸ mem
  exact congrArg A (subrepProject_subtype (spechtSub t) _ x)

#print axioms mixed_move
#print axioms mixed_low
#print axioms low_of_top_specht
end
end KiwiLean.S0047.Allocation
