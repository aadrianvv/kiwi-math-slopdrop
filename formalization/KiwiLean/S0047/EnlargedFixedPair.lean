import KiwiLean.S0047.EnlargedFerrersConfinement

/-! The disjoint-allocation part of the one-factor-twisted flip test on the
actual square of every self-conjugate Specht module. The assertions concern
complex Hermitian coefficients of actual polytabloids, in one fixed copy of
the source, not a posited matrix supported on the Ferrers diagram. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl
open scoped TensorProduct

variable {n : ℕ} {μ : YoungDiagram}
def pv (a s : Tableau n μ) : Specht a := ⟨polytabloid s,polytabloid_mem_all a s⟩

private lemma inColSwap (t : Tableau n μ) {i j : Fin n} (h : (t i).val.2=(t j).val.2) :
    Equiv.swap i j ∈ columnGroup t := by
  intro k
  by_cases u:k=i
  · subst k;simpa using h.symm
  by_cases u:k=j
  · subst k;simpa using h
  · rw [Equiv.swap_apply_of_ne_of_ne ‹k≠i› u]

theorem fixed_word (a s : Tableau n μ) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))
    (g : columnGroup s) :
    wordRep n (μ.colLen 0) g.val (J (pv a s)).val = (J (pv a s)).val := by
  have E : spechtRep a g.val (pv a s) = signC g.val • pv a s := Subtype.ext (polytabloid_alternating s g)
  have H := LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g.val) (pv a s)
  change J (spechtRep a g.val (pv a s)) = signC g.val • spechtRep a g.val (J (pv a s)) at H
  rw [E,map_smul] at H
  have N : signC g.val ≠ 0 := fun hz => by have h := signC_mul_self g.val;rw [hz,zero_mul] at h;exact zero_ne_one h
  exact congrArg (fun z : Specht a => z.val) (((smul_right_injective (Specht a) N) H).symm)

theorem fixed_transversal (a s t : Tableau n μ) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))
    (nz : dotProduct (J (pv a s)).val (polytabloid t) ≠ 0) :
    Function.Injective fun i => ((s i).val.2,(t i).val.2) := by
  intro i j e
  by_contra hij
  change ((s i).val.2,(t i).val.2)=((s j).val.2,(t j).val.2) at e
  let g:=Equiv.swap i j
  have hs:g∈columnGroup s:=inColSwap s (Prod.mk.inj e).1
  have ht:g∈columnGroup t:=inColSwap t (Prod.mk.inj e).2
  have M:=wordPair_move g (J (pv a s)).val (polytabloid t)
  have H:wordRep n _ g⁻¹ (polytabloid t) = signC g⁻¹ • polytabloid t :=
    polytabloid_alternating t ⟨g⁻¹,(columnGroup t).inv_mem ht⟩
  have odd:signC g = -1:=by simp [g,signC_def,Equiv.Perm.sign_swap hij]
  rw [fixed_word a s J ⟨g,hs⟩,H,dotProduct_smul,signC_inv,odd,smul_eq_mul,neg_one_mul] at M
  exact nz (CharZero.neg_eq_self_iff.mp M.symm)

theorem single_outside_zero (self : μ.transpose=μ) (a s t : Tableau n μ)
    (J : (spechtRep a).Equiv (signTwist (spechtRep a))) (x : Fin n) (k : ℕ)
    (short : μ.colLen (s x).val.2≤k) (outside : k≤(t x).val.2) :
    dotProduct (J (pv a s)).val (polytabloid t)=0 := by
  by_contra nz
  have trans : μ.transpose.transpose=μ.transpose :=congrArg YoungDiagram.transpose self
  have F:=tableau_transversal_member trans (transposeTableau s) (transposeTableau t) (fixed_transversal a s t J nz) x
  have M : ((s x).val.2,(t x).val.2)∈μ.transpose := F
  have R:=YoungDiagram.mem_iff_lt_rowLen.mp M
  rw [YoungDiagram.rowLen_transpose] at R;omega

#print axioms single_outside_zero
end
end KiwiLean.S0047.Allocation
