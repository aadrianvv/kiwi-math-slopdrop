import KiwiLean.S0047.EnlargedPacketOrbit
import KiwiLean.S0047.SlonimSpechtBlocks

/-! A genuine local two-packet product whose bottom Specht type has at
least h rows and whose top type has fewer than h rows belongs to the
selected twisted-test span. Each local factor is inserted on its own
actual set of labels. Other packets can be fixed arbitrarily during
this argument, without a restriction on their types or signs. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {n b t h k:ℕ} {α β γ:YoungDiagram}
variable (a:Tableau n α) (B:Tableau b β) (T:Tableau t γ)
variable (bot:Fin b ↪ Fin n) (top:Fin t ↪ Fin n)

private lemma column_alt (S:Tableau b β) (height:h≤β.colLen 0)
    (i j:Fin h) (ne:i≠j) :
    spechtRep B (Equiv.swap (Slonim.bottomColumn S height i) (Slonim.bottomColumn S height j)) (pv B S) = -pv B S :=by
  let u:=Slonim.bottomColumn S height
  have hc (z:Fin h) : (S (u z)).val.2=0:=by
    change (S (S.symm ⟨(z.val,0),YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le z.isLt height)⟩)).val.2=0
    rw [Equiv.apply_symm_apply]
  have hg:Equiv.swap (u i) (u j)∈columnGroup S:=by
    intro w
    by_cases wi:w=u i
    · subst w; simp [hc]
    by_cases wj:w=u j
    · subst w; simp [hc]
    rw [Equiv.swap_apply_of_ne_of_ne wi wj]
  have nz:u i≠u j:=fun eq=>ne (u.injective eq)
  apply Subtype.ext
  change wordRep b _ (Equiv.swap (u i) (u j)) (polytabloid S)= -(polytabloid S)
  have e:=polytabloid_alternating S ⟨_,hg⟩
  have se:signC (Equiv.swap (u i) (u j))= -1:=by simp [signC_def,Equiv.Perm.sign_swap nz]
  rw [se,neg_one_smul] at e
  exact e

theorem local_bilinear_selected (height:h≤β.colLen 0) (small:γ.colLen 0<h)
    (F:Specht B→ₗ[ℂ](Specht T→ₗ[ℂ] Sq a))
    (pack:∀ x y,F x y∈packetSpace a k (Set.range bot) (Set.range top))
    (be:∀ i j, i≠j→∀ x y,
      sqRep a (Equiv.swap (bot i) (bot j)) (F x y)=F (spechtRep B (Equiv.swap i j) x) y)
    (te:∀ i j, i≠j→∀ x y,
      sqRep a (Equiv.swap (top i) (top j)) (F x y)=F x (spechtRep T (Equiv.swap i j) y))
    (x:Specht B) (y:Specht T) : F x y∈selectedSpan a k h :=by
  classical
  have base (S:Tableau b β) : F (pv B S) y∈selectedSpan a k h :=by
    let u:=Slonim.bottomColumn S height
    apply Submodule.subset_span
    refine ⟨Set.range bot,Set.range top,u.trans bot,?_,pack _ _,?_,?_⟩
    · rintro _ ⟨i,rfl⟩;exact ⟨u i,rfl⟩
    · intro i j ne
      change sqRep a (Equiv.swap (bot (u i)) (bot (u j))) (F (pv B S) y)=_
      rw [be _ _ (fun eq=>ne (u.injective eq)),column_alt B S height i j ne]
      have N : (-1:ℂ) • pv B S = -pv B S := by
        apply Subtype.ext
        funext w
        change (-1:ℂ)*(pv B S).val w= -(pv B S).val w
        ring
      calc F (-pv B S) y = F ((-1:ℂ) • pv B S) y := congrArg (fun z=>F z y) N.symm
        _ = - F (pv B S) y := by
          rw [map_smul,LinearMap.smul_apply]
          exact neg_one_smul ℂ (F (pv B S) y)
    · intro v hv
      choose q hq using fun i:Fin h=>hv (Set.mem_range_self i)
      have inj:Function.Injective q:=fun i j eq=>v.injective ((hq i).symm.trans ((congrArg top eq).trans (hq j)))
      let e:Fin h↪Fin t:=⟨q,inj⟩
      exact low_of_top_specht a T small v e (F (pv B S)) (fun i j ne z=>by
        rw [←hq i,←hq j]
        exact te _ _ (fun eq=>ne (inj eq)) _ _) y
  let pr:=subrepProject (spechtSub B) (fun _ hz=>cyclic_star _ (polytabloid_real B) hz)
  let A:WordSpace b (β.colLen 0)→ₗ[ℂ] Sq a := {
    toFun := fun z => F (pr z) y
    map_add' := by intro z w; rw [map_add,map_add];rfl
    map_smul' := by intro c z; rw [map_smul,map_smul];rfl }
  have aux:∀z∈(spechtSub B).toSubmodule,A z∈selectedSpan a k h:=by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g,rfl⟩:=hz
      let S:=relabel g B
      have E:wordRep _ _ g (polytabloid B)=polytabloid S:=by
        exact (polytabloid_action B g).symm
      change A (wordRep _ _ g (polytabloid B))∈selectedSpan a k h
      rw [E]
      change F (pr (polytabloid S)) y∈selectedSpan a k h
      rw [show pr (polytabloid S)=pv B S from subrepProject_subtype (spechtSub B) _ (pv B S)]
      exact base S
    | zero=>rw [map_zero];exact Submodule.zero_mem _
    | add z w _ _ hz hw=>rw [map_add];exact Submodule.add_mem _ hz hw
    | smul c z _ hz=>rw [map_smul];exact Submodule.smul_mem _ c hz
  have H:=aux x.val x.property
  change F (pr x.val) y∈selectedSpan a k h at H
  have E:pr x.val=x:=subrepProject_subtype (spechtSub B) _ x
  exact E ▸ H

#print axioms local_bilinear_selected
end
end KiwiLean.S0047.Allocation
