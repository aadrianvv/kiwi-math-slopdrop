import KiwiLean.P25b.Coordinates

/-! R408 §3. Only finitely many path transfers occur up to a change
of input coordinates. A code records the individual guard images,
the domain image and the image of the complement of the omissions.
A single such code controls every tuple length. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
open scoped Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {S : Set α} {O : Finset (Set α)}
    {F E U : Finset α} {e d : α → α} {p q : Equiv.Perm α}

theorem Pack.bounded_names (r : Pack G O) (laws : RowLaws G) :
    ∃ B : Finset α, B.card ≤ O.card * 5 ∧ Stable (guard G B) (ClearOf O) := by
  classical
  choose D small s _ using (fun X : O =>
    (r.holes X.val X.property).names (D := ∅) laws (by simp))
  refine ⟨univ.biUnion D,(card_biUnion_le_card_mul _ D 5 (fun i _ => small i)).trans
    (by simp),?_⟩
  intro g hg z hz Y hy
  let i : O := ⟨Y,hy⟩
  have sub : g ∈ guard G (D i) := ⟨hg.1,fun t ht =>
    hg.2 t (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)⟩
  exact (s i).compl g sub z (hz Y hy)

abbrev Code (G : GroupOn α) (E U : Finset α) :=
  (E → U) × {X : Set α // Stable (strong G U) X} × {X : Set α // Stable (guard G U) X}

def Encodes (G : GroupOn α) (F E : Finset α) (S : Set α) (d : α → α) {U : Finset α}
    (c : Code G E U) :=
  ∃ (p : Equiv.Perm α) (O : Finset (Set α)), Record G F E S d p O ∧
    (∀ i : E, p i = (c.1 i).val) ∧ p '' S = c.2.1.val ∧ p '' ClearOf O = c.2.2.val

theorem Transit.encode [DecidableEq α] (t : Transit G F E S d)
    (laws : RowLaws G) (cl : Closed G)
    (norm : ∀ T : Finset α, T.card ≤ E.card + F.card * 5 → ∃ g ∈ strong G F, g • T ⊆ U) :
    ∃ c : Code G E U, Encodes G F E S d c := by
  obtain ⟨p,O,r⟩ := t.record
  obtain ⟨B,hB,s⟩ := r.pack.bounded_names laws
  have size : (p • (E ∪ B)).card ≤ E.card + F.card * 5 := by
    rw [card_smul_finset]
    exact (card_union_le ..).trans (Nat.add_le_add (le_refl _)
      (hB.trans (Nat.mul_le_mul_right _ r.bound)))
  obtain ⟨g,hg,b⟩ := norm _ size
  let q := g*p
  have hq : q ∈ G := G.mul_mem (residual_le (cl.fix _) hg).1 r.mem
  have sub : q • (E ∪ B) ⊆ U := by rwa [show q = g*p from rfl,mul_smul]
  rw [smul_finset_union] at sub
  have qe : q • E ⊆ U := subset_union_left.trans sub
  have qb : q • B ⊆ U := subset_union_right.trans sub
  have st : Stable (strong G U) (q '' S) :=
    (strong_stable cl hq t.stable).sub (strong_mono cl qe)
  have so : Stable (guard G U) (q '' ClearOf O) :=
    (s.conj hq).sub (fun _ m => ⟨m.1,fun z hz => m.2 z (qb hz)⟩)
  let c : Code G E U := (fun i => ⟨q i,qe (mem_smul_finset.mpr ⟨_,i.property,rfl⟩)⟩,
    ⟨_,st⟩,⟨_,so⟩)
  have eq : Agree (strong G F) (S ∩ ClearOf O) p q :=
    fun _ _ => ⟨g,hg,fun _ _ => rfl⟩
  refine ⟨c,q,O,⟨hq,r.pack,r.clear,?_,eq.symm.trans r.agree⟩,fun _ => rfl,rfl,rfl⟩
  intro X hx
  obtain ⟨z,hz,h⟩ := r.meet _ hx
  exact ⟨z,hz,show g (p z) ∈ F from ((residual_le (cl.fix _) hg).2 _ h).symm ▸ h⟩

theorem Encodes.compare [Countable α] {c : Code G E U}
    (a : Encodes G F E S d c) (b : Encodes G F E S e c)
    (td : Transit G F E S d) (te : Transit G F E S e)
    (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ) :
    ∃ u ∈ units G E S, Agree (strong G F) S (d ∘ u) e := by
  classical
  obtain ⟨p,P,r,f,s,h⟩ := a
  obtain ⟨q,Q,t,g,y,k⟩ := b
  let u := p⁻¹*q
  have hu : u ∈ units G E S := change_unit r.mem t.mem (fun z hz =>
    (f ⟨z,hz⟩).trans (g ⟨z,hz⟩).symm) (s.trans y.symm)
  have move : Set.MapsTo u (S ∩ ClearOf Q) (S ∩ ClearOf P) := by
    intro z hz
    refine ⟨unit_maps hu hz.1,?_⟩
    have mem : q z ∈ p '' ClearOf P := by rw [h,← k]; exact Set.mem_image_of_mem _ hz.2
    obtain ⟨w,hw,eq⟩ := mem
    exact (p.symm_apply_eq.mpr eq.symm).symm ▸ hw
  have est : Agree (strong G F) (S ∩ ClearOf Q) (d ∘ u) e := by
    have eq : p ∘ u = (q : α → α) := funext (fun z => p.apply_symm_apply _)
    have temp := (r.agree.input move).symm
    rw [eq] at temp
    exact temp.trans t.agree
  have lift : Lifts (strong G E) (strong G E) S u := by
    intro V _ w hw _
    refine ⟨_,strong_normal cl u hu.1 _ hw,?_⟩
    intro z _
    change u (w (u.symm (u z))) = _
    rw [u.symm_apply_apply]
  refine ⟨u,hu,?_⟩
  intro V hv
  obtain ⟨l,hl,out⟩ := t.pack.avoid laws cl o t.clear V
  have inside : Set.MapsTo l (↑V : Set α) S := fun _ hz => te.stable _ hl _ (hv hz)
  obtain ⟨i,hi,wi⟩ := (lift.comp td.lift (unit_maps hu)) V hv l hl inside
  obtain ⟨j,hj,wj⟩ := te.lift V hv l hl inside
  obtain ⟨z,hz,wz⟩ := est (V.image l) (by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨inside hv,out hv⟩)
  refine ⟨j⁻¹*z*i,Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hj) hz) hi,?_⟩
  intro v h
  change j.symm (z (i _)) = _
  rw [j.symm_apply_eq,wi v h,wj v h]
  exact wz _ (mem_image_of_mem _ h)

/-- Finitely many right-unit orbits at fixed endpoints, with no bound
on input arity and no finiteness assumption on the unit group. -/
theorem path_finiteness [Infinite α] [Countable α] (laws : RowLaws G)
    (cl : Closed G) (o : Oligo G Set.univ) (F E : Finset α) (S : Set α) :
    ∃ (C : Type u) (_ : Finite C) (code : {d // Transit G F E S d} → C),
      ∀ a b, code a = code b → ∃ u ∈ units G E S,
        Agree (strong G F) S (a.val ∘ u) b.val := by
  classical
  obtain ⟨U,norm⟩ := (strong_oligo (F := F) cl o).normalize (E.card + F.card * 5)
  let : Finite {X : Set α // Stable (strong G U) X} := (strong_oligo cl o).stable_sets
  let : Finite {X : Set α // Stable (guard G U) X} := (o.guard U (by simp)).stable_sets
  choose code hc using (fun d : {d // Transit G F E S d} => d.property.encode laws cl norm)
  refine ⟨Code G E U,inferInstance,code,?_⟩
  intro a b eq
  exact (hc a).compare (eq.symm ▸ hc b) a.property b.property laws cl o

#print axioms path_finiteness
end KiwiLean.P25b
