import KiwiLean.R418.SetIndiscernible
import KiwiLean.R418.TupleCodingGrowth
import KiwiLean.R418.StronglyMinimalOrbitGeometry
import Mathlib.Logic.Equiv.Fintype

/-! A hidden unordered pair cannot be singled out by a real over an infinite
totally indiscernible set at finite normalized lower growth. The set need not
be definable: finite matching on it suffices to realize every cell of a grid. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction
universe u
variable {α:Type u}

theorem finite_set_relabelling {G:Subgroup (Equiv.Perm α)} {A:Set α} {D:Finset α}
    (ind:SetIndiscernible G A D) (p:Equiv.Perm A) (F:Finset A):
    ∃g:G,Fixes G D g ∧ ∀x∈F,g.val x.val=(p x).val := by
  let a:=Function.Embedding.subtype (·∈F)
  obtain ⟨g,hg,fg,move⟩:=set_indisc_index ind a (a.trans p.toEmbedding)
  exact ⟨⟨g,hg⟩,fg,fun x hx=>move ⟨x,hx⟩⟩

theorem real_grid_implies_top [Infinite α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (D:Finset α) (R:α→α→α→Prop)
    (inv:∀g:G,Fixes G D g→∀t x y,R (g.val t) (g.val x) (g.val y)↔R t x y)
    (grids:∀m,∃a b:Fin m→α,∃c:Fin m×Fin m→α,∀i j z,R (c z) (a i) (b j) ↔ z=(i,j)):
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  apply anchored_grids_liminf_top G D.card 2
  intro m n room
  obtain ⟨a,b,c,cell⟩:=grids m
  let P:=D∪(univ.image a∪univ.image b)
  let C:=univ.image c
  have ci:Function.Injective c:=by
    intro z w e
    exact ((cell _ _ w).mp (e ▸ (cell z.1 z.2 z).mpr rfl)).symm
  have cc:C.card=m^2:=by simp only [C,card_image_of_injective _ ci,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  have budget:P.card≤D.card+m*2:=calc
    P.card≤D.card+(univ.image a∪univ.image b).card:=card_union_le _ _
    _ ≤D.card+((univ.image a).card+(univ.image b).card):=Nat.add_le_add_left (card_union_le _ _) _
    _ ≤D.card+m*2:=Nat.add_le_add_left ((Nat.add_le_add card_image_le card_image_le).trans (by simp [mul_two])) _
  refine ⟨P.card,budget,?_⟩
  rw [←cc]
  let : Finite (TupleOrbits G α n):=oligo n
  apply anchored_cell_orbit_count G P C (budget.trans room)
  intro g fg x hx y hy xy
  obtain ⟨z,_,rfl⟩:=mem_image.mp hx; obtain ⟨w,_,rfl⟩:=mem_image.mp hy
  have h:=inv g (fun d hd=>fg d (mem_union_left _ hd)) (c z) (a z.1) (b z.2)
  rw [xy,fg _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem a (mem_univ _)))),
    fg _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem b (mem_univ _))))] at h
  exact congrArg c ((cell _ _ _).mp (h.mpr ((cell _ _ _).mpr rfl))).symm

/-- The order on the selected pair can be forgotten. The rigid grid is bipartite,
so swapping the two addresses cannot imitate another cell. -/
theorem exclusive_pair_trace_implies_top [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (D:Finset α) (ind:SetIndiscernible G A D)
    (R:α→α→α→Prop) (inv:∀g:G,Fixes G D g→∀t x y,R (g.val t) (g.val x) (g.val y)↔R t x y)
    (y:α) (a b:A) (diff:a≠b) (yes:R y a.val b.val)
    (only:∀v w:A,v≠w→R y v.val w.val→(v=a ∧ w=b)∨(v=b ∧ w=a)):
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  apply real_grid_implies_top G oligo D R inv
  intro m
  let T:=Fin m ⊕ Fin m
  let f:T↪A:=(Fintype.equivFin T).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding A))
  let l (i:Fin m):A:=f (.inl i); let r (j:Fin m):A:=f (.inr j)
  have lr (i j:Fin m):l i≠r j:=by
    intro e; have eq: (Sum.inl i:T)=Sum.inr j:=f.injective e; cases eq
  have markers (z:Fin m×Fin m):∃c,∀i j,R c (l i).val (r j).val↔z=(i,j):=by
    let src:Bool→A:=fun u=>cond u b a
    let dest:Bool→A:=fun u=>cond u (r z.2) (l z.1)
    have si:Function.Injective src:=by intro v w h; cases v <;> cases w <;> first | rfl | exact (diff h).elim | exact (diff h.symm).elim
    have di:Function.Injective dest:=by intro v w h; cases v <;> cases w <;> first | rfl | exact (lr _ _ h).elim | exact (lr _ _ h.symm).elim
    obtain ⟨σ,move⟩:=Equiv.Perm.exists_extending_pair src dest si di
    have sa:σ a=l z.1:=move false; have sb:σ b=r z.2:=move true
    let P:=univ.image (fun i:T=>σ.symm (f i))
    obtain ⟨g,fg,gm⟩:=finite_set_relabelling ind σ P
    have atF (v:T):g.val (σ.symm (f v)).val=(f v).val:=(gm _ (mem_image_of_mem _ (mem_univ v))).trans (congrArg Subtype.val (σ.apply_symm_apply _))
    refine ⟨g.val y,fun i j=>?_⟩
    have eq:=inv g fg y (σ.symm (l i)).val (σ.symm (r j)).val
    rw [atF (.inl i),atF (.inr j)] at eq
    refine eq.trans ⟨fun h=>?_,?_⟩
    · obtain one|one:=only (σ.symm (l i)) (σ.symm (r j)) (fun e=>lr i j (σ.symm.injective e)) h
      · have ll:l i=l z.1:=(σ.symm_apply_eq.mp one.1).trans sa
        have rr:r j=r z.2:=(σ.symm_apply_eq.mp one.2).trans sb
        exact (Prod.ext (Sum.inl.inj (f.injective ll)) (Sum.inr.inj (f.injective rr))).symm
      · exact (lr i z.2 ((σ.symm_apply_eq.mp one.1).trans sb)).elim
    · rintro rfl
      simpa only [←sa,←sb,σ.symm_apply_apply] using yes
  choose c hc using markers
  exact ⟨fun i=>(l i).val,fun j=>(r j).val,c,fun i j z=>hc z i j⟩

#print axioms real_grid_implies_top
#print axioms exclusive_pair_trace_implies_top
end KiwiLean.R418.CanonicalLayers
