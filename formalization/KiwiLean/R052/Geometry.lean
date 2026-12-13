module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import KiwiLean.R052.Reduction
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Data.Finset.Sort

@[expose] public section

open Finset
open Module
namespace KiwiLean.R052

noncomputable section
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def ambient (P : Finset V) : Hull P (finrank ℝ V + 1) where
  cl S := P.filter (· ∈ convexHull ℝ (S : Set V))
  ext := fun {S} h x hx => mem_filter.mpr ⟨h hx, subset_convexHull ℝ _ hx⟩
  mono := by
    intro S T h y hy
    obtain ⟨hp,hm⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hp, convexHull_mono (coe_subset.mpr h) hm⟩
  inside _ := filter_subset ..
  trans := by
    intro A B h y hy
    obtain ⟨hp,hm⟩ := mem_filter.mp hy
    have sub : (A : Set V) ⊆ convexHull ℝ (B : Set V) := fun _ hx =>
      (mem_filter.mp (h hx)).2
    exact mem_filter.mpr ⟨hp,convexHull_min sub (convex_convexHull ..) hm⟩
  small := by
    intro S y hy
    obtain ⟨hp,hm⟩ := mem_filter.mp hy
    rw [convexHull_eq_union] at hm
    simp only [Set.mem_iUnion, exists_prop] at hm
    obtain ⟨T,ts,ind,ht⟩ := hm
    have hc := ind.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le _) 1)
    exact ⟨T,coe_subset.mp ts,by simpa using hc,mem_filter.mpr ⟨hp,ht⟩⟩

theorem mem_cl {P S : Finset V} {x : V} :
    x ∈ (ambient P).cl S ↔ x ∈ P ∧ x ∈ convexHull ℝ (S : Set V) := mem_filter

omit [FiniteDimensional ℝ V] in
private theorem cut_size (X : Finset V) (f : V →ₗ[ℝ] ℝ)
    (inj : Set.InjOn f ↑X) (a : ℕ) (ha : a ≤ X.card) :
    ∃ c : ℝ, (X.filter (fun x => f x ≤ c)).card = a := by
  induction a with
  | zero =>
    by_cases h : X.Nonempty
    · obtain ⟨z,_,hz⟩ := X.exists_min_image f h
      refine ⟨f z - 1,card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)⟩
      intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      linarith [hz y hy]
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ a ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    let T := X.filter (fun x => f x ≤ c)
    have ht : T.card = a := hc
    have big := card_sdiff_add_card_eq_card (show T ⊆ X from filter_subset ..)
    obtain ⟨z,hz,low⟩ := (X \ T).exists_min_image f (card_pos.mp (by omega))
    obtain ⟨zx,zt⟩ := mem_sdiff.mp hz
    have cz : c < f z := lt_of_not_ge (fun h => zt (mem_filter.mpr ⟨zx,h⟩))
    refine ⟨f z, ?_⟩
    have eq : X.filter (fun x => f x ≤ f z) = insert z T := by
      ext y
      rw [mem_filter,mem_insert]
      constructor
      · rintro ⟨yx,le⟩
        by_cases yt : y ∈ T
        · exact Or.inr yt
        exact Or.inl (inj yx zx (le.antisymm (low y (mem_sdiff.mpr ⟨yx,yt⟩))))
      · rintro (rfl|yt)
        · exact ⟨zx,le_rfl⟩
        exact ⟨(mem_filter.mp yt).1, (mem_filter.mp yt).2.trans cz.le⟩
    rw [eq,card_insert_of_notMem zt,ht]

theorem split_ambient (P : Finset V) : CanSplit (ambient P) := by
  intro X xp a b h
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let I := {p : X × X // p.1 ≠ p.2}
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => p.val.1.val - p.val.2.val)
    (fun p => sub_ne_zero.mpr (fun e => p.property (Subtype.ext e)))
  have inj : Set.InjOn f ↑X := by
    intro x hx y hy eq
    by_contra hn
    let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun e => hn (congrArg Subtype.val e)⟩
    apply hf i
    change f (x-y) = 0
    rw [map_sub,eq,sub_self]
  obtain ⟨c,hc⟩ := cut_size X f inj a (by omega)
  let A := X.filter (fun x => f x ≤ c)
  have ax : A ⊆ X := filter_subset ..
  have cnt := card_sdiff_add_card_eq_card ax
  have ac : A.card = a := hc
  obtain ⟨B,hb,bc⟩ := exists_subset_card_eq (show b ≤ (X \ A).card by omega)
  let L := P.filter (fun x => f x ≤ c)
  let R := P.filter (fun x => c < f x)
  refine ⟨L,R,?_,?_,?_,?_,A,ax,?_,ac,B,hb.trans sdiff_subset,?_,bc⟩
  · ext x
    simp only [L,R,mem_union,mem_filter]
    rcases le_or_gt (f x) c with h|h <;> simp [h]
  · intro s sl sr x hx
    exact ((mem_filter.mp (sr hx)).2.not_ge (mem_filter.mp (sl hx)).2).elim
  · intro x hx
    obtain ⟨hp,hm⟩ := mem_cl.mp hx
    exact mem_filter.mpr ⟨hp,convexHull_min (fun _ hy => (mem_filter.mp hy).2)
      (convex_halfSpace_le f.isLinear c) hm⟩
  · intro x hx
    obtain ⟨hp,hm⟩ := mem_cl.mp hx
    exact mem_filter.mpr ⟨hp,convexHull_min (fun _ hy => (mem_filter.mp hy).2)
      (convex_halfSpace_gt f.isLinear c) hm⟩
  · exact fun _ h => mem_filter.mpr ⟨xp (ax h),(mem_filter.mp h).2⟩
  · intro y hy
    obtain ⟨yx,ya⟩ := mem_sdiff.mp (hb hy)
    exact mem_filter.mpr ⟨xp yx,lt_of_not_ge (fun e => ya (mem_filter.mpr ⟨yx,e⟩))⟩

def GeneralPosition (P : Finset V) :=
  ∀ T ⊆ P, T.card ≤ finrank ℝ V + 1 → AffineIndepOn ℝ id (T : Set V)

omit [FiniteDimensional ℝ V] in
theorem avoids_span {P F : Finset V} (gp : GeneralPosition P)
    (fp : F ⊆ P) (fc : F.card ≤ finrank ℝ V) {y : V} (yp : y ∈ P) (yf : y ∉ F) :
    y ∉ affineSpan ℝ (F : Set V) := by
  have hi := gp (insert y F) (insert_subset yp fp)
    (by rw [card_insert_of_notMem yf]; omega)
  rw [coe_insert] at hi
  simpa using ((affineIndepOn_insert ℝ (p := id) (s := (F : Set V)) yf).mp hi).2

omit [FiniteDimensional ℝ V] in
private theorem face_exclusion (F : Finset V) (y a b : V) (f : V →ₗ[ℝ] ℝ)
    (out : y ∉ affineSpan ℝ (F : Set V))
    (flat : ∀ x ∈ F, f x = f y) (ha : f y < f a) (hb : f y < f b) :
    y ∉ convexHull ℝ (↑(F ∪ {a,b}) : Set V) := by
  let S := convexHull ℝ (F : Set V)
  let W := {x : V | f y ≤ f x ∧ (f y = f x → x ∈ S)}
  have sub : (↑(F ∪ {a,b}) : Set V) ⊆ W := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨(flat x hx).ge,fun _ => subset_convexHull ℝ _ hx⟩
    · rcases mem_insert.mp hx with rfl|hx
      · exact ⟨ha.le,fun h => (ha.ne h).elim⟩
      · rw [mem_singleton.mp hx]
        exact ⟨hb.le,fun h => (hb.ne h).elim⟩
  have cw : Convex ℝ W := by
    intro u hu v hv s t hs ht st
    obtain ⟨lu,eu⟩ := hu
    obtain ⟨lv,ev⟩ := hv
    have ns := mul_nonneg hs (sub_nonneg.mpr lu)
    have nt := mul_nonneg ht (sub_nonneg.mpr lv)
    have formula : f (s • u + t • v) - f y = s * (f u - f y) + t * (f v - f y) := by
      simp only [map_add,map_smul,smul_eq_mul]
      linear_combination f y * st
    change f y ≤ _ ∧ _
    refine ⟨sub_nonneg.mp (formula.symm ▸ add_nonneg ns nt),fun eq => ?_⟩
    rcases hs.eq_or_lt with h|h
    · have h' : t = 1 := by linarith
      simpa [← h,h'] using ev (by simpa [← h,h'] using eq)
    rcases ht.eq_or_lt with g|g
    · have g' : s = 1 := by linarith
      simpa [← g,g'] using eu (by simpa [← g,g'] using eq)
    have zu : s * (f u - f y) = 0 := by linarith
    have zv : t * (f v - f y) = 0 := by linarith
    exact (convex_convexHull ℝ (F : Set V))
      (eu (sub_eq_zero.mp ((mul_eq_zero.mp zu).resolve_left h.ne')).symm)
      (ev (sub_eq_zero.mp ((mul_eq_zero.mp zv).resolve_left g.ne')).symm) hs ht st
  intro h
  exact out (convexHull_subset_affineSpan _ ((convexHull_min sub cw h).2 rfl))

/-- Quotient by the directions of the flat through the anchors and y.
A functional avoiding all remaining points gives the two colors. -/
theorem pencil_ambient (P : Finset V) (gp : GeneralPosition P) : Pencil (ambient P) := by
  intro F fp fc y yp yf
  let S := insert y F
  have sp : S ⊆ P := insert_subset yp fp
  have sc : S.card ≤ finrank ℝ V := by unfold S; rw [card_insert_of_notMem yf]; omega
  let A := affineSpan ℝ (S : Set V)
  have ys : y ∈ A := subset_affineSpan ℝ _ (show y ∈ S from mem_insert_self ..)
  let D := A.direction
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have nz (x : ↥(P \ S)) : D.mkQ (x.val - y) ≠ 0 := by
    obtain ⟨xp,xs⟩ := mem_sdiff.mp x.property
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact fun h => avoids_span gp sp sc xp xs
      ((AffineSubspace.vsub_right_mem_direction_iff_mem ys x.val).mp h)
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) _ nz
  let f := g.comp D.mkQ
  have flat (x) (hx : x ∈ F) : f x = f y := by
    have xs : x ∈ A := subset_affineSpan ℝ (S : Set V) (mem_insert_of_mem hx)
    have hz : D.mkQ (x-y) = 0 := (Submodule.Quotient.mk_eq_zero D).mpr
      (AffineSubspace.vsub_mem_direction xs ys)
    rw [← sub_eq_zero,← map_sub,LinearMap.comp_apply,hz,map_zero]
  have out := avoids_span gp fp (by omega) yp yf
  have away (x) (xp : x ∈ P) (xf : x ∉ F) (xy : y ≠ x) : f x ≠ f y := by
    rw [← sub_ne_zero,← map_sub]
    exact hg ⟨x,mem_sdiff.mpr ⟨xp,fun h => (mem_insert.mp h).elim xy.symm xf⟩⟩
  refine ⟨fun x => decide (f y < f x),?_⟩
  intro a ap af b bp bf _ no eq hm
  have ha := away a ap af (fun h => no (h.symm ▸ mem_insert_self ..))
  have hb := away b bp bf (fun h => no (by rw [h]; simp))
  have h := (mem_cl.mp hm).2
  by_cases e : f y < f a
  · have e' : f y < f b := by simpa [e] using eq
    exact face_exclusion F y a b f out flat e e' h
  · have e' : ¬ f y < f b := by simpa [e] using eq
    exact face_exclusion F y a b (-f) out (fun x hx => by simp [flat x hx])
      (neg_lt_neg (lt_of_le_of_ne (le_of_not_gt e) ha))
      (neg_lt_neg (lt_of_le_of_ne (le_of_not_gt e') hb)) h

#print axioms pencil_ambient
#print axioms split_ambient

end
end KiwiLean.R052
