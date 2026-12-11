module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

def seriesBaseFamily (A B : Matroid E) (p : E) (S : Set E) : Prop :=
  ∃ A' B', A.IsBase A' ∧ B.IsBase B' ∧ ¬(p∈A' ∧ p∈B') ∧ S=A'∪B'

omit [Finite E] in
theorem seriesBaseFamily_swap (A B : Matroid E) (p : E) (S : Set E) :
    seriesBaseFamily A B p S ↔ seriesBaseFamily B A p S := by
  constructor <;> rintro ⟨X,Y,hX,hY,hXY,rfl⟩ <;>
    exact ⟨Y,X,hY,hX,fun h => hXY h.symm,union_comm _ _⟩

omit [Finite E] in
theorem series_overlap {A B : Matroid E} {p : E} (h : A.E ∩ B.E={p})
    {X Y : Set E} (hX : A.IsBase X) (hY : B.IsBase Y) {e : E} (hx : e∈X) (hy : e∈Y) : e=p := by
  have H : e∈A.E∩B.E := ⟨hX.subset_ground hx,hY.subset_ground hy⟩
  rwa [h,mem_singleton_iff] at H

omit [Finite E] in
theorem seriesBaseFamily_exchange_left {A B : Matroid E} {p x : E} (h : A.E ∩ B.E={p})
    {X Y X' Y' : Set E} (hX : A.IsBase X) (hY : B.IsBase Y)
    (hX' : A.IsBase X') (hY' : B.IsBase Y') (hP : ¬(p∈X ∧ p∈Y))
    (hP' : ¬(p∈X' ∧ p∈Y')) (hx : x∈X) (hnx : x∉X'∪Y') :
    ∃ z∈(X'∪Y') \ (X∪Y), seriesBaseFamily A B p (insert z ((X∪Y) \ {x})) := by
  have hxY : x∉Y := fun hy => by
    have H := series_overlap h hX hY hx hy
    subst x
    exact hP ⟨hx,hy⟩
  obtain ⟨y,⟨hy,hny⟩,hXY⟩ := hX.exchange hX' ⟨hx,fun hx' => hnx (Or.inl hx')⟩
  by_cases hyY : y∈Y
  · have hyP : y=p := series_overlap h hX' hY hy hyY
    subst y
    have hPY' : p∉Y' := fun h => hP' ⟨hy,h⟩
    obtain ⟨z,⟨hz,hnz⟩,hZY⟩ := hY.exchange hY' ⟨hyY,hPY'⟩
    have hzP : z≠p := fun h => hnz (h ▸ hyY)
    have hzX : z∉X := fun hzX => hzP (series_overlap h hX hY' hzX hz)
    refine ⟨z,⟨Or.inr hz,fun H => H.elim hzX hnz⟩,
      ⟨insert p (X\{x}),insert z (Y\{p}),hXY,hZY,?_,?_⟩⟩
    · rintro ⟨_,H⟩
      simp [Ne.symm hzP] at H
    · ext u
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff,mem_union]
      by_cases up : u=p
      · subst u
        have hxp : p≠x := fun e => hxY (e ▸ hyY)
        simp [hxp,hyY,Ne.symm hzP]
      · by_cases ux : u=x
        · subst u
          simp [up,hxY]
        · tauto
  · refine ⟨y,⟨Or.inl hy,fun H => H.elim hny hyY⟩,⟨insert y (X\{x}),Y,hXY,hY,?_,?_⟩⟩
    · rintro ⟨H,hpY⟩
      rcases Set.mem_insert_iff.mp H with H | H
      · exact hyY (H ▸ hpY)
      · exact hP ⟨H.1,hpY⟩
    · ext u
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff,mem_union]
      by_cases ux : u=x
      · subst u
        simp [hxY]
      · tauto

omit [Finite E] in
theorem seriesBaseFamily_exchange {A B : Matroid E} {p x : E} (h : A.E ∩ B.E={p})
    {S T : Set E} (hs : seriesBaseFamily A B p S) (ht : seriesBaseFamily A B p T)
    (hx : x∈S\T) :
    ∃ z∈T\S, seriesBaseFamily A B p (insert z (S\{x})) := by
  obtain ⟨X,Y,hX,hY,hP,rfl⟩ := hs
  obtain ⟨X',Y',hX',hY',hP',rfl⟩ := ht
  rcases hx.1 with hxl | hxr
  · exact seriesBaseFamily_exchange_left h hX hY hX' hY' hP hP' hxl hx.2
  · have H : B.E ∩ A.E={p} := (inter_comm _ _).trans h
    obtain ⟨z,hz,hzB⟩ := seriesBaseFamily_exchange_left H hY hX hY' hX'
      (fun h => hP h.symm) (fun h => hP' h.symm) hxr (by simpa [union_comm] using hx.2)
    exact ⟨z,by simpa [union_comm] using hz,
      by simpa [union_comm] using (seriesBaseFamily_swap B A p _).mp hzB⟩

#print axioms seriesBaseFamily_exchange

omit [Finite E] in
theorem exists_base_avoiding {M : Matroid E} {p : E} (h : ¬M.IsColoop p) :
    ∃ B, M.IsBase B ∧ p∉B := by simpa [isColoop_iff_forall_mem_isBase] using h

noncomputable def seriesJoin (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) : Matroid E :=
  Matroid.ofIsBaseOfFinite (Set.toFinite (A.E∪B.E)) (seriesBaseFamily A B p)
    (by
      obtain ⟨X,hX,hxp⟩ := exists_base_avoiding hA
      obtain ⟨Y,hY,hyp⟩ := exists_base_avoiding hB
      exact ⟨X∪Y,X,Y,hX,hY,fun H => hxp H.1,rfl⟩)
    (fun X Y hX hY e he => seriesBaseFamily_exchange h hX hY he)
    (by rintro Z ⟨X,Y,hX,hY,_,rfl⟩; exact union_subset_union hX.subset_ground hY.subset_ground)

@[simp] theorem seriesJoin_ground (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) :
    (seriesJoin A B p h hA hB).E=A.E∪B.E := rfl

theorem seriesJoin_base (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) (X : Set E) :
    (seriesJoin A B p h hA hB).IsBase X ↔ seriesBaseFamily A B p X := Iff.rfl

noncomputable def parallelJoin (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : A.IsNonloop p) (hB : B.IsNonloop p) : Matroid E :=
  (seriesJoin A✶ B✶ p (by simpa only [dual_ground]) (fun k => (A.not_isLoop_iff hA.mem_ground).mpr hA
      (dual_isColoop_iff_isLoop.mp k)) (fun k => (B.not_isLoop_iff hB.mem_ground).mpr hB
      (dual_isColoop_iff_isLoop.mp k)))✶

@[simp] theorem parallelJoin_ground (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : A.IsNonloop p) (hB : B.IsNonloop p) :
    (parallelJoin A B p h hA hB).E=A.E∪B.E := rfl

#print axioms seriesJoin_base
end KiwiLean.Speyer.Structure
