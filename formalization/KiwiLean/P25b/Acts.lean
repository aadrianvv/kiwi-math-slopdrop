import KiwiLean.P25b.Restrict

/-! R408 §5. A context both preserves the side entries on all input
moves and admits arbitrary replacement of the hole. The semantic law
permits retaining any prescribed subset of the side entries. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C : State P}
    {L M : Context P} {d e f : α → α} {a : Arrow B A} {b : Arrow C B}

theorem Arrow.Real.comp (x : a.Real) (y : b.Real) : (a.comp b).Real :=
  y.trans (x.input b.into)

def Arrow.identity (A : State P) : Arrow A A :=
  ⟨id,fun _ h => h,fun _ _ g hg _ => ⟨g,hg,fun _ _ => rfl⟩⟩

def Actual (x : Products P) (a : Arrow B A) :=
  x = a.code ∨ x = 1 ∧ B = A ∧ a.f = id

namespace Actual
variable {x y : Products P}

theorem comp (s : Actual x a) (t : Actual y b) : Actual (x*y) (a.comp b) := by
  rcases s with rfl|⟨rfl,rfl,ef⟩
  · rcases t with rfl|⟨rfl,rfl,bf⟩
    · exact .inl (a.code_comp b).symm
    rw [mul_one]
    have eq : a.comp b = a := by
      cases a; cases b
      simp only [Arrow.comp,Arrow.mk.injEq] at *
      rw [bf]
      rfl
    exact .inl (by rw [eq])
  rw [one_mul]
  have eq : a.comp b = b := by
    cases a; cases b
    simp only [Arrow.comp,Arrow.mk.injEq] at *
    rw [ef]
    rfl
  rwa [eq]

theorem paint (s : Actual x a) {n : ℕ} (u : Fin n → B.S) :
    x n (P25b.paint B u) = P25b.paint A (a.map u) := by
  rcases s with rfl|⟨rfl,rfl,ef⟩
  · exact a.correct u
  have eq : a.map u = u := by
    funext i
    apply Subtype.ext
    exact congrFun ef _
  rw [eq]
  rfl

theorem states (s : Actual x a) (t : Actual x b) : A = B ∧ B = C := by
  let z : Fin 0 → C.S := Fin.elim0
  have eq : B = C := by
    by_contra ne
    have test := t.paint z
    rcases s with rfl|⟨rfl,_,_⟩
    · rw [a.wrong (Ne.symm ne)] at test
      contradiction
    change P25b.paint C z = P25b.paint B (b.map z) at test
    exact ne (congrArg Sigma.fst (Option.some.inj test)).symm
  subst C
  have test := (s.paint z).symm.trans (t.paint z)
  exact ⟨congrArg Sigma.fst (Option.some.inj test),rfl⟩

theorem agree {a b : Arrow A B} (s : Actual x a) (t : Actual x b) :
    Agree B.H A.S a.f b.f := by
  intro V hv
  let i := V.equivFin
  let u (j : Fin V.card) : A.S := ⟨(i.symm j).val,hv (i.symm j).property⟩
  obtain ⟨g,hg,w⟩ := paint_eq.mp ((s.paint u).symm.trans (t.paint u))
  refine ⟨g,hg,?_⟩
  intro z hz
  simpa only [Arrow.map,u,Equiv.symm_apply_apply] using w (i ⟨z,hz⟩)

end Actual

variable [DecidableEq α]

structure Acts (L : Context P) (a : Arrow B A) (d : α → α) : Prop where
  actual : Actual (Context.prod L) a
  real : a.Real
  into : Set.MapsTo d L.labels A.S
  lift : Lifts B.H (P25a.fix A.H (d '' L.labels)) B.S a.f
  fill : ∀ {V : Finset α} {t : Display P} {f : α → α}, Render t B V f →
    ∀ (U : Finset α) (g : α → α), Disjoint (L.labels ∩ U) V →
      (∀ z ∈ L.labels ∩ U, g z = d z) → (∀ z ∈ V, g z = a.f (f z)) →
      Render ((L.restrict U).fill t) A ((L.labels ∩ U) ∪ V) g

namespace Acts

theorem nil (A : State P) (d : α → α) : Acts [] (Arrow.identity A) d := by
  refine ⟨.inr ⟨rfl,rfl,rfl⟩,Agree.refl P.G A.S id,by simp [Set.MapsTo,Context.labels],
    ?_,?_⟩
  · intro V _ g hg _
    exact ⟨g,⟨hg,by simp [Context.labels]⟩,fun _ _ => rfl⟩
  intro V t f h U g _ _ eq
  simpa only [Context.labels,Context.restrict,List.map_nil,List.foldr_nil,empty_inter,
    empty_union,Context.fill_nil] using h.congr (f := g) eq

theorem append (s : Acts L a d) (t : Acts M b e)
    (ld : ∀ z ∈ L.labels, f z = d z) (rd : ∀ z ∈ M.labels, f z = a.f (e z))
    (dis : Disjoint L.labels M.labels) : Acts (L ++ M) (a.comp b) f := by
  refine ⟨by rw [Context.prod_append]; exact s.actual.comp t.actual,s.real.comp t.real,?_,?_,?_⟩
  · intro z hz
    rw [Context.labels_append] at hz
    rcases mem_union.mp hz with h|h
    · rw [ld _ h]; exact s.into h
    rw [rd _ h]
    exact a.into (t.into h)
  · intro V hv p hp u
    obtain ⟨g,hg,w⟩ := t.lift V hv p hp u
    let W := V.image b.f ∪ M.labels.image e
    have inside : (W : Set α) ⊆ B.S := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact b.into (hv hy)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact t.into hy
    obtain ⟨q,hq,v⟩ := s.lift W inside g hg.1
      (fun _ hz => B.stable _ hg.1 _ (inside hz))
    refine ⟨q,⟨hq.1,?_⟩,fun z hz => (v _ (mem_union_left _
      (mem_image_of_mem b.f hz))).trans (congrArg a.f (w z hz))⟩
    rintro z ⟨i,hi,rfl⟩
    rw [Context.labels_append] at hi
    rcases mem_union.mp hi with h|h
    · rw [ld i h]
      exact hq.2 _ (Set.mem_image_of_mem _ h)
    rw [rd i h,v _ (mem_union_right _ (mem_image_of_mem _ h)),hg.2 _ (Set.mem_image_of_mem _ h)]
  intro V tree l h U g apart side data
  rw [Context.labels_append,union_inter_distrib_right] at apart side ⊢
  let k (z : α) := if z ∈ V then b.f (l z) else e z
  have mid := t.fill h U k (disjoint_of_subset_left subset_union_right apart)
    (fun z hz => ite_eq_right (fun v => disjoint_left.mp apart (mem_union_right _ hz) v))
    (fun z hz => ite_eq_left hz)
  have tail : Disjoint (L.labels ∩ U) ((M.labels ∩ U) ∪ V) :=
    disjoint_union_right.mpr ⟨dis.mono inter_subset_left inter_subset_left,
      disjoint_of_subset_left subset_union_left apart⟩
  rw [union_assoc]
  have same : Context.restrict U (L ++ M) = L.restrict U ++ M.restrict U :=
    List.map_append
  rw [same,Context.fill_append]
  apply s.fill mid U g tail
  · exact fun z hz => (side z (mem_union_left _ hz)).trans (ld z (mem_inter.mp hz).1)
  intro z hz
  rcases mem_union.mp hz with h|h
  · have off : z ∉ V := fun v => disjoint_left.mp apart (mem_union_right _ h) v
    rw [show k z = e z from ite_eq_right off]
    exact (side z (mem_union_right _ h)).trans (rd z (mem_inter.mp h).1)
  rw [show k z = b.f (l z) from ite_eq_left h]
  exact data z h

end Acts
#print axioms Acts.append
end KiwiLean.P25b
