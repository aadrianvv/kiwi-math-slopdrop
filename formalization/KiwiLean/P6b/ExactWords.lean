import KiwiLean.P6b.ExactProjection

/-! Sorting the letters produces the unique order-preserving
placement, and allowing arbitrary within-letter permutations recovers
every labeling of the slots exactly once. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

abbrev Blocks {I : Type} (m : I → ℕ) := Σ a : I, Fin (m a)

variable {I X : Type} {m : I → ℕ}

def paint (f : Blocks m ≃ X) (x : X) := (f.symm x).1

@[simp] theorem paint_apply (f : Blocks m ≃ X) (a : I) (i : Fin (m a)) :
    paint f (f ⟨a,i⟩) = a := by
  rw [paint,Equiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X]

theorem paint_mem (f : Blocks m ≃ X) : paint f ∈ words X m := by
  apply mem_words.mpr
  intro a
  let g (i : Fin (m a)) := f ⟨a,i⟩
  have hg : Function.Injective g := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (f.injective h)).2
  have hh : letter (paint f) a = univ.image g := by
    ext x
    rw [mem_letter]
    constructor
    · obtain ⟨⟨b,i⟩,rfl⟩ := f.surjective x
      rw [paint_apply]
      rintro rfl
      exact mem_image_of_mem g (mem_univ i)
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact paint_apply f a i
  rw [hh,card_image_of_injective _ hg,card_univ,Fintype.card_fin]

variable {w : X → I}

def sorted (hw : w ∈ words X m) : Blocks m ≃ X :=
  Equiv.ofBijective
    (fun z ↦ (letter w z.1).orderEmbOfFin (mem_words.mp hw z.1) z.2)
    (by
      constructor
      · rintro ⟨a,i⟩ ⟨b,j⟩ he
        have ha := mem_letter.mp ((letter w a).orderEmbOfFin_mem (mem_words.mp hw a) i)
        have hb := mem_letter.mp ((letter w b).orderEmbOfFin_mem (mem_words.mp hw b) j)
        have hab : a = b := ha.symm.trans ((congrArg w he).trans hb)
        subst b
        exact congrArg (Sigma.mk a)
          (((letter w a).orderEmbOfFin (mem_words.mp hw a)).injective he)
      · intro x
        have hx : x ∈ Set.range ((letter w (w x)).orderEmbOfFin (mem_words.mp hw (w x))) := by
          rw [range_orderEmbOfFin]
          exact mem_letter.mpr rfl
        obtain ⟨i,hi⟩ := hx
        exact ⟨⟨w x,i⟩,hi⟩)

theorem letter_sorted (hw : w ∈ words X m) (a : I) (i : Fin (m a)) :
    w (sorted hw ⟨a,i⟩) = a :=
  mem_letter.mp ((letter w a).orderEmbOfFin_mem (mem_words.mp hw a) i)

theorem sorted_strict (hw : w ∈ words X m) (a : I) :
    StrictMono (fun i : Fin (m a) ↦ sorted hw ⟨a,i⟩) :=
  ((letter w a).orderEmbOfFin (mem_words.mp hw a)).strictMono

theorem paint_sorted (hw : w ∈ words X m) : paint (sorted hw) = w := by
  funext x
  obtain ⟨⟨a,i⟩,rfl⟩ := (sorted hw).surjective x
  rw [paint_apply,letter_sorted hw a i]

theorem sorted_paint (f : Blocks m ≃ X)
    (hf : ∀ a, StrictMono (fun i : Fin (m a) ↦ f ⟨a,i⟩)) :
    sorted (paint_mem f) = f := by
  apply Equiv.ext
  rintro ⟨a,i⟩
  have he := orderEmbOfFin_unique (mem_words.mp (paint_mem f) a)
    (f := fun k ↦ f ⟨a,k⟩)
    (fun k ↦ mem_letter.mpr (paint_apply f a k)) (hf a)
  exact (congrFun he i).symm

abbrev Within (m : I → ℕ) := ∀ a, Equiv.Perm (Fin (m a))

def allWords (z : ↥(words X m) × Within m) : Blocks m ≃ X :=
  (Equiv.sigmaCongrRight z.2).trans (sorted z.1.property)

theorem paint_all (z : ↥(words X m) × Within m) : paint (allWords z) = z.1.val := by
  funext x
  obtain ⟨⟨a,i⟩,rfl⟩ := (allWords z).surjective x
  rw [paint_apply]
  exact (letter_sorted z.1.property a (z.2 a i)).symm

theorem allWords_bijective :
    Function.Bijective (allWords (X := X) (m := m)) := by
  constructor
  · rintro ⟨w,σ⟩ ⟨u,τ⟩ he
    have hh : w = u := Subtype.ext ((paint_all (w,σ)).symm.trans
      ((congrArg paint he).trans (paint_all (u,τ))))
    subst u
    have hp : σ = τ := by
      funext a
      apply Equiv.ext
      intro i
      have hh := congrArg (fun e : Blocks m ≃ X ↦ e ⟨a,i⟩) he
      have hi : (⟨a,σ a i⟩ : Blocks m) = ⟨a,τ a i⟩ := (sorted w.property).injective hh
      exact eq_of_heq (Sigma.mk.inj hi).2
    rw [hp]
  · intro f
    let w := paint f
    have hw : w ∈ words X m := paint_mem f
    let σ (a : I) : Equiv.Perm (Fin (m a)) :=
      let e := (letter w a).orderIsoOfFin (mem_words.mp hw a)
      let g (i : Fin (m a)) : Fin (m a) := e.symm ⟨f ⟨a,i⟩,mem_letter.mpr (paint_apply f a i)⟩
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp (by
        intro i j h
        have hh : f ⟨a,i⟩ = f ⟨a,j⟩ := congrArg Subtype.val (e.symm.injective h)
        exact eq_of_heq (Sigma.mk.inj (f.injective hh)).2))
    refine ⟨(⟨w,hw⟩,σ),?_⟩
    apply Equiv.ext
    rintro ⟨a,i⟩
    exact congrArg Subtype.val (((letter w a).orderIsoOfFin (mem_words.mp hw a)).apply_symm_apply
      ⟨f ⟨a,i⟩,mem_letter.mpr (paint_apply f a i)⟩)

theorem words_factorial (e : Blocks m ≃ X) :
    (words X m).card * (∏ a, (m a).factorial) = (Fintype.card X).factorial := by
  have he := Fintype.card_congr (Equiv.ofBijective _
    (allWords_bijective (X := X) (m := m)))
  have hp : Fintype.card (Within m) = ∏ a, (m a).factorial := by
    unfold Within
    rw [Fintype.card_pi]
    exact prod_congr rfl fun a _ ↦ by rw [Fintype.card_perm,Fintype.card_fin]
  rw [Fintype.card_prod,Fintype.card_coe,hp,Fintype.card_equiv e,Fintype.card_congr e] at he
  exact he

#print axioms sorted_paint
#print axioms allWords_bijective
#print axioms words_factorial
end
end KiwiLean.P6b.Exact
