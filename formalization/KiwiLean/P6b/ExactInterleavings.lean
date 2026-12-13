import KiwiLean.P6a.Poset
import KiwiLean.P6b.ExactWords

/-! Exact extension count as a sum over interleavings. A physical
assignment σ sends the r-th occurrence of label a to member σ a r. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    [Fintype I] [DecidableEq I] {m : I → ℕ}

abbrev Interleaving (m : I → ℕ) (n : ℕ) := ↥(words (Fin n) m)

def assign (σ : Within m) : Equiv.Perm (Blocks m) := Equiv.sigmaCongrRight σ

def Compatible (e : Blocks m ≃ V) (w : Interleaving m (Fintype.card V)) (σ : Within m) :
    Prop :=
  ∀ x y, e (assign σ x) < e (assign σ y) → sorted w.property x < sorted w.property y

def assignments (e : Blocks m ≃ V) (w : Interleaving m (Fintype.card V)) : Finset (Within m) :=
  univ.filter (Compatible e w)

def interleavings (e : Blocks m ≃ V) (σ : Within m) :
    Finset (Interleaving m (Fintype.card V)) :=
  univ.filter fun w ↦ Compatible e w σ

omit [DecidableEq V] in
theorem mem_assignments {e : Blocks m ≃ V} {w : Interleaving m (Fintype.card V)}
    {σ : Within m} : σ ∈ assignments e w ↔ Compatible e w σ := by
  simp only [assignments,mem_filter,mem_univ,true_and]

omit [DecidableEq V] in
theorem mem_interleavings {e : Blocks m ≃ V} {w : Interleaving m (Fintype.card V)}
    {σ : Within m} : w ∈ interleavings e σ ↔ Compatible e w σ := by
  simp only [interleavings,mem_filter,mem_univ,true_and]

def ranked (e : Blocks m ≃ V) :
    (Interleaving m (Fintype.card V) × Within m) ≃ (V ≃ Fin (Fintype.card V)) :=
  let inv : Within m ≃ Within m := ⟨fun σ a ↦ (σ a).symm,fun σ a ↦ (σ a).symm,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  let flip := Equiv.prodCongr (Equiv.refl (Interleaving m (Fintype.card V))) inv
  (flip.trans (Equiv.ofBijective allWords allWords_bijective)).trans
    (Equiv.equivCongr e (Equiv.refl _))

omit [PartialOrder V] [DecidableEq V] in
theorem ranked_at (e : Blocks m ≃ V) (w : Interleaving m (Fintype.card V))
    (σ : Within m) (x : Blocks m) :
    ranked e (w,σ) (e (assign σ x)) = sorted w.property x := by
  rcases x with ⟨a,i⟩
  change sorted w.property (assign (fun b ↦ (σ b).symm) (e.symm (e ⟨a,σ a i⟩))) = _
  rw [e.symm_apply_apply]
  change sorted w.property ⟨a,(σ a).symm (σ a i)⟩ = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq V] in
theorem ranked_iff (e : Blocks m ≃ V) (w : Interleaving m (Fintype.card V))
    (σ : Within m) : Compatible e w σ ↔ StrictMono (ranked e (w,σ)) := by
  constructor
  · intro h x y
    obtain ⟨u,rfl⟩ := ((assign σ).trans e).surjective x
    obtain ⟨v,rfl⟩ := ((assign σ).trans e).surjective y
    simp only [Equiv.trans_apply,ranked_at]
    exact h u v
  · intro h x y hxy
    simpa only [ranked_at] using h hxy

theorem extensions_assignments (e : Blocks m ≃ V) :
    extensions V = ∑ w : Interleaving m (Fintype.card V), (assignments e w).card := by
  let P := (univ : Finset (Interleaving m (Fintype.card V) × Within m)).filter
    fun z ↦ Compatible e z.1 z.2
  have he : P.card = ∑ w : Interleaving m (Fintype.card V), (assignments e w).card := by
    unfold P assignments
    simp only [card_filter,Fintype.sum_prod_type]
  rw [← he,extensions]
  symm
  let code (z : Interleaving m (Fintype.card V) × Within m) (x : V) := (ranked e z x).val
  refine card_bij (fun z _ ↦ code z) ?_ ?_ ?_
  · intro z hz
    have hh := (ranked_iff e z.1 z.2).mp (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_orders.mpr ⟨?_,fun x ↦ Nat.le_sub_one_of_lt (ranked e z x).isLt⟩,?_⟩
    · exact fun _ _ h ↦ Fin.le_def.mp (hh.monotone h)
    · exact fun _ _ h ↦ (ranked e z).injective (Fin.ext h)
  · intro z _ u _ h
    exact (ranked e).injective (Equiv.ext (fun x ↦ Fin.ext (congrFun h x)))
  · intro f hf
    obtain ⟨h,h'⟩ := mem_filter.mp hf
    obtain ⟨hm,hb⟩ := mem_orders.mp h
    let r : V → Fin (Fintype.card V) := fun x ↦ ⟨f x,by
      have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      have := hb x
      omega⟩
    have hr : Function.Bijective r := by
      refine (Fintype.bijective_iff_injective_and_card r).mpr ⟨?_,(Fintype.card_fin _).symm⟩
      exact fun _ _ h₀ ↦ h' (congrArg Fin.val h₀)
    obtain ⟨⟨w,σ⟩,hh⟩ := (ranked e).surjective (Equiv.ofBijective r hr)
    refine ⟨(w,σ),mem_filter.mpr ⟨mem_univ _,(ranked_iff e w σ).mpr ?_⟩,?_⟩
    · rw [hh]
      exact fun _ _ h₀ ↦ Fin.lt_def.mpr (hm.strictMono_of_injective h' h₀)
    · funext x
      exact congrArg (fun g : V ≃ Fin (Fintype.card V) ↦ (g x).val) hh

theorem extensions_interleavings (e : Blocks m ≃ V) :
    extensions V = ∑ σ : Within m, (interleavings e σ).card := by
  rw [extensions_assignments e]
  unfold assignments interleavings
  simp only [card_filter]
  exact sum_comm

#print axioms ranked_iff
#print axioms extensions_assignments
#print axioms extensions_interleavings
end
end KiwiLean.P6b.Exact
