import KiwiLean.P6c.StructureMaximal

/-! The maximum is attained, including when competitors range over
different finite ground types. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

section Transport
variable {V W : Type} [Fintype V] [Fintype W] [PartialOrder V] [PartialOrder W]

/-- Comparison count is preserved by relabeling. -/
theorem comparison_iso (f : V ≃o W) : comparisonCount V = comparisonCount W := by
  rw [← edges_univ,← edges_univ]
  refine Finset.card_bij (fun p _ ↦ (f p.1,f p.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    exact mem_edges.mpr ⟨mem_univ _,mem_univ _,f.strictMono (mem_edges.mp h).2.2⟩
  · rintro ⟨x,y⟩ _ ⟨z,t⟩ _ h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    refine ⟨(f.symm x,f.symm y),mem_edges.mpr
      ⟨mem_univ _,mem_univ _,f.symm.strictMono (mem_edges.mp h).2.2⟩,?_⟩
    simp

omit [Fintype V] [Fintype W] in
private theorem ranks_iso (f : V ≃o W) (n : ℕ) :
    Nat.card {e : V ≃ Fin n // StrictMono e} =
    Nat.card {e : W ≃ Fin n // StrictMono e} := by
  apply Nat.card_congr
  exact
    { toFun := fun e ↦ ⟨f.symm.toEquiv.trans e.val,e.property.comp f.symm.strictMono⟩
      invFun := fun e ↦ ⟨f.toEquiv.trans e.val,e.property.comp f.strictMono⟩
      left_inv := by
        intro e
        apply Subtype.ext
        ext x
        simp
      right_inv := by
        intro e
        apply Subtype.ext
        ext x
        simp }

/-- Linear-extension count is preserved by relabeling. -/
theorem extensions_iso [DecidableEq V] [DecidableEq W] (f : V ≃o W) :
    KiwiLean.P6a.extensions V = KiwiLean.P6a.extensions W := by
  rw [← rankExtension_card,← rankExtension_card,Fintype.card_congr f.toEquiv]
  exact ranks_iso f _

end Transport

/-- Pull a competitor back to a named ground set without changing either
numerical invariant. -/
theorem transport_order {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [PartialOrder W] (h : Fintype.card V = Fintype.card W) :
    ∃ O : PartialOrder V, @comparisonCount V _ O = comparisonCount W ∧
      @KiwiLean.P6a.extensions V _ _ O = KiwiLean.P6a.extensions W := by
  let f := Fintype.equivOfCardEq h
  let O := PartialOrder.lift f f.injective
  let _ : PartialOrder V := O
  let e : V ≃o W := { toEquiv := f, map_rel_iff' := by intro x y; rfl }
  exact ⟨O,comparison_iso e,extensions_iso e⟩

/-- Maximize the attained scores in {0,...,n!}, not the ground types. -/
theorem optimizer_exists (V : Type) [Fintype V] [DecidableEq V] (m : ℕ)
    (hfeas : ∃ O : PartialOrder V, @comparisonCount V _ O = m) :
    ∃ O : PartialOrder V, @comparisonCount V _ O = m ∧ @MaximalAtCount V _ _ O := by
  let scores := (range ((Fintype.card V).factorial+1)).filter (fun k ↦
    ∃ O : PartialOrder V, @comparisonCount V _ O = m ∧ @KiwiLean.P6a.extensions V _ _ O = k)
  have attained (O : PartialOrder V) (hm : @comparisonCount V _ O = m) :
      @KiwiLean.P6a.extensions V _ _ O ∈ scores := by
    let _ : PartialOrder V := O
    refine mem_filter.mpr ⟨mem_range.mpr ?_,O,hm,rfl⟩
    have hu := sparse_comparison_bound (V := V)
    rw [Nat.mul_succ] at hu
    change KiwiLean.P6a.extensions V < _
    omega
  obtain ⟨P,hP⟩ := hfeas
  obtain ⟨k,hk,hmax⟩ := exists_max_image scores id ⟨_,attained P hP⟩
  obtain ⟨O,ho,he⟩ := (mem_filter.mp hk).2
  refine ⟨O,ho,?_⟩
  intro W _ _ _ hw hm
  obtain ⟨Q,hq,hq'⟩ := transport_order (V := V) (W := W) hw.symm
  have ha := hmax _ (attained Q (hq.trans (hm.trans ho)))
  rw [← hq',he]
  exact ha

/-- A maximizing order exists on *each* sufficiently large admissible
finite ground set, not just some isomorphic copy. -/
theorem affine_exists (r : ℕ) (a b : ℚ) (ha : a ≤ (r : ℚ)) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ),
      n₀ ≤ Fintype.card V → (m : ℚ) = a*Fintype.card V+b →
      ∃ O : PartialOrder V, @comparisonCount V _ O = m ∧ @MaximalAtCount V _ _ O := by
  obtain ⟨P,hP⟩ := affine_cap r a b ha
  refine ⟨r+P+1,?_⟩
  intro V _ _ m hn hm
  have hh := hP _ _ (by omega) hm
  obtain ⟨O,ho,_⟩ := competitor (V := V) r m (by omega) (by omega)
  exact optimizer_exists V m ⟨O,ho⟩

/-- A numerical maximum, including its realization on Fin n. -/
def IsMaxCount (n m k : ℕ) : Prop :=
  (∃ O : PartialOrder (Fin n), @comparisonCount (Fin n) _ O = m ∧
      @KiwiLean.P6a.extensions (Fin n) _ _ O = k) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
      Fintype.card W = n → comparisonCount W = m → KiwiLean.P6a.extensions W ≤ k

/-- Unconditional attained Θ(n!/n^r) growth at all sufficiently large
admissible integer pairs (n,m). -/
theorem attained_growth (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r : ℚ)-1 < a) (hhi : a ≤ (r : ℚ)) :
    ∃ F G n₀ : ℕ, 0 < F ∧ 0 < G ∧ ∀ n m : ℕ, n₀ ≤ n → (m : ℚ) = a*n+b →
      ∃ k : ℕ, IsMaxCount n m k ∧ n.factorial ≤ F*n^r*k ∧ n^r*k ≤ G*n.factorial := by
  obtain ⟨M,hex⟩ := affine_exists r a b hhi
  obtain ⟨F,G,N,hF,hG,hbound⟩ := affine_growth r a b hr hlo hhi
  refine ⟨F,G,max M N,hF,hG,?_⟩
  intro n m hn hm
  obtain ⟨hmn,hnn⟩ := max_le_iff.mp hn
  obtain ⟨O,ho,hmax⟩ := hex (Fin n) m (by simpa using hmn) (by simpa using hm)
  have hh := @hbound (Fin n) _ _ O (by simpa using hnn) (by rw [ho,Fintype.card_fin]; exact hm) hmax
  rw [Fintype.card_fin] at hh
  refine ⟨@KiwiLean.P6a.extensions (Fin n) _ _ O,⟨⟨O,ho,rfl⟩,?_⟩,hh⟩
  intro W _ _ _ hw he
  exact hmax W (by rw [Fintype.card_fin]; exact hw) (he.trans ho.symm)

#print axioms transport_order
#print axioms optimizer_exists
#print axioms affine_exists
#print axioms attained_growth

end
end KiwiLean.P6c.Structure
