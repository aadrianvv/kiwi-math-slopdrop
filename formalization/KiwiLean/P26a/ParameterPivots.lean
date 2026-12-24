module

public import KiwiLean.P26a.LinkReduction
public import KiwiLean.P26a.ParameterRank

public section

/-!
# Pivots survive passage to links

The last k rows interpolate arbitrary data on any k-element face. To
interpolate on a face in a link, prescribe zero at the apex. Eliminating
the last row then gives the desired interpolation in the link.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open Matrix MvPolynomial Canonical

variable {V F : Type*} [Field F] {Δ : Complex V} {n : ℕ}

@[expose] def Pivots (Δ : Complex V) (θ : Fin n → V → F) : Prop :=
  ∀ s, Δ.face s → ∀ y : V → F, ∃ c : Fin n → F,
    (∀ i, i.val + s.card < n → c i = 0) ∧ ∀ z ∈ s, ∑ i, θ i z * c i = y z

theorem Pivots.interpolate {θ : Fin n → V → F} (h : Pivots Δ θ) :
    Interpolates Δ θ := by
  intro s face y
  obtain ⟨c,_,hc⟩ := h s face y
  exact ⟨c,hc⟩

variable {θ : Fin (n+1) → V → F}

theorem Pivots.nonzero (h : Pivots Δ θ) (v : V) : θ (Fin.last n) v ≠ 0 := by
  obtain ⟨c,zero,hc⟩ := h {v} (Δ.vertex v) (fun _ => 1)
  have eq := hc v (Finset.mem_singleton_self _)
  rw [Fin.sum_univ_castSucc,Finset.sum_eq_zero, zero_add] at eq
  · exact left_ne_zero_of_mul_eq_one eq
  · intro i _
    rw [zero i.castSucc (by rw [Finset.card_singleton,Fin.val_castSucc]; omega), mul_zero]

variable [DecidableEq V]

theorem Pivots.link (h : Pivots Δ θ) (v : V) : Pivots (Δ.link v) (remaining Δ v θ) := by
  classical
  intro s face y
  let f (z : V) := if hz : Δ.Edge v z then y ⟨z,hz⟩ else 0
  obtain ⟨c,zero,hc⟩ := h (join Δ v s) face f
  have vn : v ∉ s.image Subtype.val := by
    intro hv
    obtain ⟨z,_,e⟩ := Finset.mem_image.mp hv
    exact z.property.1 e.symm
  have card : (join Δ v s).card = s.card+1 := by
    rw [join, Finset.card_insert_of_notMem vn, Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨fun i => c i.castSucc, ?_, ?_⟩
  · exact fun i hi => zero _ (by rw [card, Fin.val_castSucc]; omega)
  · intro z hz
    have eq := hc v (Finset.mem_insert_self _ _)
    have zval := hc z.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
    have no : ¬ Δ.Edge v v := fun e => e.1 rfl
    simp only [f,dite_eq_right no,Fin.sum_univ_castSucc] at eq
    simp only [f,dite_eq_left z.property,Fin.sum_univ_castSucc] at zval
    rw [← zval]
    simp only [remaining,row,add_mul,Finset.sum_add_distrib]
    congr 1
    have sub : ∑ i : Fin n, θ i.castSucc v * c i.castSucc =
        -(θ (Fin.last n) v * c (Fin.last n)) := add_eq_zero_iff_eq_neg.mp eq
    calc
      _ = -(θ (Fin.last n) z.val / θ (Fin.last n) v) *
          ∑ i : Fin n, θ i.castSucc v * c i.castSucc := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = _ := by
        rw [sub,neg_mul_neg,← mul_assoc,div_mul_cancel₀ _ (h.nonzero v)]

@[expose] noncomputable def generic (F V : Type*) [Field F] :
    Fin 5 → V → FractionRing (MvPolynomial (Fin 5 × V) F) :=
  fun i v => algebraMap (MvPolynomial (Fin 5 × V) F) _ (X (i,v))

theorem generic_pivots (F : Type*) [Field F] (dim : ∀ s, Δ.face s → s.card ≤ 5) : Pivots Δ (generic F V) := by
  classical
  intro s face y
  let f : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  have bound := dim s face
  let e : ↥s ↪ Fin 5 :=
    ⟨fun z => ⟨5-s.card + (f z).val,by have := (f z).isLt; omega⟩,
      fun a b h => f.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))⟩
  let A := MvPolynomial (Fin 5 × V) F
  let M : Matrix ↥s ↥s A := Matrix.of fun z w => X (e w,z.val)
  let p : Fin 5 × V → F := fun x =>
    if h : x.2 ∈ s then (if e ⟨x.2,h⟩ = x.1 then 1 else 0) else 0
  let g := algebraMap A (FractionRing A)
  have pivot : M.map (MvPolynomial.eval p) = 1 := by
    ext z w
    simp [M,p,z.property,Matrix.one_apply]
  have low := RankTransfer.rank_le M (MvPolynomial.eval p) g (IsFractionRing.injective _ _)
  rw [pivot,Matrix.rank_one] at low
  obtain ⟨a,ha⟩ := mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (M.map g).rank_le_card_height low) (fun z => y z.val)
  let c := Function.extend e a 0
  have van (i) (hi : i ∉ Set.range e) : c i = 0 := by
    unfold c Function.extend
    split
    · rename_i h; exact (hi h).elim
    · rfl
  refine ⟨c,?_,?_⟩
  · intro i hi
    apply van
    rintro ⟨z,rfl⟩
    change 5 - s.card + (f z).val + s.card < 5 at hi
    omega
  · intro z hz
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (by
      intro i _ hi
      have out : i ∉ Set.range e := fun ⟨a,ha⟩ => hi (Finset.mem_image.mpr
        ⟨a,Finset.mem_univ _,ha⟩)
      rw [van i out,mul_zero]), Finset.sum_image e.injective.injOn]
    simp only [c,e.injective.extend_apply]
    exact congrFun ha ⟨z,hz⟩

theorem parameter_pivots (dim : ∀ s, Δ.face s → s.card ≤ 5) : Pivots Δ (parameters V) :=
  generic_pivots ℚ dim

#print axioms Pivots.link
#print axioms parameter_pivots

end KiwiLean.P26a.FaceRing.Stars
