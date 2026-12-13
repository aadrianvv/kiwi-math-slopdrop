import KiwiLean.P6c.JoinMerge

/-! Complete-join near-product and the sharp class of optimizers, given localization. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] [DecidableEq V]

/-- Every interleaving is canonical whenever the two boundary slots are good. -/
theorem forced {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)}
    (al : Aligned C up) (cv : Covers C X)
    (lo hi : Fin (Fintype.card ↥(Cᶜ))) (hlo : ∀ i, lo ≤ i) (hhi : ∀ i, i ≤ hi)
    (w : Rk V) (ok : ¬ Boundary X lo hi (part Cᶜ w)) : Canonical C up w := by
  let f := part Cᶜ w
  let a := f.val.symm lo
  let b := f.val.symm hi
  have ha : a ∉ X := fun h ↦ ok (Or.inl (mem_map.mpr ⟨a,h,f.val.apply_symm_apply lo⟩))
  have hb : b ∉ X := fun h ↦ ok (Or.inr (mem_map.mpr ⟨b,h,f.val.apply_symm_apply hi⟩))
  intro i j
  have h₁ : w.val a.val ≤ w.val j.val := by
    apply le_of_not_gt
    intro h
    have H : f.val j < f.val a := (part_lt Cᶜ w j a).mpr h
    exact (not_lt_of_ge (hlo (f.val j))) (by simpa [a] using H)
  have h₂ : w.val j.val ≤ w.val b.val := by
    apply le_of_not_gt
    intro h
    have H : f.val b < f.val j := (part_lt Cᶜ w b j).mpr h
    exact (not_lt_of_ge (hhi (f.val j))) (by simpa [b] using H)
  exact ⟨fun h ↦ (at_neighbor al w i a (cv i a ha)).mp (h₁.trans_lt h),
    fun u ↦ h₂.trans_lt ((at_neighbor al w i b (cv i b hb)).mpr u)⟩

theorem unique_interleaving {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)}
    (al : Aligned C up) (cv : Covers C X) (lt : X.card < Fintype.card ↥(Cᶜ))
    (lo hi : Fin (Fintype.card ↥(Cᶜ))) (hlo : ∀ i, lo ≤ i) (hhi : ∀ i, i ≤ hi)
    (p : Rk ↥C × Rk ↥(Cᶜ)) (ok : ¬ Boundary X lo hi p.2) :
    Fintype.card {w : Rk V // blocks C w = p} = 1 := by
  obtain ⟨w,hw,hc⟩ := realization al cv lt p.1 p.2
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨w,hw⟩,fun v ↦ Subtype.ext ?_⟩
  have h : part Cᶜ v.val = p.2 := congrArg Prod.snd v.property
  exact canonical_ext (forced al cv lo hi hlo hhi v.val (by rw [h]; exact ok))
    hc (v.property.trans hw.symm)

def loss (r b : ℕ) := 2*b*((b+1)^r-1)

theorem near_product {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)}
    (al : Aligned C up) (cv : Covers C X) (iso : Isolated X)
    (lt : X.card < Fintype.card ↥(Cᶜ)) :
    Fintype.card ↥(Cᶜ) * extensions V ≤
      (Fintype.card ↥(Cᶜ) + loss C.card X.card) * (extensions ↥C * extensions ↥(Cᶜ)) := by
  let N := Fintype.card ↥(Cᶜ)
  let lo : Fin N := ⟨0,Nat.zero_lt_of_lt lt⟩
  let hi : Fin N := ⟨N-1, by dsimp [N]; omega⟩
  have hlo (i : Fin N) : lo ≤ i := Nat.zero_le _
  have hhi (i : Fin N) : i ≤ hi := Nat.le_sub_one_of_lt i.isLt
  let e := Fintype.card (Rk ↥C)
  let f := Fintype.card (Rk ↥(Cᶜ))
  let m := (X.card+1)^C.card
  let b := Fintype.card {w : Rk ↥(Cᶜ) // Boundary X lo hi w}
  have bd : N*b ≤ 2*X.card*f := boundary_bound X iso lo hi
  have hsum : (∑ w : Rk ↥(Cᶜ), (1 + if Boundary X lo hi w then m-1 else 0)) =
      f + b*(m-1) := by
    rw [sum_add_distrib, ← sum_filter]
    dsimp only [b,f]
    rw [Fintype.card_subtype (Boundary X lo hi)]
    simp
  have raw : Fintype.card (Rk V) ≤ e*(f+b*(m-1)) := by
    calc
      _ = ∑ p : Rk ↥C × Rk ↥(Cᶜ), Fintype.card {w : Rk V // blocks C w = p} := by
        have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ)
          (f := blocks C) (fun _ _ ↦ mem_univ _)
        rw [card_univ] at h
        rw [h]
        exact sum_congr rfl (fun p _ ↦ (Fintype.card_subtype (fun w : Rk V ↦ blocks C w = p)).symm)
      _ ≤ ∑ p : Rk ↥C × Rk ↥(Cᶜ), (1 + if Boundary X lo hi p.2 then m-1 else 0) := by
        apply sum_le_sum
        intro p _
        split
        · exact (interleaving_bound al cv p).trans (show m ≤ 1 + (m-1) by omega)
        · rename_i h
          rw [unique_interleaving al cv lt lo hi hlo hhi p h]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_const_nat (m := f+b*(m-1)) (fun _ _ ↦ hsum), card_univ]
  rw [← card_rk, ← card_rk, ← card_rk]
  change N * Fintype.card (Rk V) ≤ (N + 2*X.card*(m-1))*(e*f)
  calc
    _ ≤ N * (e*(f+b*(m-1))) := Nat.mul_le_mul_left _ raw
    _ = N*(e*f) + N*b*(e*(m-1)) := by ring
    _ ≤ N*(e*f) + 2*X.card*f*(e*(m-1)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ bd) _
    _ = _ := by ring

/-- Count comparable pairs without a factor of two. -/
private abbrev CP (U : Type) [PartialOrder U] := {p : U × U // p.1 < p.2}

private abbrev Cases (C : Finset V) :=
  CP ↥C ⊕ CP ↥(Cᶜ) ⊕ (↥C × ↥(Cᶜ))

private def categorize (C : Finset V) (p : CP V) : Cases C :=
  if ha : p.val.1 ∈ C then
    if hb : p.val.2 ∈ C then Sum.inl ⟨(⟨p.val.1,ha⟩,⟨p.val.2,hb⟩),p.property⟩
    else Sum.inr (Sum.inr (⟨p.val.1,ha⟩,⟨p.val.2,mem_compl.mpr hb⟩))
  else
    if hb : p.val.2 ∈ C then Sum.inr (Sum.inr (⟨p.val.2,hb⟩,⟨p.val.1,mem_compl.mpr ha⟩))
    else Sum.inr (Sum.inl ⟨(⟨p.val.1,mem_compl.mpr ha⟩,⟨p.val.2,mem_compl.mpr hb⟩),p.property⟩)

private def recover (C : Finset V) : Cases C → V × V
  | .inl p => (p.val.1.val,p.val.2.val)
  | .inr (.inl p) => (p.val.1.val,p.val.2.val)
  | .inr (.inr (i,j)) => if i.val < j.val then (i.val,j.val) else (j.val,i.val)

private theorem cat_inv (C : Finset V) (p : CP V) :
    recover C (categorize C p) = p.val := by
  rcases p with ⟨⟨a,b⟩,h⟩
  change a < b at h
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
    simp [recover,categorize,ha,hb,h,not_lt_of_ge h.le]

theorem comparisons (C : Finset V) {c : ℕ}
    (total : comparisonCount V = C.card*(Cᶜ).card+c) :
    c ≤ comparisonCount ↥C + comparisonCount ↥(Cᶜ) ∧
    (comparisonCount ↥C + comparisonCount ↥(Cᶜ) = c → Full C) := by
  have hcard (U : Type) [PartialOrder U] [Fintype U] :
      Fintype.card (CP U) = comparisonCount U := by
    unfold comparisonCount
    have changeInst (T : Type) (a b : Fintype T) : @Fintype.card T a = @Fintype.card T b := by
      rw [Subsingleton.elim a b]
    exact changeInst _ _ _
  have hsum : Fintype.card (Cases C) =
      comparisonCount ↥C + (comparisonCount ↥(Cᶜ) + C.card*(Cᶜ).card) := by
    unfold Cases
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
      hcard, hcard, Fintype.card_coe, Fintype.card_coe]
  have hi : Function.Injective (categorize C) := by
    intro a b hab
    exact Subtype.ext ((cat_inv C a).symm.trans ((congrArg (recover C) hab).trans (cat_inv C b)))
  constructor
  · have H := Fintype.card_le_of_injective _ hi
    rw [hsum,hcard,total] at H
    omega
  · intro eq i j
    have hs : Function.Surjective (categorize C) := by
      exact ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hi,by rw [hsum,hcard,total]; omega⟩).2
    obtain ⟨p,hp⟩ := hs (Sum.inr (Sum.inr (i,j)))
    have hh := cat_inv C p
    rw [hp] at hh
    by_cases h : i.val < j.val
    · exact Or.inl h
    · right
      have hh' : (j.val,i.val) = p.val := by simpa [recover,h] using hh
      have H : p.val.1 < p.val.2 := p.property
      rw [← hh'] at H
      exact H

theorem winner {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)} {c : ℕ}
    (al : Aligned C up) (cv : Covers C X) (iso : Isolated X)
    (lt : X.card < Fintype.card ↥(Cᶜ))
    (total : comparisonCount V = C.card*(Cᶜ).card+c)
    (large : loss C.card X.card * (c+1) < Fintype.card ↥(Cᶜ))
    (lower : C.card.factorial * (Cᶜ).card.factorial ≤ extensions V*(c+1)) :
    Full C ∧ comparisonCount ↥C + comparisonCount ↥(Cᶜ) = c ∧
      comparisonCount ↥C * comparisonCount ↥(Cᶜ) = 0 ∧
      starComparisons ↥C ∧ starComparisons ↥(Cᶜ) ∧
      extensions V*(c+1) = C.card.factorial * (Cᶜ).card.factorial := by
  obtain ⟨le,full⟩ := comparisons C total
  rw [← Fintype.card_coe C, ← Fintype.card_coe (Cᶜ)] at lower
  obtain ⟨eq,hz,hc,hl,hs⟩ := squeeze (Nat.factorial_pos _) (Nat.factorial_pos _)
    le large (sparse_comparison_bound (V := ↥C)) (sparse_comparison_bound (V := ↥(Cᶜ)))
    lower (near_product al cv iso lt) (fun eq ↦ full_product al cv lt (full eq))
  exact ⟨full eq,eq,hz,sparse_comparison_eq_iff.mp hc,sparse_comparison_eq_iff.mp hl,
    by simpa only [Fintype.card_coe] using hs⟩

theorem attains {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)} {c : ℕ}
    (al : Aligned C up) (cv : Covers C X) (lt : X.card < Fintype.card ↥(Cᶜ))
    (full : Full C) (eq : comparisonCount ↥C + comparisonCount ↥(Cᶜ) = c)
    (hz : comparisonCount ↥C * comparisonCount ↥(Cᶜ) = 0)
    (hc : starComparisons ↥C) (hl : starComparisons ↥(Cᶜ)) :
    extensions V*(c+1) = C.card.factorial*(Cᶜ).card.factorial := by
  have hd : c+1 = (comparisonCount ↥C+1)*(comparisonCount ↥(Cᶜ)+1) := by
    nlinarith only [eq,hz]
  rw [full_product al cv lt full, hd, mul_mul_mul_comm,
    sparse_comparison_eq_iff.mpr hc, sparse_comparison_eq_iff.mpr hl,
    Fintype.card_coe, Fintype.card_coe]

#print axioms slots_uniform
#print axioms unique_interleaving
#print axioms interleaving_bound
#print axioms near_product
#print axioms winner
#print axioms attains

end
end KiwiLean.P6c.Join
