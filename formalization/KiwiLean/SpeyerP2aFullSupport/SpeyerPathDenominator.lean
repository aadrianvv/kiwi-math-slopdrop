module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrderSwap
public import KiwiLean.SpeyerP2aFullSupport.SpeyerVandermondeCancel

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
open MvPolynomial
variable {n : ℕ} {K : Type*} [Field K]

def undirectedEdge {I : Type*} [LinearOrder I] (x y : I) := (min x y,max x y)

theorem undirectedEdge_eq {I : Type*} [LinearOrder I] {x y u v : I}
    (h : undirectedEdge x y = undirectedEdge u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  by_cases hx : x≤y <;> by_cases hu : u≤v
  · simp [undirectedEdge,min_eq_left hx,max_eq_right hx,min_eq_left hu,max_eq_right hu] at h
    exact Or.inl h
  · have h' := le_of_lt (lt_of_not_ge hu)
    simp [undirectedEdge,min_eq_left hx,max_eq_right hx,min_eq_right h',max_eq_left h'] at h
    exact Or.inr h
  · have h' := le_of_lt (lt_of_not_ge hx)
    simp [undirectedEdge,min_eq_right h',max_eq_left h',min_eq_left hu,max_eq_right hu] at h
    exact Or.inr ⟨h.2,h.1⟩
  · have h' := le_of_lt (lt_of_not_ge hx)
    have h'' := le_of_lt (lt_of_not_ge hu)
    simp [undirectedEdge,min_eq_right h',max_eq_left h',min_eq_right h'',max_eq_left h''] at h
    exact Or.inl ⟨h.2,h.1⟩

def pathEdge (s : FinOrder (n+1)) (k : Fin n) : Fin (n+1) × Fin (n+1) :=
  undirectedEdge (s k.castSucc) (s k.succ)

theorem pathEdge_injective (s : FinOrder (n+1)) : Function.Injective (pathEdge s) := by
  intro i j h
  rcases undirectedEdge_eq h with ⟨h₁,_⟩ | ⟨h₁,h₂⟩
  · exact Fin.ext (congrArg (fun v : Fin (n+1) => v.val) (s.injective h₁))
  · have H := congrArg Fin.val (s.injective h₁)
    have H' := congrArg Fin.val (s.injective h₂)
    simp only [Fin.val_castSucc,Fin.val_succ] at H H'
    omega

def allEdges (n : ℕ) : Finset (Fin (n+1) × Fin (n+1)) :=
  Finset.univ.filter (fun a => a.1<a.2)

def pathEdges (s : FinOrder (n+1)) : Finset (Fin (n+1) × Fin (n+1)) :=
  Finset.univ.map ⟨pathEdge s,pathEdge_injective s⟩

theorem pathEdges_subset (s : FinOrder (n+1)) : pathEdges s ⊆ allEdges n := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp ha
  have hn : s k.castSucc ≠ s k.succ := fun h => Fin.castSucc_lt_succ.ne (s.injective h)
  simp only [Function.Embedding.coeFn_mk,pathEdge,undirectedEdge,allEdges,Finset.mem_filter,
    Finset.mem_univ,true_and]
  rcases lt_or_gt_of_ne hn with h | h <;> simp [h.le,h]

noncomputable def pathSign (s : FinOrder (n+1)) : MvPolynomial (Fin (n+1)) K :=
  ∏ k : Fin n, if s k.castSucc < s k.succ then 1 else -1

noncomputable def pathDen (s : FinOrder (n+1)) : MvPolynomial (Fin (n+1)) K :=
  ∏ k : Fin n, (X (s k.castSucc) - X (s k.succ))

noncomputable def pathComplement (s : FinOrder (n+1)) : MvPolynomial (Fin (n+1)) K :=
  ∏ a ∈ allEdges n \ pathEdges s, edgeFactor a

noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin (n+1)) K :=
  ∏ a ∈ allEdges n, edgeFactor a

theorem pathDen_times_complement (s : FinOrder (n+1)) :
    pathDen (K:=K) s * pathComplement s = pathSign s * vandermonde n := by
  have H (k : Fin n) :
      (X (s k.castSucc) - X (s k.succ) : MvPolynomial (Fin (n+1)) K) =
        (if s k.castSucc < s k.succ then 1 else -1) * edgeFactor (pathEdge s k) := by
    have hn : s k.castSucc ≠ s k.succ := fun h => Fin.castSucc_lt_succ.ne (s.injective h)
    rcases lt_or_gt_of_ne hn with h | h
    · simp [h,h.le,edgeFactor,pathEdge,undirectedEdge]
    · simp only [h.asymm,ite_false,edgeFactor,pathEdge,undirectedEdge,
        min_eq_right h.le,max_eq_left h.le]
      ring
  unfold pathDen pathSign pathComplement vandermonde
  simp_rw [H,Finset.prod_mul_distrib]
  have hp : (∏ k : Fin n, edgeFactor (K:=K) (pathEdge s k)) =
      ∏ a ∈ pathEdges s, edgeFactor a := by
    unfold pathEdges
    rw [Finset.prod_map]
    rfl
  rw [mul_assoc,hp]
  rw [mul_comm (∏ a ∈ pathEdges s, edgeFactor a),Finset.prod_sdiff (pathEdges_subset s)]

#print axioms pathDen_times_complement

noncomputable def edgeSign (s : FinOrder (n+1)) (k : Fin n) : MvPolynomial (Fin (n+1)) K :=
  if s k.castSucc < s k.succ then 1 else -1

theorem edgeSign_sq (s : FinOrder (n+1)) (k : Fin n) :
    edgeSign (K:=K) s k * edgeSign s k = 1 := by
  by_cases h : s k.castSucc < s k.succ <;> simp [edgeSign,h]

theorem pathSign_sq (s : FinOrder (n+1)) :
    pathSign (K:=K) s * pathSign s = 1 := by
  rw [pathSign,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun k _ => edgeSign_sq s k)

theorem signed_pathEdge (s : FinOrder (n+1)) (k : Fin n) :
    (X (s k.castSucc) - X (s k.succ) : MvPolynomial (Fin (n+1)) K) =
      edgeSign s k * edgeFactor (pathEdge s k) := by
  have hn : s k.castSucc ≠ s k.succ := fun h => Fin.castSucc_lt_succ.ne (s.injective h)
  rcases lt_or_gt_of_ne hn with h | h
  · simp [h,h.le,edgeFactor,pathEdge,undirectedEdge,edgeSign]
  · simp only [edgeSign,h.asymm,ite_false,edgeFactor,pathEdge,undirectedEdge,
      min_eq_right h.le,max_eq_left h.le]
    ring

noncomputable def partialPathDen (s : FinOrder (n+1)) (k : Fin n) : MvPolynomial (Fin (n+1)) K :=
  ∏ j ∈ Finset.univ.erase k, (X (s j.castSucc) - X (s j.succ))

noncomputable def vandermondeWithout (a : Fin (n+1) × Fin (n+1)) : MvPolynomial (Fin (n+1)) K :=
  ∏ b ∈ (allEdges n).erase a, edgeFactor b

theorem edgeFactor_path_ne (s : FinOrder (n+1)) (k : Fin n) :
    edgeFactor (K:=K) (pathEdge s k) ≠ 0 := by
  have h := pathEdges_subset s (show pathEdge s k ∈ pathEdges s from
    Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have he : (pathEdge s k).1 < (pathEdge s k).2 := (Finset.mem_filter.mp h).2
  rw [edgeFactor,sub_ne_zero]
  exact fun H => he.ne (MvPolynomial.X_injective H)

theorem partialPathDen_signedComplement (s : FinOrder (n+1)) (k : Fin n) :
    partialPathDen (K:=K) s k * (pathSign s * pathComplement s) =
      edgeSign s k * vandermondeWithout (pathEdge s k) := by
  have he : pathEdge s k ∈ allEdges n :=
    pathEdges_subset s (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have ha : pathDen (K:=K) s =
      edgeSign s k * edgeFactor (pathEdge s k) * partialPathDen s k := by
    unfold partialPathDen pathDen
    rw [← signed_pathEdge]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  have hb : vandermonde n = edgeFactor (K:=K) (pathEdge s k) * vandermondeWithout (pathEdge s k) :=
    (Finset.mul_prod_erase (allEdges n) _ he).symm
  have H := pathDen_times_complement (K:=K) s
  rw [ha,hb,
    show edgeSign (K:=K) s k * edgeFactor (pathEdge s k) * partialPathDen s k * pathComplement s =
      edgeFactor (pathEdge s k) * (edgeSign s k * partialPathDen s k * pathComplement s) by ring,
    show pathSign (K:=K) s * (edgeFactor (pathEdge s k) * vandermondeWithout (pathEdge s k)) =
      edgeFactor (pathEdge s k) * (pathSign s * vandermondeWithout (pathEdge s k)) by ring] at H
  have H' := mul_left_cancel₀ (edgeFactor_path_ne (K:=K) s k) H
  calc
    _ = (pathSign s * edgeSign s k) *
        (edgeSign s k * partialPathDen s k * pathComplement s) := by
      calc
        _ = (edgeSign s k * edgeSign s k) * (partialPathDen s k * (pathSign s * pathComplement s)) := by
          rw [edgeSign_sq,one_mul]
        _ = _ := by ring
    _ = _ := by
      rw [H']
      calc
        _ = (pathSign s * pathSign s) * (edgeSign s k * vandermondeWithout (pathEdge s k)) := by ring
        _ = _ := by rw [pathSign_sq,one_mul]

#print axioms partialPathDen_signedComplement

theorem edgeSign_ne (s : FinOrder (n+1)) (k : Fin n) : edgeSign (K:=K) s k ≠ 0 := by
  intro h
  have H := edgeSign_sq (K:=K) s k
  rw [h,zero_mul] at H
  exact zero_ne_one H

theorem collapse_edgeSign_ne (s : FinOrder (n+1)) (k : Fin n) (i j : Fin (n+1)) :
    rename (collapse i j) (edgeSign (K:=K) s k) ≠ 0 := by
  by_cases h : s k.castSucc < s k.succ <;> simp [edgeSign,h]

theorem pathEdge_increasing (s : FinOrder (n+1)) (k : Fin n) :
    (pathEdge s k).1 < (pathEdge s k).2 :=
  (Finset.mem_filter.mp (pathEdges_subset s (show pathEdge s k ∈ pathEdges s from
    Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩))).2

theorem partialPathDen_collapse_ne (s : FinOrder (n+1)) (k : Fin n) :
    rename (collapse (pathEdge s k).1 (pathEdge s k).2) (partialPathDen (K:=K) s k) ≠ 0 := by
  rw [partialPathDen,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [signed_pathEdge,map_mul]
  exact mul_ne_zero (collapse_edgeSign_ne _ _ _ _)
    (rename_edgeFactor_ne (pathEdge_increasing s k) (pathEdge_increasing s j)
      (fun h => (Finset.mem_erase.mp hj).1 (pathEdge_injective s h)))

theorem signedComplement_collapse_opposite {s s' : FinOrder (n+1)} (k : Fin n)
    (hEdge : pathEdge s' k = pathEdge s k)
    (hSign : edgeSign (K:=K) s' k = -edgeSign s k)
    (hpos : ∀ j, collapse (pathEdge s k).1 (pathEdge s k).2 (s' j) =
      collapse (pathEdge s k).1 (pathEdge s k).2 (s j)) :
    rename (collapse (pathEdge s k).1 (pathEdge s k).2) (pathSign (K:=K) s' * pathComplement s') =
      -rename (collapse (pathEdge s k).1 (pathEdge s k).2) (pathSign s * pathComplement s) := by
  let ρ := rename (R:=K) (collapse (pathEdge s k).1 (pathEdge s k).2)
  change ρ _ = -ρ _
  have hD : ρ (partialPathDen s' k) = ρ (partialPathDen s k) := by
    dsimp [ρ]
    rw [partialPathDen,partialPathDen,map_prod,map_prod]
    exact Finset.prod_congr rfl (fun j _ => by simp only [map_sub,rename_X,hpos])
  have H := congrArg ρ (partialPathDen_signedComplement (K:=K) s k)
  have H' := congrArg ρ (partialPathDen_signedComplement (K:=K) s' k)
  simp only [map_mul,hD,hSign,hEdge,map_neg,neg_mul] at H H'
  apply mul_left_cancel₀ (partialPathDen_collapse_ne (K:=K) s k)
  rw [map_mul ρ (pathSign s') (pathComplement s'),H',mul_neg,
    map_mul ρ (pathSign s) (pathComplement s),H]

theorem pathComplement_collapse_zero (s : FinOrder (n+1)) (a : Fin (n+1) × Fin (n+1))
    (ha : a ∈ allEdges n) (hnot : a ∉ pathEdges s) :
    rename (collapse a.1 a.2) (pathComplement (K:=K) s) = 0 := by
  rw [pathComplement,map_prod]
  refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨ha,hnot⟩) ?_
  have hlt : a.1 < a.2 := (Finset.mem_filter.mp ha).2
  simp [edgeFactor,collapse,hlt.ne.symm]

#print axioms signedComplement_collapse_opposite
#print axioms pathComplement_collapse_zero

theorem pathEdge_eq_pair_iff (s : FinOrder (n+1)) (k : Fin n) (i j : Fin (n+1))
    (hij : i < j) : pathEdge s k = (i,j) ↔
      (s k.castSucc=i ∧ s k.succ=j) ∨ (s k.castSucc=j ∧ s k.succ=i) := by
  constructor
  · intro h
    have H : undirectedEdge i j = (i,j) := by simp [undirectedEdge,hij.le]
    exact undirectedEdge_eq (h.trans H.symm)
  · rintro (⟨h,h'⟩ | ⟨h,h'⟩)
    · simp [pathEdge,h,h',undirectedEdge,hij.le]
    · simp [pathEdge,h,h',undirectedEdge,min_eq_right hij.le,max_eq_left hij.le]

theorem pathEdges_iff_adjacent (s : FinOrder (n+1)) (i j : Fin (n+1)) (hij : i<j) :
    (i,j) ∈ pathEdges s ↔ adjacent s i j := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    have h' : pathEdge s k = (i,j) := hk
    rcases (pathEdge_eq_pair_iff s k i j hij).mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · unfold adjacent atPos
      rw [← h₁,← h₂,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact Or.inl rfl
    · unfold adjacent atPos
      rw [← h₁,← h₂,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact Or.inr rfl
  · intro h
    obtain h₀ | h₀ := h
    · let k : Fin n := ⟨atPos s i,by have H := (s.symm j).isLt; unfold atPos at *; omega⟩
      have hi : k.castSucc = s.symm i := Fin.ext rfl
      have hj : k.succ = s.symm j := Fin.ext h₀
      refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
      exact (pathEdge_eq_pair_iff s k i j hij).mpr
        (Or.inl ⟨by rw [hi,Equiv.apply_symm_apply],by rw [hj,Equiv.apply_symm_apply]⟩)
    · let k : Fin n := ⟨atPos s j,by have H := (s.symm i).isLt; unfold atPos at *; omega⟩
      have hj : k.castSucc = s.symm j := Fin.ext rfl
      have hi : k.succ = s.symm i := Fin.ext h₀
      refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
      exact (pathEdge_eq_pair_iff s k i j hij).mpr
        (Or.inr ⟨by rw [hj,Equiv.apply_symm_apply],by rw [hi,Equiv.apply_symm_apply]⟩)

theorem collapse_swap_eq {I : Type*} [LinearOrder I] {i j : I} (h : i ≠ j) (x : I) :
    collapse i j (Equiv.swap i j x) = collapse i j x := by
  by_cases hx : x=i
  · subst x
    simp [collapse,h.symm]
  by_cases hy : x=j
  · subst x
    simp [collapse,h.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem signedComplement_flip_adjacent (s : FinOrder (n+1)) (i j : Fin (n+1))
    (hij : i < j) (hadj : adjacent s i j) :
    rename (collapse i j) (pathSign (K:=K) (flipOrder s i j) * pathComplement (flipOrder s i j)) =
      -rename (collapse i j) (pathSign s * pathComplement s) := by
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp ((pathEdges_iff_adjacent s i j hij).mpr hadj)
  have he : pathEdge s k = (i,j) := hk
  let s' := flipOrder s i j
  have H (he' : pathEdge s' k = (i,j)) (hs' : edgeSign (K:=K) s' k = -edgeSign s k) :
      rename (collapse i j) (pathSign (K:=K) s' * pathComplement s') =
      -rename (collapse i j) (pathSign s * pathComplement s) := by
    have hh := signedComplement_collapse_opposite (s:=s) (s':=s') k
      (he'.trans he.symm) hs' (fun a => by rw [he]; exact collapse_swap_eq hij.ne (s a))
    simpa only [he] using hh
  change rename (collapse i j) (pathSign (K:=K) s' * pathComplement s') = _
  rcases (pathEdge_eq_pair_iff s k i j hij).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h₁' : s' k.castSucc = j := by dsimp only [s']; rw [flipOrder_apply,h₁,Equiv.swap_apply_left]
    have h₂' : s' k.succ = i := by dsimp only [s']; rw [flipOrder_apply,h₂,Equiv.swap_apply_right]
    exact H ((pathEdge_eq_pair_iff s' k i j hij).mpr (Or.inr ⟨h₁',h₂'⟩))
      (by simp [edgeSign,h₁,h₂,h₁',h₂',hij,hij.asymm])
  · have h₁' : s' k.castSucc = i := by dsimp only [s']; rw [flipOrder_apply,h₁,Equiv.swap_apply_right]
    have h₂' : s' k.succ = j := by dsimp only [s']; rw [flipOrder_apply,h₂,Equiv.swap_apply_left]
    exact H ((pathEdge_eq_pair_iff s' k i j hij).mpr (Or.inl ⟨h₁',h₂'⟩))
      (by simp [edgeSign,h₁,h₂,h₁',h₂',hij,hij.asymm])

#print axioms signedComplement_flip_adjacent

theorem vandermonde_path_factor (s : FinOrder (n+1)) :
    vandermonde n = pathDen (K:=K) s * (pathSign s * pathComplement s) := by
  calc
    _ = (pathSign s * pathSign s) * vandermonde n := by rw [pathSign_sq,one_mul]
    _ = pathSign s * (pathSign s * vandermonde n) := by ring
    _ = _ := by rw [← pathDen_times_complement]; ring

noncomputable def commonNumerator (weight : FinOrder (n+1) → MvPolynomial (Fin (n+1)) K) :
    MvPolynomial (Fin (n+1)) K :=
  ∑ s, weight s * (pathSign s * pathComplement s)

theorem weighted_chamber_sum_constant [CharZero K]
    (weight : FinOrder (n+1) → MvPolynomial (Fin (n+1)) K)
    (hdeg : ∀ s i, (weight s).degreeOf i ≤ (pathDen (K:=K) s).degreeOf i)
    (hweight : ∀ s i j, i < j → adjacent s i j →
      rename (collapse i j) (weight (flipOrder s i j)) = rename (collapse i j) (weight s)) :
    ∃ c : K, commonNumerator weight = C c * vandermonde n := by
  have he (a) (ha : a ∈ allEdges n) : a.1 < a.2 := (Finset.mem_filter.mp ha).2
  have hv : (vandermonde n : MvPolynomial (Fin (n+1)) K) ≠ 0 :=
    product_edgeFactor_nonzero (allEdges n) he
  apply commonDen_constant (allEdges n) _ he
  · intro a ha
    unfold commonNumerator
    apply sum_collapse_zero_of_involution a.1 a.2 (adjacentSwap a.1 a.2)
    intro s
    change rename (collapse a.1 a.2) (weight (swapWhenAdjacent a.1 a.2 s) *
      (pathSign (swapWhenAdjacent a.1 a.2 s) * pathComplement (swapWhenAdjacent a.1 a.2 s))) = _
    by_cases h : adjacent s a.1 a.2
    · rw [swapWhenAdjacent_of_adjacent _ _ _ h,
        map_mul (rename _) (weight (flipOrder s a.1 a.2)) _,
        hweight s a.1 a.2 (he a ha) h,signedComplement_flip_adjacent s _ _ (he a ha) h,mul_neg,
        ← map_mul]
    · have hnot : a ∉ pathEdges s := fun H => h ((pathEdges_iff_adjacent s _ _ (he a ha)).mp H)
      rw [swapWhenAdjacent_of_not_adjacent _ _ _ h,map_mul,map_mul (rename _),
        pathComplement_collapse_zero s a ha hnot,mul_zero,mul_zero,neg_zero]
  · intro i
    unfold commonNumerator
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro s _
    exact degreeOf_commonDen_term hv (vandermonde_path_factor s) (hdeg s) i

#print axioms weighted_chamber_sum_constant
end KiwiLean.Speyer.Structure
