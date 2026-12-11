module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerChamberDegree

@[expose] public section

namespace KiwiLean.Speyer.Structure
open MvPolynomial Matroid
open scoped BigOperators
variable {n : ℕ} {K : Type*} [Field K]

theorem orderPrefix_succ (s : FinOrder n) (k : Fin n) :
    orderPrefixSet s (k.val+1) = insert (s k) (orderPrefixSet s k.val) := by
  ext x
  change atPos s x < k.val+1 ↔ x=s k ∨ atPos s x < k.val
  have he : x=s k ↔ atPos s x = k.val := by
    constructor
    · rintro rfl
      simp [atPos]
    · intro h
      have hh : s.symm x = k := Fin.ext h
      rw [← hh,Equiv.apply_symm_apply]
  rw [he]
  omega

noncomputable def orderBasisFlag (M : Matroid (Fin n)) (s : FinOrder n) (k : Fin n) : Bool :=
  takes M (orderPrefixSet s k.val) (s k)

theorem orderBasisFlag_first (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hN : ∀ i, M.IsNonloop i) : orderBasisFlag M s 0 = true := by
  have h0 : orderPrefixSet s 0 = ∅ := by ext x; exact ⟨fun h => False.elim (Nat.not_lt_zero _ h),False.elim⟩
  have H := takes_rank_increment M (orderPrefixSet s 0) (s 0)
  rw [h0,show insert (s 0) (∅ : Set (Fin (n+2))) = {s 0} by ext x; simp,show zRank M ∅=0 by simp [zRank]] at H
  have h := (eRk_singleton_eq_one_iff.mpr (hN (s 0)))
  have he : zRank M {s 0} = 1 := by simp [zRank,h]
  rw [he,sub_zero] at H
  change takes M (orderPrefixSet s 0) (s 0) = true
  rw [h0]
  cases q : takes M ∅ (s 0)
  · rw [q] at H
    norm_num at H
  · rfl

theorem orderBasisFlag_last (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (hC : ∀ i, ¬M.IsColoop i) :
    orderBasisFlag M s (Fin.last (n+1)) = false := by
  let k := Fin.last (n+1)
  have he : orderPrefixSet s k.val = M.E \ {s k} := by
    ext x
    change atPos s x < k.val ↔ x ∈ M.E ∧ x ≠ s k
    simp only [hG,Set.mem_univ,true_and]
    have hi : atPos s x ≤ k.val := by
      have ht := (s.symm x).isLt
      change atPos s x < n+2 at ht
      change atPos s x ≤ n+1
      omega
    have H : x=s k ↔ atPos s x = k.val := by
      constructor
      · rintro rfl
        simp [atPos]
      · intro hh
        have h' : s.symm x=k := Fin.ext hh
        rw [← h',Equiv.apply_symm_apply]
    change atPos s x < k.val ↔ ¬ (x = s k)
    rw [H]
    omega
  have ep : s k ∈ M.E := by simp [hG]
  obtain ⟨B,hB,hEB⟩ : ∃ B, M.IsBase B ∧ s k ∉ B := by
    have hn := hC (s k)
    rw [isColoop_iff_forall_mem_isBase] at hn
    push Not at hn
    exact hn
  have hBsub : B ⊆ M.E \ {s k} :=
    Set.subset_sdiff.mpr ⟨hB.subset_ground,Set.disjoint_singleton_right.mpr hEB⟩
  have hR : zRank M (M.E \ {s k}) = zRank M M.E := by
    have h1 := zRank_mono M hBsub
    have h2 := zRank_mono M (Set.sdiff_subset : M.E \ {s k} ⊆ M.E)
    have hR : zRank M B = zRank M M.E := by
      unfold zRank
      rw [hB.eRk_eq_eRank,Matroid.eRank_def]
    omega
  have hu : insert (s k) (M.E \ {s k}) = M.E := by ext x; simp [hG]
  have H := takes_rank_increment M (orderPrefixSet s k.val) (s k)
  rw [he,hu,hR,sub_self] at H
  change takes M (orderPrefixSet s k.val) (s k) = false
  rw [he]
  cases q : takes M (M.E \ {s k}) (s k)
  · rfl
  · rw [q] at H
    norm_num at H

theorem prod_eq_of_pair {A R : Type*} [Fintype A] [DecidableEq A] [CommMonoid R]
    (p q : A) (hn : p ≠ q) (f g : A → R)
    (h : ∀ i, i ≠ p → i ≠ q → f i = g i) (hpq : f p*f q=g p*g q) :
    (∏ i,f i) = ∏ i,g i := by
  have hp : p ∈ (Finset.univ : Finset A) := Finset.mem_univ _
  have hq : q ∈ (Finset.univ : Finset A).erase p := Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩
  calc
    _ = (f p*f q)*∏ i ∈ (Finset.univ.erase p).erase q,f i := by
      rw [mul_assoc,Finset.mul_prod_erase _ _ hq,Finset.mul_prod_erase _ _ hp]
    _ = (g p*g q)*∏ i ∈ (Finset.univ.erase p).erase q,g i := by
      rw [hpq]
      congr 1
      exact Finset.prod_congr rfl fun i hi => h i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (Finset.mem_erase.mp hi).1
    _ = _ := by rw [mul_assoc,Finset.mul_prod_erase _ _ hq,Finset.mul_prod_erase _ _ hp]

#print axioms orderBasisFlag_last

theorem rename_reducedFactor (f : Fin (n+2) → Fin (n+2)) (i : Fin (n+2)) (u v : K)
    (b l : Bool) :
    rename f (reducedFactor (X i) (C u) (C v) b l) =
      reducedFactor (X (f i)) (C u) (C v) b l := by
  cases b <;> cases l <;> simp [reducedFactor]

theorem actualWeight_slot_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (hC : ∀ i, ¬M.IsColoop i) (k : Fin (n+1)) (u v : K)
    (f : Fin (n+2) → Fin (n+2)) (hf : f (s k.castSucc)=f (s k.succ)) :
    rename f (chamberWeight s (orderBasisFlag M s) u v) =
      rename f (chamberWeight (flipOrder s (s k.castSucc) (s k.succ))
        (orderBasisFlag M (flipOrder s (s k.castSucc) (s k.succ))) u v) := by
  let a := k.castSucc
  let b := k.succ
  let i := s a
  let j := s b
  let s' := flipOrder s i j
  have hab : a ≠ b := Fin.castSucc_lt_succ.ne
  have ha : s' a = j := by dsimp only [s',i,j]; rw [flipOrder_apply,Equiv.swap_apply_left]
  have hb : s' b = i := by dsimp only [s',i,j]; rw [flipOrder_apply,Equiv.swap_apply_right]
  have hap : atPos s i = a.val := by simp [i,atPos]
  have hbp : atPos s j = b.val := by simp [j,atPos]
  have hn : atPos s i+1 = atPos s j := by rw [hap,hbp]; rfl
  have hpre : orderPrefixSet s' a.val = orderPrefixSet s a.val :=
    orderPrefix_flip_near s hn _ (by rw [hbp]; exact Nat.ne_of_lt (by exact Nat.lt_succ_self _))
  have hsuc : orderPrefixSet s b.val = insert i (orderPrefixSet s a.val) := orderPrefix_succ s a
  have hsuc' : orderPrefixSet s' b.val = insert j (orderPrefixSet s a.val) := by
    rw [show b.val = a.val+1 from rfl,orderPrefix_succ,ha,hpre]
  let U := orderPrefixSet s a.val
  have hA : orderBasisFlag M s a = takes M U i := rfl
  have hB : orderBasisFlag M s b = takes M (insert i U) j := by
    unfold orderBasisFlag
    rw [hsuc]
  have hA' : orderBasisFlag M s' a = takes M U j := by
    unfold orderBasisFlag
    rw [hpre,ha]
  have hB' : orderBasisFlag M s' b = takes M (insert j U) i := by
    unfold orderBasisFlag
    rw [hsuc',hb]
  have last (t : FinOrder (n+2)) (p : Fin (n+2)) :
      decide (p.val=n+1) = true → orderBasisFlag M t p = false := by
    intro hp
    have H := of_decide_eq_true hp
    have hp' : p=Fin.last (n+1) := Fin.ext H
    rw [hp']
    exact orderBasisFlag_last M t hG hC
  change rename f (chamberWeight s (orderBasisFlag M s) u v) =
    rename f (chamberWeight s' (orderBasisFlag M s') u v)
  simp only [chamberWeight,map_prod,rename_reducedFactor]
  apply prod_eq_of_pair a b hab
  · intro l hla hlb
    have hsL : s' l = s l := by
      change Equiv.swap i j (s l) = _
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hla (s.injective h)) (fun h => hlb (s.injective h))]
    have hpre' : orderPrefixSet s' l.val = orderPrefixSet s l.val :=
      orderPrefix_flip_near s hn _ (by rw [hbp]; exact fun h => hlb (Fin.ext h))
    have hflag : orderBasisFlag M s' l = orderBasisFlag M s l := by
      unfold orderBasisFlag
      rw [hsL,hpre']
    rw [hsL,hflag]
  · change reducedFactor (X (f i)) (C u) (C v) (orderBasisFlag M s a) _ *
      reducedFactor (X (f j)) (C u) (C v) (orderBasisFlag M s b) _ = _
    rw [ha,hb,← hf,hA,hB,hA',hB']
    exact adjacent_reducedFactor_collision M U i j (X (f i)) (C u) (C v)
      _ _ _ _ rfl (fun h => hA ▸ last s a h) (fun h => hB ▸ last s b h)
      (fun h => hA' ▸ last s' a h) (fun h => hB' ▸ last s' b h)

theorem actualWeight_adjacent_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (hC : ∀ i, ¬M.IsColoop i) (u v : K)
    (i j : Fin (n+2)) (hij : i<j) (hadj : adjacent s i j) :
    rename (collapse i j) (chamberWeight (flipOrder s i j) (orderBasisFlag M (flipOrder s i j)) u v) =
      rename (collapse i j) (chamberWeight s (orderBasisFlag M s) u v) := by
  have hh : collapse i j i = collapse i j j := by simp [collapse,hij.ne.symm]
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp ((pathEdges_iff_adjacent s i j hij).mpr hadj)
  have he : pathEdge s k = (i,j) := hk
  rcases (pathEdge_eq_pair_iff s k i j hij).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have H := actualWeight_slot_collision M s hG hC k u v (collapse i j)
      (by rw [h₁,h₂]; exact hh)
    simpa only [h₁,h₂] using H.symm
  · have H := actualWeight_slot_collision M s hG hC k u v (collapse i j)
      (by rw [h₁,h₂]; exact hh.symm)
    simpa only [h₁,h₂,flipOrder,Equiv.swap_comm j i] using H.symm

theorem actual_chamber_sum_constant [CharZero K] (M : Matroid (Fin (n+2)))
    (hG : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (u v : K) :
    ∃ c : K, commonNumerator (fun s => chamberWeight s (orderBasisFlag M s) u v) =
      C c * vandermonde (n+1) := by
  apply weighted_chamber_sum_constant
  · intro s
    exact chamberWeight_degree_bound s _ u v (orderBasisFlag_first M s hN)
  · intro s i j h
    exact actualWeight_adjacent_collision M s hG hC u v i j h

#print axioms actual_chamber_sum_constant

theorem eval_vandermonde_ne (T : Fin (n+2) → K) (hT : Function.Injective T) :
    eval T (vandermonde (n+1)) ≠ 0 := by
  rw [vandermonde,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  have ha' : a.1<a.2 := (Finset.mem_filter.mp ha).2
  rw [edgeFactor,map_sub,eval_X,eval_X,sub_ne_zero]
  exact fun H => ha'.ne (hT H)

theorem eval_pathDen_ne (T : Fin (n+2) → K) (hT : Function.Injective T) (s : FinOrder (n+2)) :
    eval T (pathDen s) ≠ 0 := by
  rw [pathDen,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [map_sub,eval_X,eval_X,sub_ne_zero]
  exact fun H => Fin.castSucc_lt_succ.ne (s.injective (hT H))

theorem commonNumerator_evaluate (T : Fin (n+2) → K) (hT : Function.Injective T)
    (w : FinOrder (n+2) → MvPolynomial (Fin (n+2)) K) (c : K)
    (h : commonNumerator w = C c * vandermonde (n+1)) :
    (∑ s, eval T (w s) / eval T (pathDen s)) = c := by
  have H := congrArg (eval T) h
  unfold commonNumerator at H
  rw [map_sum,map_mul,eval_C] at H
  have hv := eval_vandermonde_ne T hT
  calc
    _ = (∑ s, eval T (w s * (pathSign s * pathComplement s))) /
          eval T (vandermonde (n+1)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      have hD := eval_pathDen_ne T hT s
      have hF := congrArg (eval T) (vandermonde_path_factor (K:=K) s)
      simp only [map_mul] at hF ⊢
      field_simp [hD,hv]
      rw [hF]
      ring
    _ = c := by rw [H,mul_div_cancel_right₀ _ hv]

theorem actual_chamber_eval_constant [CharZero K] (M : Matroid (Fin (n+2)))
    (hG : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (u v : K) :
    ∃ c : K, ∀ T : Fin (n+2) → K, Function.Injective T →
      (∑ s, eval T (chamberWeight s (orderBasisFlag M s) u v) / eval T (pathDen s)) = c := by
  obtain ⟨c,hc⟩ := actual_chamber_sum_constant M hG hN hC u v
  exact ⟨c,fun T hT => commonNumerator_evaluate T hT _ c hc⟩

#print axioms actual_chamber_eval_constant
end KiwiLean.Speyer.Structure
