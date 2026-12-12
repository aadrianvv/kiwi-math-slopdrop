module

public import KiwiLean.SpeyerP2bcSupport.ChamberHomogeneous

@[expose] public section
namespace KiwiLean.Speyer.Structure
open MvPolynomial Matroid
open scoped BigOperators Classical
variable {n : ℕ} {K : Type*} [Field K]

noncomputable def poly_quotientFactor {R : Type*} [CommRing R] (T : R) (basis last : Bool) : Polynomial R :=
  if basis then 1 else Polynomial.C T *
    (if last then 1 else 1 + Polynomial.C (-T) * Polynomial.X)

theorem poly_quotientFactor_pair {R : Type*} [CommRing R] (T : R) (a b l m : Bool)
    (ha : l = true → a = false) (hb : m = true → b = false) :
    poly_quotientFactor T a l * poly_quotientFactor T b m =
      (Polynomial.C T)^(2-(a.toNat+b.toNat)) *
        (1+Polynomial.C (-T)*Polynomial.X)^(2-(a.toNat+b.toNat)-(l.toNat+m.toNat)) := by
  cases a <;> cases b <;> cases l <;> cases m <;>
    simp_all [poly_quotientFactor] <;> ring

theorem adjacent_quotientFactor_collision {E R : Type*} [Finite E] [CommRing R]
    (M : Matroid E) (U : Set E) (i j : E) (T : R)
    (l m l' m' : Bool) (hl : l.toNat+m.toNat = l'.toNat+m'.toNat)
    (h1 : l = true → takes M U i = false)
    (h2 : m = true → takes M (insert i U) j = false)
    (h3 : l' = true → takes M U j = false)
    (h4 : m' = true → takes M (insert j U) i = false) :
    poly_quotientFactor T (takes M U i) l * poly_quotientFactor T (takes M (insert i U) j) m =
      poly_quotientFactor T (takes M U j) l' * poly_quotientFactor T (takes M (insert j U) i) m' := by
  rw [poly_quotientFactor_pair _ _ _ _ _ h1 h2,poly_quotientFactor_pair _ _ _ _ _ h3 h4,
    adjacent_takes_sum M U i j,hl]

noncomputable def quotientPolyWeight (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool) :
    Polynomial (MvPolynomial (Fin (n+2)) K) :=
  ∏ k, poly_quotientFactor (X (s k)) (basis k) (decide (k.val=n+1))

theorem poly_rename_quotientFactor (f : Fin (n+2) → Fin (n+2)) (i : Fin (n+2))
    (b l : Bool) :
    Polynomial.map (rename (R:=K) f).toRingHom (poly_quotientFactor (X i) b l) =
      poly_quotientFactor (X (f i)) b l := by
  cases b <;> cases l <;> simp [poly_quotientFactor]

theorem penultimateWeight_slot_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (hC : ∀ i, ¬M.IsColoop i) (k : Fin (n+1))
    (f : Fin (n+2) → Fin (n+2)) (hf : f (s k.castSucc)=f (s k.succ)) :
    Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeight s (orderBasisFlag M s)) =
      Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeight (flipOrder s (s k.castSucc) (s k.succ))
        (orderBasisFlag M (flipOrder s (s k.castSucc) (s k.succ)))) := by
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
  change Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeight s (orderBasisFlag M s)) =
    Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeight s' (orderBasisFlag M s'))
  simp only [quotientPolyWeight,Polynomial.map_prod,poly_rename_quotientFactor]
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
  · change poly_quotientFactor (X (f i)) (orderBasisFlag M s a) _ *
      poly_quotientFactor (X (f j)) (orderBasisFlag M s b) _ = _
    rw [ha,hb,← hf,hA,hB,hA',hB']
    exact adjacent_quotientFactor_collision M U i j (X (f i))
      _ _ _ _ rfl (fun h => hA ▸ last s a h) (fun h => hB ▸ last s b h)
      (fun h => hA' ▸ last s' a h) (fun h => hB' ▸ last s' b h)

theorem penultimateWeight_adjacent_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (hC : ∀ i, ¬M.IsColoop i)
    (i j : Fin (n+2)) (hij : i<j) (hadj : adjacent s i j) :
    Polynomial.map (rename (R:=K) (collapse i j)).toRingHom (quotientPolyWeight (flipOrder s i j) (orderBasisFlag M (flipOrder s i j))) =
      Polynomial.map (rename (R:=K) (collapse i j)).toRingHom (quotientPolyWeight s (orderBasisFlag M s)) := by
  have hh : collapse i j i = collapse i j j := by simp [collapse,hij.ne.symm]
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp ((pathEdges_iff_adjacent s i j hij).mpr hadj)
  have he : pathEdge s k = (i,j) := hk
  rcases (pathEdge_eq_pair_iff s k i j hij).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have H := penultimateWeight_slot_collision (K:=K) M s hG hC k (collapse i j)
      (by rw [h₁,h₂]; exact hh)
    simpa only [h₁,h₂] using H.symm
  · have H := penultimateWeight_slot_collision (K:=K) M s hG hC k (collapse i j)
      (by rw [h₁,h₂]; exact hh.symm)
    simpa only [h₁,h₂,flipOrder,Equiv.swap_comm j i] using H.symm


#print axioms penultimateWeight_adjacent_collision
end KiwiLean.Speyer.Structure
