import KiwiLean.P25a.FourPointExclusion

/-! R407, PATCHES §2. If order tests had unbounded arity, finite
hereditary extraction would produce a totally indiscernible row with a
four-type occurring on an actual carrier. The four-point exclusion
therefore gives uniform padding across all carriers. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {n : ℕ}

private def symmetricThrough (G : GroupOn α) (I : ℚ ↪ α) (n : ℕ) :=
  ∀ m ≤ n, ∀ e : Fin m ↪o ℚ, ∀ σ : Equiv.Perm (Fin m),
    MatchOrbit G ∅ (I ∘ e) ((I ∘ e) ∘ σ)

private theorem symmetric_of_no_test (seq : Carrier G I) (bad : ¬Test G I n) :
    symmetricThrough G I n := by
  intro m le e σ
  by_contra fail
  cases m with
  | zero => exact fail ⟨1,G.one_mem,by simp,fun i => Fin.elim0 i⟩
  | succ k =>
    let P := realizedPermutations G ∅ (I ∘ e)
    have missing : ∃ i : Fin k, Equiv.swap i.castSucc i.succ ∉ P := by
      by_contra! h
      have all : Submonoid.closure (Set.range fun i : Fin k =>
          Equiv.swap i.castSucc i.succ) ≤ P :=
        Submonoid.closure_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at all
      exact fail (all (show σ ∈ (⊤ : Submonoid _) from trivial))
    obtain ⟨i,no⟩ := missing
    apply bad
    apply Test.mono (n := k) _ (by omega)
    apply test_of_witness (a := i)
    intro p q good
    have mv (r : Fin (k+1) ↪o ℚ) := seq.1 _ e r (fun _ => Set.mem_univ _)
      (fun _ => Set.mem_univ _)
    exact no ((mv p).trans (good.trans ((mv q).symm.precomp (Equiv.swap _ _))))

theorem RowLaws.uniform_order [Infinite α] (H : RowLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) :
    ∃ n, ∀ I : ℚ ↪ α, Carrier G I → Test G I n := by
  classical
  by_contra! no
  let P (n : ℕ) (v : Fin n → Fin 1 → α) := ∃ (I : ℚ ↪ α) (e : Fin n ↪o ℚ),
    Carrier G I ∧ symmetricThrough G I n ∧ ∀ i, v i 0 = I (e i)
  have inv (n) (v v') (g : G) (d : ∀ i j, g.val (v i j) = v' i j) (h : P n v) :
      P n v' := by
    obtain ⟨I,e,c,s,m⟩ := h
    refine ⟨_,e,c.shift g,?_,fun i => (d i 0).symm.trans (congrArg g.val (m i))⟩
    intro k le p σ
    have move (t : Fin k → α) : MatchOrbit G ∅ t (g.val ∘ t) := ⟨g,g.property,by simp,fun _ => rfl⟩
    exact (move _).symm.trans ((s k le p σ).trans (move _))
  have pull (n m) (v) (e : Fin m ↪o Fin n) (h : P n v) : P m (v ∘ e) := by
    obtain ⟨I,p,c,s,mv⟩ := h
    have le : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
    exact ⟨I,e.trans p,c,fun k h => s k (h.trans le),fun i => mv (e i)⟩
  have possible (n) : ∃ v, P n v := by
    obtain ⟨I,c,bad⟩ := no n
    let e := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℚ).some
    exact ⟨fun i _ => I (e i),I,e,c,symmetric_of_no_test c bad,fun _ => rfl⟩
  obtain ⟨J,ind,all⟩ := dense_em o 1 P inv pull possible
  let u (r : ℚ) := J r 0
  have diff (a b : ℚ) (lt : a < b) : u a ≠ u b := by
    let e : Fin 2 ↪o ℚ := OrderEmbedding.ofStrictMono (fun i => if i = 0 then a else b) (by
      intro i j h
      have ei : i = 0 := by omega
      have ej : j = 1 := by omega
      simpa [ei,ej])
    obtain ⟨I,p,_,_,m⟩ := all 2 e
    exact fun eq => (show (0 : Fin 2) ≠ 1 by decide)
      (p.injective (I.injective ((m 0).symm.trans (eq.trans (m 1)))))
  let v : ℚ ↪ α := ⟨u,fun a b eq => le_antisymm (le_of_not_gt (fun h => diff _ _ h eq.symm))
    (le_of_not_gt (fun h => diff _ _ h eq))⟩
  have hi : OrbitIndiscernibleOn G v Set.univ ∅ := by
    intro n p q _ _
    obtain ⟨g,fg,d⟩ := ind n p q
    exact ⟨g,g.property,fg,fun i => d i 0⟩
  have row : Row G (Set.range v) := by
    apply row_of_not_carrier hi
    rintro ⟨_,n,e,σ,bad⟩
    obtain ⟨I,p,_,s,m⟩ := all n e
    have eq : v ∘ e = I ∘ p := funext m
    rw [eq] at bad
    exact bad (s n le_rfl p σ)
  let e := (nonempty_orderEmbedding_of_finite_infinite (Fin 4) ℚ).some
  obtain ⟨I,p,c,_,m⟩ := all 4 e
  exact H.excludes_four row c p (fun i => ⟨e i,m i⟩)

#print axioms RowLaws.uniform_order
end KiwiLean.P25a
