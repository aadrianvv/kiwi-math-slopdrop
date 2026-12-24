import KiwiLean.P25a.WindowCoding

/-! R407. Switches on whole tuples with a moving singleton marker.
The two additional real parameters can be moved simultaneously in
the saturated invariant test. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {κ : Type} [LinearOrder κ]
    {G : GroupOn α} {F D : Finset α} {w : ℕ} {I : κ → Fin w → α}

theorem finite_ti {ρ : Type} [LinearOrder ρ] [Fintype ρ] (ind : TI G I D)
    (u v : ρ ↪o κ) : ∃ g : G, Fixes G D g ∧ ∀ i, g.val ∘ I (u i) = I (v i) := by
  let e := Fintype.orderIsoFinOfCardEq ρ rfl
  obtain ⟨g,fg,m⟩ := ind _ (e.toOrderEmbedding.trans u) (e.toOrderEmbedding.trans v)
  refine ⟨g,fg,fun t => ?_⟩
  have eq := funext (m (e.symm t))
  change g.val ∘ I (u (e (e.symm t))) = I (v (e (e.symm t))) at eq
  rwa [e.apply_symm_apply] at eq

theorem tuple_test_invariance [DecidableEq α] {b : α} (g : G) (fg : Fixes G F g)
    (i : TI G I (insert b F)) :
    TI G (fun t => g.val ∘ I t) (insert (g.val b) F) := by
  intro n p q
  obtain ⟨s,fs,m⟩ := i n p q
  refine ⟨g*s*g⁻¹,?_,?_⟩
  · intro x hx
    change g.val (s.val (g.val.symm x)) = x
    rcases mem_insert.mp hx with rfl|e
    · rw [g.val.symm_apply_apply,fs _ (mem_insert_self _ _)]
    rw [g.val.symm_apply_eq.mpr (fg _ e).symm,fs _ (mem_insert_of_mem e),fg _ e]
  · intro t j
    change g.val (s.val (g.val.symm (g.val (I (p t) j)))) = g.val (I (q t) j)
    rw [g.val.symm_apply_apply,m]

structure TupleSwitches (G : GroupOn α) (F : Finset α) (I : κ → Fin w → α)
    (b c : α) where
  width : ℕ
  test : (Fin width → Fin w → α) → α → α → Prop
  invariant : ∀ g : G, Fixes G F g → ∀ u x y,
    test (fun i => g.val ∘ u i) (g.val x) (g.val y) ↔ test u x y
  positions : ∀ m (j : Fin m), ∃ e : (Fin m ×ₗ Fin width) ↪o κ, ∀ i,
    test (fun t => I (e (toLex (i,t)))) b c ↔ i = j

theorem switches [DecidableEq α] [Nonempty κ] [NoMinOrder κ] [NoMaxOrder κ]
    (b c : α) (bad : ¬ TI G I (insert b (insert c F))) :
    Nonempty (TupleSwitches G F I b c) := by
  let H := pointTupleAction G (insert c F) w
  let K (i : κ) : PointTupleSort α w := Sum.inr (I i)
  have no : ¬ OrbitIndiscernibleOn H K Set.univ {Sum.inl b} := by
    intro ok
    apply bad
    intro n p q
    obtain ⟨_,⟨g,hg,rfl⟩,fg,m⟩ := ok n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    have gb : g b = b := Sum.inl.inj (fg _ (mem_singleton_self _))
    exact ⟨⟨g,hg.1⟩,fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ gb) (hg.2 x),
      fun i j => congrFun (Sum.inr.inj (m i)) j⟩
  obtain ⟨A⟩ := singleton_switches_of_break K (.inl b) no
  let act (g : G) (u : Fin A.width → Fin w → α) (x : α) :=
    A.test (fun i => Sum.inr (g.val ∘ u i)) (.inl (g.val x))
  let T (u : Fin A.width → Fin w → α) (x y : α) :=
    ∃ g : G, Fixes G F g ∧ g.val y = c ∧ act g u x
  refine ⟨⟨A.width,T,?_,?_⟩⟩
  · intro g fg u x y
    constructor
    · rintro ⟨s,fs,sy,p⟩
      exact ⟨s*g,fixes_mul G fs fg,sy,p⟩
    · rintro ⟨s,fs,sy,p⟩
      refine ⟨s*g⁻¹,fixes_mul G fs (fixes_inv G fg),?_,?_⟩
      · change s.val (g.val.symm (g.val y)) = c
        rw [g.val.symm_apply_apply,sy]
      change A.test (fun i => .inr (fun t => s.val (g.val.symm (g.val (u i t)))))
        (.inl (s.val (g.val.symm (g.val x))))
      simpa only [act,Function.comp_def,g.val.symm_apply_apply] using p
  · intro m j
    obtain ⟨e,good⟩ := A.positions m j
    refine ⟨e,fun i => ?_⟩
    refine Iff.trans ?_ (good i)
    constructor
    · rintro ⟨g,fg,gc,p⟩
      let g' : H := ⟨pointTuplePerm w g.val,⟨g.val,
        ⟨g.property,fun x hx => (mem_insert.mp hx).elim (fun k => k ▸ gc) (fg x)⟩,rfl⟩⟩
      exact (A.invariant g' (fun t => K (e (toLex (i,t)))) (.inl b)).mp p
    · intro p
      exact ⟨1,fixes_one G _,rfl,p⟩

theorem NoPairCoding.separated [Infinite α] [Infinite κ]
    (h : NoPairCoding G Set.univ) (oligo : ∀ n, Finite (TupleOrbits G α n))
    (ind : TI G I D) (y : α) {k l : ℕ}
    (a b : Fin k ↪o κ) (c d : Fin l ↪o κ)
    (ab : ∀ i, a i < b i) (cd : ∀ j, c j < d j) (sep : ∀ i j, b i < c j) :
    (∃ g : G, Fixes G D g ∧ g.val y = y ∧ ∀ i, g.val ∘ I (a i) = I (b i)) ∨
    (∃ g : G, Fixes G D g ∧ g.val y = y ∧ ∀ i, g.val ∘ I (c i) = I (d i)) := by
  classical
  let H := pointTupleAction G D w
  let K (i : κ) : PointTupleSort α w := .inr (I i)
  have hand {n : ℕ} (p q : Fin n ↪o κ)
      (hm : MatchOrbit H {Sum.inl y} (K ∘ p) (K ∘ q)) :
      ∃ g : G, Fixes G D g ∧ g.val y = y ∧ ∀ i, g.val ∘ I (p i) = I (q i) := by
    obtain ⟨_,⟨g,hg,rfl⟩,fix,mv⟩ := hm
    exact ⟨⟨g,hg.1⟩,hg.2,Sum.inl.inj (fix _ (mem_singleton_self _)),
      fun i => Sum.inr.inj (mv i)⟩
  obtain ⟨C,e,cover⟩ := one_exception_cut_of_intersecting_intervals (G:=H) K (.inl y)
    (fun _ _ _ _ hx hz => h.intersect oligo D I ind y hx hz)
  have leftSize {n : ℕ} (p : Fin n ↪o κ) (hp : ∀j,p j∈C.L) : leftCount C.L p=n := by
    have hsub : ∀x∈indexBlock p,x∈C.L := fun _ hx => indexBlock_subset hp hx
    rw [leftCount,filter_true_of_mem hsub,indexBlock_card]
  have rightSize {n : ℕ} (p : Fin n ↪o κ) (hp : ∀j,p j∈C.R) : leftCount C.L p=0 := by
    have hsub : ∀x∈indexBlock p,x∉C.L := fun _ hx hL => Set.disjoint_left.mp C.separated hL (indexBlock_subset hp hx)
    rw [leftCount,filter_false_of_mem hsub]; rfl
  by_cases left : ∀i,b i∈C.L
  · have also (i) := C.lower (ab i).le (left i)
    exact Or.inl (hand a b (C.same _ _ _ (fun j => Or.inl (also j)) (fun j => Or.inl (left j))
      ((leftSize a also).trans (leftSize b left).symm)))
  · push Not at left
    obtain ⟨i,hi⟩ := left
    have after (u : κ) (hu : b i<u) : u∈C.R := by
      by_cases named : some (b i)=e
      · have out : some u≠e := by rw [←named]; exact fun h => hu.ne' (Option.some_inj.mp h)
        exact (cover u out).resolve_left (fun h => hi (C.lower hu.le h))
      · exact C.upper hu.le ((cover (b i) named).resolve_left hi)
    have hc (j) := after (c j) (sep i j)
    have hd (j) := after (d j) ((sep i j).trans (cd j))
    exact Or.inr (hand c d (C.same _ _ _ (fun j => Or.inr (hc j)) (fun j => Or.inr (hd j))
      ((rightSize c hc).trans (rightSize d hd).symm)))

#print axioms switches
#print axioms NoPairCoding.separated
end KiwiLean.P25a
