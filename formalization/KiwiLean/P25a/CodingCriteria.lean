import KiwiLean.P25a.MarkerCoding

/-! R407. The Braunfeld–Laskowski criteria from absence of tuple
coding. A failure of triviality reduces to two real parameters over
a finite base. A failure of exclusion gives two independent switches
and hence a direct coding table. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} [Infinite α] [DecidableEq α] {G : GroupOn α}
    {κ η : Type} [LinearOrder κ] [NoMinOrder κ] [NoMaxOrder κ] [Nonempty κ]
    [LinearOrder η] [NoMinOrder η] [NoMaxOrder η] [Nonempty η]
    {w v : ℕ} {I : κ → Fin w → α} {J : η → Fin v → α}

namespace NoPairCoding
variable (h : NoPairCoding G Set.univ) (oligo : ∀ n, Finite (TupleOrbits G α n))
include h oligo

theorem trivial (ind : TI G I ∅) (D : Finset α) (all : ∀ z ∈ D, TI G I {z}) :
    TI G I D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases small : D.card ≤ 1
    · rcases D.eq_empty_or_nonempty with rfl|⟨b,hb⟩
      · exact ind
      have eq := Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
        (by simpa using small)
      exact eq ▸ all b hb
    obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
    let F := (D.erase b).erase c
    have fb : insert b F = D.erase c := by
      dsimp only [F]
      rw [Finset.erase_right_comm,insert_erase (mem_erase.mpr ⟨bc,hb⟩)]
    have fc : insert c F = D.erase b := insert_erase (mem_erase.mpr ⟨bc.symm,hc⟩)
    have fbc : insert b (insert c F) = D := by rw [fc,insert_erase hb]
    have ib : TI G I (insert b F) := by
      rw [fb]
      exact ih _ (erase_ssubset hc) (fun z hz => all z (mem_of_mem_erase hz))
    have ic : TI G I (insert c F) := by
      rw [fc]
      exact ih _ (erase_ssubset hb) (fun z hz => all z (mem_of_mem_erase hz))
    by_contra no
    obtain ⟨_,T,ex⟩ := h.finite_markers oligo b c ib ic (fbc.symm ▸ no)
    exact h.no_marker oligo (marker_family_of_tables G oligo F c T ex).some

theorem both (i : TI G I ∅) (j : TI G J ∅) (a : OverTuple G I J) (b : OverTuple G J I)
    {ρ σ : Type} [Fintype ρ] [LinearOrder ρ] [Fintype σ] [LinearOrder σ]
    (p p' : ρ ↪o κ) (q q' : σ ↪o η) :
    ∃ g : G, (∀ t, g.val ∘ I (p t) = I (p' t)) ∧ ∀ t, g.val ∘ J (q t) = J (q' t) := by
  let L (x : ρ × Fin w) := I (p' x.1) x.2
  let R (x : σ × Fin v) := J (q x.1) x.2
  have ir := h.trivial oligo i (univ.image R) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact a _ _)
  have jl := h.trivial oligo j (univ.image L) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact b _ _)
  obtain ⟨f,ff,fm⟩ := finite_ti ir p p'
  obtain ⟨s,fs,sm⟩ := finite_ti jl q q'
  refine ⟨s*f,?_,?_⟩
  · intro t
    ext x
    change s.val ((f.val ∘ I (p t)) x) = _
    rw [fm]
    exact fs _ (mem_image_of_mem L (mem_univ (t,x)))
  · intro t
    ext x
    change s.val (f.val (J (q t) x)) = _
    rw [show f.val (J (q t) x) = J (q t) x from ff _ (mem_image_of_mem R (mem_univ (t,x)))]
    exact congrFun (sm t) x

theorem exclusion (i : TI G I ∅) (j : TI G J ∅) (a : OverTuple G I J) (b : OverTuple G J I)
    (y : α) : TI G I {y} ∨ TI G J {y} := by
  by_contra! no
  obtain ⟨A⟩ := switches (I := I) (G := G) (F := ∅) y y (by simpa using no.1)
  obtain ⟨B⟩ := switches (I := J) (G := G) (F := ∅) y y (by simpa using no.2)
  let T (u : Fin A.width × Fin w → α) (t : Fin B.width × Fin v → α) (x : α) :=
    A.test (Function.curry u) x x ∧ B.test (Function.curry t) x x
  apply h ∅ T
  · intro g fg u t x
    exact and_congr (A.invariant g fg (Function.curry u) x x)
      (B.invariant g fg (Function.curry t) x x)
  intro m
  let l := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin A.width) κ).some
  let r := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin B.width) η).some
  choose p hp using A.positions m
  choose q hq using B.positions m
  choose g gl gr using fun u t => h.both oligo i j a b (p u) l (q t) r
  let left (s : Fin m) (x : Fin A.width × Fin w) := I (l (toLex (s,x.1))) x.2
  let right (s : Fin m) (x : Fin B.width × Fin v) := J (r (toLex (s,x.1))) x.2
  let cell (z : Fin m × Fin m) := (g z.1 z.2).val y
  refine ⟨left,right,cell,fun _ => Set.mem_univ _,?_⟩
  rintro s t ⟨x,z⟩
  have ltest := A.invariant (g x z) (by simp [KiwiLean.R418.StronglyMinimalAction.Fixes])
    (fun u => I (p x (toLex (s,u)))) y y
  have rtest := B.invariant (g x z) (by simp [KiwiLean.R418.StronglyMinimalAction.Fixes])
    (fun u => J (q z (toLex (t,u)))) y y
  simp only [gl,gr] at ltest rtest
  exact (and_congr (ltest.trans (hp x s)) (rtest.trans (hq z t))).trans
    ⟨fun k => Prod.ext k.1.symm k.2.symm,
      fun eq => ⟨(Prod.mk.inj eq).1.symm,(Prod.mk.inj eq).2.symm⟩⟩

theorem tuple_laws : TupleLaws G :=
  ⟨fun i D a => h.trivial oligo i D a,fun i j a b y => h.exclusion oligo i j a b y⟩

end NoPairCoding

theorem growth_of_no_pair_coding [Countable α] (cl : Closed G)
    (oligo : ∀ n, Finite (TupleOrbits G α n)) (h : NoPairCoding G Set.univ) :
    AtMostExponential G :=
  growth_of_tuple_laws cl oligo (h.tuple_laws oligo)

#print axioms NoPairCoding.tuple_laws
#print axioms growth_of_no_pair_coding
end KiwiLean.P25a
