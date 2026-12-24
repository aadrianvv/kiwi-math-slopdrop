import KiwiLean.R412.LPMinimize

/-!
# R412: the lexicographic basic optimum algorithm

Minimize once for the supplied cost and once per coordinate. Lock each
answer before continuing. The flatness invariant forces every tight-row
null direction at the recovered point to vanish in every coordinate,
which is exactly basicness in the original polytope.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def sweep (P : System ι m) (order : List ι) (s : ℕ) : List (Fin m) → Locks m → Point m
  | [], _ => 0
  | i::l, r =>
    let v := minimize P order s r (unit i)
    let y := sweep P order s l ((unit i,v)::r)
    Function.update y i v

def select (P : System ι m) (order : List ι) (s : ℕ) (c : Point m) :=
  let v := minimize P order s [] c
  sweep P order s (List.finRange m) [(c,v)]

variable {P : System ι m} {order : List ι} {s : ℕ} {r : Locks m} {x c : Point m}

theorem sweep_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits s)
    (l : List (Fin m)) (H : Face P r) (hr : FitBits r (queryBits m (Fintype.card ι) s)) :
    ∃ x, (locked P r).feasible x ∧
      (∀ i ∈ l, sweep P order s l r i = x i) ∧
      ∀ d : Point m, (∀ j ∈ P.active x, dot (P.row j) d = 0) → ∀ i ∈ l, d i = 0 := by
  induction l generalizing r with
  | nil =>
    obtain ⟨x,hx⟩ := H.nonempty
    exact ⟨x,hx,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨hv,hr'⟩ := minimize_spec ho hb hs H hr (unit_short i)
    have H' := H.cons hb hv
    obtain ⟨y,hy,he,hd⟩ := ih H' hr'
    obtain ⟨hy',hu⟩ := (locked_cons ..).mp hy
    refine ⟨y,hy',?_,?_⟩
    · have hyy := le_antisymm hu (hv.2 y hy')
      rw [dot_unit] at hyy
      intro j hj
      rw [sweep]
      by_cases hj' : j = i
      · subst j
        rw [Function.update_self]
        exact hyy.symm
      rw [Function.update_of_ne hj']
      exact he j ((List.mem_cons.mp hj).resolve_left hj')
    intro d h j hj
    rcases List.mem_cons.mp hj with rfl|hl
    · simpa only [dot_unit] using H'.flat _ hy d h _ (List.mem_cons_self ..)
    exact hd d h j hl

theorem select_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits s)
    (hx : P.feasible x) (hc : ∀ j, Short s (c j)) :
    let y := select P order s c
    P.feasible y ∧ P.basic y ∧ ∀ z, P.feasible z → dot c y ≤ dot c z := by
  obtain ⟨hv,hr⟩ := minimize_spec ho hb hs (start_face hx) (by simp [FitBits]) hc
  obtain ⟨y,hy,he,hd⟩ := sweep_spec ho hb hs (List.finRange m) ((start_face hx).cons hb hv) hr
  have he' : select P order s c = y := funext fun i => he i (by simp)
  rw [he']
  obtain ⟨hy',hu⟩ := (locked_cons ..).mp hy
  exact ⟨((locked_iff ..).mp hy').1,
    fun d h => funext fun i => hd d h i (by simp),
    fun z hz => hu.trans (hv.2 _ ((locked_iff ..).mpr ⟨hz,by simp⟩))⟩

#print axioms select_spec
end KiwiLean.R412.Adaptive.ExactLP
