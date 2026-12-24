import KiwiLean.P25b.RankTree

/-! R408 §4, normalization lemma. One operation palette and one
transfer palette work for all trees and all prescribed root units. -/
noncomputable section
namespace KiwiLean.P25b.Normalize.Inputs
open Forward Finset
open scoped Classical
set_option autoImplicit false

variable {M U O I L : Type*} [Monoid M] [Group U] {φ : U →* M}
    (B : Inputs φ O I)

/-- A finite initial part of a branch, read from position i to n. -/
inductive Walk (p : Path M) : Tree I O L → ℕ → ℕ → Prop
  | stop {t i} : Walk p t i i
  | step {kids o i n} (a : I) (edge : p.seg i (i+1) = B.edge o a)
      (rest : Walk p (kids a) (i+1) n) : Walk p (.fork o kids) i n

variable {B} {R : Scale M} {T P : Finset O} {A : ℕ → Finset M}
    {u : U} {t : Raw U I O L} {t' : Tree I O L} {p : Path M} {i n : ℕ}

theorem Walk.initial (w : B.Walk p t' i n) (rb : B.Rebase u t t')
    (unit : ∀ j, j ≤ n → p.seg j j = 1)
    {e : ℕ} (ie : i ≤ e) (en : e ≤ n) : B.Route u t (p.seg i e) := by
  induction w generalizing t u with
  | stop =>
    rw [le_antisymm ie en,unit _ en]
    exact .stop
  | @step kids o i n a edge rest ih =>
    cases rb with
    | fork v below =>
      rcases ie.eq_or_lt with rfl|lt
      · rw [unit _ en]
        exact .stop
      rw [← p.add (Nat.le_succ i) lt,edge,B.move]
      exact .step a (ih (below a) unit lt en)

theorem Walk.good (w : B.Walk p t' i n) (rb : B.Rebase u t t') (ad : B.Admissible R T t)
    (unit : ∀ j, j ≤ n → p.seg j j = 1) {s e : ℕ} (is' : i ≤ s) (se : s ≤ e) (en : e ≤ n) :
    R.good (p.seg s e) := by
  induction w generalizing t u with
  | stop =>
    rw [show s=e by omega,unit _ en]
    simpa only [one_mul] using ad.safe u _ .stop
  | @step kids o i n a edge rest ih =>
    rcases is'.eq_or_lt with rfl|lt
    · have h := (Walk.step a edge rest).initial rb unit se en
      simpa only [one_mul] using ad.safe u _ h
    cases rb with
    | fork v below =>
      cases ad with
      | fork _ _ legal => exact ih (below a) (legal a) unit lt en

theorem Controlled.ready {x : ℕ → M} (h : B.Controlled R A P x t') : Ready A (R.height+1) x := by
  cases h with
  | leaf a | fork a => exact a

theorem Walk.track (w : B.Walk p t' i n)
    (h : B.Controlled R A P (R.trace p i) t') {s : ℕ} (is' : i ≤ s) (sn : s ≤ n) :
    Ready A (R.height+1) (R.trace p s) ∧
      (s < n → ∃ o ∈ P, ∃ a, p.seg s (s+1) = B.edge o a) := by
  induction w with
  | stop =>
    exact ⟨le_antisymm is' sn ▸ h.ready,fun _ => by omega⟩
  | @step kids o i n a edge rest ih =>
    cases h with
    | fork ready mem below =>
      rcases is'.eq_or_lt with rfl|lt
      · exact ⟨ready,fun _ => ⟨o,mem,a,edge⟩⟩
      exact ih (by rw [Scale.trace,edge]; exact below a) lt sn

inductive Uses (P : Finset O) : Tree I O L → Prop
  | leaf {l} : Uses P (.leaf l)
  | fork {o kids} (mem : o ∈ P) (below : ∀ a, Uses P (kids a)) : Uses P (.fork o kids)

theorem Controlled.uses {x : ℕ → M} (h : B.Controlled R A P x t') : Uses P t' := by
  induction h with
  | leaf => exact .leaf
  | fork _ mem _ ih => exact .fork mem ih

/-- Uniform finite normalization of all operations and interval products.
The tree shape and the root coordinate are unchanged. -/
theorem normalize [Finite I] (B : Inputs φ O I) (R : Scale M) (D : Finset M)
    (orbits : ∀ x, R.good x → ∃ u, x * φ u ∈ D) (ops : Finset O) :
    ∃ (P : Finset O) (Q : Finset M), ∀ t : Raw U I O L, B.Admissible R ops t →
      ∀ u, ∃ t', B.Rebase u t t' ∧ Uses P t' ∧
      ∀ (p : Path M) n, B.Walk p t' 0 n → (∀ j, j ≤ n → p.seg j j = 1) →
        ∀ s e, s ≤ e → e ≤ n → p.seg s e ∈ Q := by
  let _ := Fintype.ofFinite I
  obtain ⟨A,norm⟩ := simultaneous φ R.good D orbits (R.height+1)
  obtain ⟨P,build⟩ := B.construct (L := L) ops norm
  let J := (range (R.height+1)).biUnion A
  let E := image₂ B.edge P univ
  refine ⟨P,Scale.palette (R.diagonal J) E R.height,?_⟩
  intro t ad u
  obtain ⟨out,rb,h⟩ := build t ad u
  refine ⟨out,rb,h.uses,?_⟩
  intro p n walk unit s e se en
  have valid : R.Valid p n :=
    ⟨unit,fun i _ ij jn => walk.good rb ad unit (Nat.zero_le i) ij jn⟩
  have track := fun i le => walk.track h (Nat.zero_le i) le
  refine Scale.products valid ?_ ?_ se en
  · intro j jn r rh
    exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),(track j jn).1.fits r (by omega)⟩
  intro j jn
  obtain ⟨o,mem,a,eq⟩ := (track j jn.le).2 jn
  rw [eq]
  exact mem_image₂_of_mem mem (mem_univ _)

#print axioms normalize
end KiwiLean.P25b.Normalize.Inputs
