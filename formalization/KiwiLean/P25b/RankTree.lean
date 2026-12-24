import KiwiLean.P25b.RankOperation

/-! R408 §4. Normalize a branching tree from the top down. Raw
instructions are indexed by the prescribed output coordinate. Child
units are chosen once at their parent and passed down as prescriptions.
All hypotheses on transfers concern individual paths. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Forward Finset
open scoped Classical
set_option autoImplicit false

inductive Tree (I O L : Type*) where
  | leaf (l : L)
  | fork (o : O) (kids : I → Tree I O L)

variable {M U O I L : Type*} [Monoid M] [Group U] {φ : U →* M}
abbrev Raw (U I O L : Type*) := Tree I (U → O) (U → L)

namespace Inputs
variable (B : Inputs φ O I)

/-- All products from the root, with arbitrary changes of coordinates
including those at the bottom of the path. -/
inductive Route : U → Raw U I O L → M → Prop
  | stop {u t} : Route u t 1
  | step {u o kids v y} (a : I) (rest : Route v (kids a) y) :
    Route u (.fork o kids) ((B.edge (o u) a * φ v) * y)

def Safe (R : Scale M) (u : U) (t : Raw U I O L) (x : M) : Prop :=
  ∀ y, B.Route u t y → R.good (x*y)

inductive Admissible (R : Scale M) (T : Finset O) : Raw U I O L → Prop
  | leaf {l} (paths : ∀ u, B.Safe R u (.leaf l) 1) : Admissible R T (.leaf l)
  | fork {o kids} (finite : ∀ u, ∃ w, B.change (o u) w ∈ T)
      (paths : ∀ u, B.Safe R u (.fork o kids) 1)
      (below : ∀ a, Admissible R T (kids a)) : Admissible R T (.fork o kids)

/-- A legal change of coordinates with root unit u. -/
inductive Rebase : U → Raw U I O L → Tree I O L → Prop
  | leaf {u l} : Rebase u (.leaf l) (.leaf (l u))
  | fork {u o kids out} (w : I → U) (below : ∀ a, Rebase (w a) (kids a) (out a)) :
    Rebase u (.fork o kids) (.fork (B.change (o u) w) out)

inductive Controlled (R : Scale M) (A : ℕ → Finset M) (P : Finset O) :
    (ℕ → M) → Tree I O L → Prop
  | leaf {x l} (ready : Ready A (R.height+1) x) : Controlled R A P x (.leaf l)
  | fork {x o kids} (ready : Ready A (R.height+1) x) (mem : o ∈ P)
      (below : ∀ a, Controlled R A P (R.step x (B.edge o a)) (kids a)) :
    Controlled R A P x (.fork o kids)

variable {B} {R : Scale M} {T P : Finset O} {A : ℕ → Finset M}
    {u : U} {t : Raw U I O L} {t' : Tree I O L}

theorem Admissible.safe (ad : B.Admissible R T t) (v : U) : B.Safe R v t 1 := by
  cases ad with
  | leaf h => exact h v
  | fork _ h _ => exact h v

theorem construct [Finite I] (B : Inputs φ O I) (T : Finset O)
    (norm : Normalizes φ R.good (R.height+1) A) :
    ∃ P : Finset O, ∀ t : Raw U I O L, B.Admissible R T t →
      ∀ u, ∃ t', B.Rebase u t t' ∧ B.Controlled R A P (fun _ => 1) t' := by
  obtain ⟨P,update⟩ := B.local_step T norm
  refine ⟨P,?_⟩
  intro t ad
  suffices ∀ u x, Ready A (R.height+1) x →
      (∀ i, i ≤ R.height → B.Safe R u t (x i)) →
      ∃ t', B.Rebase u t t' ∧ B.Controlled R A P x t' from
    fun u => this u _ (start norm) (fun _ _ => ad.safe u)
  induction ad with
  | leaf =>
    intro u x ready _
    exact ⟨_,.leaf,.leaf ready⟩
  | @fork o kids finite paths below ih =>
    intro u x ready safe
    have good (a : I) (i : ℕ) (hi : i < R.height+1) : R.good (x i * B.edge (o u) a) := by
      simpa only [map_one,mul_one] using safe i (by omega) _
        (.step (v := 1) a .stop)
    obtain ⟨w,mem,sub⟩ := update _ (finite u) x ready good
    have next (a : I) (i : ℕ) (hi : i ≤ R.height) :
        B.Safe R (w a) (kids a) (R.step x (B.edge (B.change (o u) w) a) i) := by
      rw [Scale.step]
      split
      · intro y path
        rw [B.move,mul_assoc]
        exact safe i hi _ (.step a path)
      exact (below a).safe _
    choose out hout using fun a => ih a _ _ (sub a) (next a)
    exact ⟨_,.fork w (fun a => (hout a).1),.fork ready mem (fun a => (hout a).2)⟩

#print axioms construct
end Inputs
end KiwiLean.P25b.Normalize
