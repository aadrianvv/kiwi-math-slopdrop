import KiwiLean.R412.SheetClock

/-!
# R412: actual plans for every feasible trial

The complete clock history uses the decoded quotient and mask of
that very point of the LP. Keep this identity when the search
changes trial points. No existence of a valid plan is required
from the caller.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Bump

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {N m M k : ℕ} {b : ℝ} {aux : X → Prop} (S : Sheet X I B L E N)

def Implements (J : S.Columns ↪ Fin m) (aux : X → Prop) (b : ℝ)
    (plan : Point m → History X M) :=
  ∀ y, (S.matrix J).feasible y →
    ∃ C : Clock X I M N m, S.Output J aux b y C ∧ C.Complete (plan y) ∧
      ∀ x z, pdist ((plan y).previous 0) x z = 0

variable {S} {Y : Type*} [MetricSpace Y] [Fintype E] {F : Interpolation S.graph Y}
  {J : S.Columns ↪ Fin m} {q : Point m → History X M}

omit [Fintype E] in
theorem Implements.valid (h : S.Implements J aux b q) (T : Type*) :
    Clock.ValidPlan I N (S.matrix J).feasible (S.coor J) univ.toList
      (fun _ : T => q) := by
  intro _ y hy
  obtain ⟨C,o,hc,h0⟩ := h y hy
  exact ⟨C,o.coor,o.vertices,o.values,o.input,hc,h0⟩

theorem Schedule.plan (A : S.Schedule aux b (4096*k)) (H : S.Data F b)
    (J : S.Columns ↪ Fin m) (x : X) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ p : Point m → History X (4096*k), S.Implements J aux b p := by
  have he (y : Point m) : ∃ W, (S.matrix J).feasible y →
      ∃ C : Clock X I (4096*k) N m, S.Output J aux b y C ∧ C.Complete W ∧
        ∀ x z, pdist (W.previous 0) x z = 0 := by
    by_cases hy : (S.matrix J).feasible y
    · obtain ⟨C,hC⟩ := A.prepare H hy
      obtain ⟨W,hw,h0⟩ := hC.input.build x (Clock.initial X) hk hn
      exact ⟨W,fun _ => ⟨C,hC,hw,fun _ _ => by rw [h0]; rfl⟩⟩
    · let P : Tower X (4096*k) := ⟨x,fun _ _ _ => x,fun _ _ => ⟨0,by omega⟩⟩
      exact ⟨⟨P,fun _ => ⟨fun _ _ => x,fun _ _ _ => x⟩,fun _ => Clock.initial X⟩,
        fun h => (hy h).elim⟩
  choose p hp using he
  exact ⟨p,hp⟩

end KiwiLean.R412.Adaptive.Sheet
