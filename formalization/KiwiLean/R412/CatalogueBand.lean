import KiwiLean.R412.Catalogue

/-!
# R412: the selected dyadic label and global edge position

Every observed size lies in a half-open dyadic band, including
the unit-size labels and the upper endpoint of the distance cap.
A choice is made once before inspecting bands. Translate back the
shift of the chosen star to express a position on the base edge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Bump Perturbation

private theorem dyadic_band (n : ℕ) {x : ℝ} (h : 1 ≤ x) (hb : x ≤ 2^n) :
    ∃ i : Fin (n+1), x ∈ Set.Ico (2^i.val) (2*2^i.val) := by
  induction n with
  | zero =>
    rw [pow_zero] at hb
    exact ⟨0,h,by norm_num; linarith⟩
  | succ n ih =>
    rcases lt_or_ge x (2*2^n) with hh|hh
    · rcases le_or_gt x (2^n) with hu|hu
      · obtain ⟨i,hi⟩ := ih hu
        exact ⟨i.castSucc,hi⟩
      exact ⟨⟨n,by omega⟩,hu.le,hh⟩
    rw [pow_succ'] at hb
    exact ⟨⟨n+1,by omega⟩,by simpa only [pow_succ'] using hh,
      by change x < 2*2^(n+1); rw [pow_succ']; linarith⟩

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  (D : C.Choice T H W σ)

namespace Choice

def active (a : C.Test) (x : X) := D.pick x = a.1

def pos (x : X) :=
  let Z := C.job T H (D.pick x)
  Z.P.direction Z.g * (D.t x - Z.P.shift Z.g)

theorem change {a : C.Test} {x y : X} (hx : D.active a x) (hy : D.active a y) :
    |D.pos x-D.pos y| = |D.t x-D.t y| := by
  unfold active at hx hy
  unfold pos
  rw [hx,hy]
  simp only [← mul_sub,sub_sub_sub_cancel_right,abs_mul,ChannelMap.unit,one_mul]

theorem covers (i : J×I×X) (hi : i ∈ R.sheet.labels.labels) :
    ∃ a : C.Test, i ∈ band R.sheet.labels T.D (C.radius a) ∧ D.active a (labelVertex i) := by
  have hh : size T.D (R.sheet.labels.points i) ≤ 2^levels (Fintype.card X) := by
    refine max_le (one_le_pow₀ (by norm_num)) (peak_le (by positivity) ?_)
    rintro ⟨u,v⟩ _
    have hd := T.distance H u v
    exact hd.1.trans (hd.2.trans (by exact_mod_cast levels_bound _))
  obtain ⟨n,hn⟩ := dyadic_band _ (one_le_size ..) hh
  exact ⟨(D.pick (labelVertex i),n),mem_filter.mpr ⟨hi,hn⟩,rfl⟩

end Choice
end KiwiLean.R412.Routing.Scheme.Catalogue
