import KiwiLean.R412.ClockPrefixData

/-!
# R412: the executable forward transition for a clock

The first set of tapes forms the outer and inner colorings. A separate
tape becomes the new carrier coloring only *after* the new distance has
been computed. No real metric or future coloring is an input.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Kit
open Shifts Shifts.Exact Clock

abbrev Deal (X : Type*) (M T : ℕ) := Layer.Coins X (Cell X M) M T × Tape X M T

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m h T : ℕ}
    (Q : Kit X I M N m) (hm : 0 < M) (S : Stage X M) (j : ℕ)

def colors (w : Layer.Coins X (Cell X M) M T) :=
  (Q.atLevel S j).color (Q.v j) (α M) Q.vertices hm w

def finish (c : Colors X (Cell X M) M) (w : Tape X M T) :=
  let d := Q.table S j c
  (takeFirst d (Q.u j) Q.vertices hm w).map fun z => S.save Q.vertices j z d

def step (w : Deal X M T) : Option (Stage X M) :=
  (Q.colors hm S j w.1).bind (fun c => Q.finish hm S j c w.2)

variable {Q hm S} {C : Clock X I M N m} {W : History X M}

theorem Models.finish_spec (H : Q.Models C) (ht : S.Tracks W h) (hh : h ≤ N)
    (hw : C.Ready W h) (h0 : W.previous 0 = initial X) (c : Colors X (Cell X M) M)
    (hc : (C.level W h).valid c (C.v h) (Parameters.alpha M))
    {w : Tape X M T} {R : Stage X M} (hs : Q.finish hm S h c w = some R) :
    R.Good C (h+1) := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hs
  have he := H.table_eq ht hh c
  obtain ⟨hq,hp,hi⟩ := takeFirst_spec he H.cover hz
  rw [H.u_eq hh] at hq hp
  let V := Clock.update W h c
  have hc' : (C.level V h).valid (V.colors h) (C.v h) (Parameters.alpha M) := by
    simp only [V,Clock.update,Function.update_self]
    exact hc
  rw [Stage.save_eq _ H.cover]
  exact ⟨_,(hw.use_colors c).extend hc' hq hp,
    (append_previous V h _ z.colors z.index (Nat.zero_le _)).trans h0,
    (ht.updated c).install he hi⟩

theorem Models.step_spec (H : Q.Models C) (hs : S.Good C h) (hh : h ≤ N)
    {w : Deal X M T} {R : Stage X M} (hr : Q.step hm S h w = some R) :
    R.Good C (h+1) := by
  obtain ⟨W,hw,h0,ht⟩ := hs
  obtain ⟨c,hc,he⟩ := Option.bind_eq_some_iff.mp hr
  have hu := (H.atLevel_eq ht hh).color_spec H.cover (w := w.1) (v := Q.v h)
    (a := α M) (hm := hm) hc
  rw [H.v_eq hh,α_eq] at hu
  exact H.finish_spec ht hh hw h0 c hu he

#print axioms Models.step_spec
end KiwiLean.R412.Bump.Exact.Kit
