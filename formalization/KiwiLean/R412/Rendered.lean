import KiwiLean.R412.PrintGaps
import KiwiLean.R412.HostLayout

/-!
# R412: the output paths and lengths realize the fixed diagram

The proof of admissibility supplies interior sets. The program
itself only reads the chosen orders, the socket endpoints and the
static gap labels. The resulting paths and prices are equal on
every named piece to those of the certified subdivision.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}
  {Y F A : Type*} {K : Diagram Y F}

namespace Sockets

variable [DecidableEq F] (S : Sockets P K A) {o : List E} (ho : ∀ e, e ∈ o)

def frame (n : ℕ) (o : List E) (orders : E → List X) :=
  Frame.render o S.piece (S.vertex ∘ K.src) (S.vertex ∘ K.dst) (fun e => (P e).internal)
    R.graph.dist n orders

include ho in
theorem frame_spec (n : ℕ) {orders : E → List X} (hh : ∀ e, (Z e).order = orders e)
    (M : Interiors P Z) :
    (S.frame n o orders).path = (S.divide M).path ∧
    (S.frame n o orders).fee = S.price n := by
  have he (g : F) : (S.frame n o orders).path g = (S.divide M).path g ∧
      (S.frame n o orders).fee g = S.price n g := by
    cases h : o.find? (fun e => S.piece e = g) with
    | none =>
      have hn : ¬S.used g := by
        rintro ⟨e,he⟩
        exact (List.find?_eq_none.mp h e (ho e)) (decide_eq_true he)
      constructor
      · simp only [frame,Frame.render,h,S.unused_path M g hn,Function.comp_apply]
      funext a b
      simp only [frame,Frame.render,h,Option.isSome_none,Bool.false_eq_true,ite_false,
        price,ite_eq_right hn]
    | some e =>
      have hg : S.piece e = g := by
        have hx := List.find?_some h
        exact of_decide_eq_true hx
      subst g
      have hu : S.used (S.piece e) := ⟨e,rfl⟩
      constructor
      · simp only [frame,Frame.render,h,S.used_path,hh,Function.comp_apply]
      funext a b
      simp only [frame,Frame.render,h,Option.isSome_some,ite_true,price,ite_eq_left hu]
      cases a <;> cases b <;> rfl
  exact ⟨funext (fun g => (he g).1),funext (fun g => (he g).2)⟩

include ho in
theorem frame_net (n : ℕ) {orders : E → List X} (hh : ∀ e, (Z e).order = orders e)
    (M : Interiors P Z) :
    (S.frame n o orders).net =
      reinsert (layout R.graph Z) Sum.inl (S.extra M) n := by
  obtain ⟨hp,hf⟩ := S.frame_spec ho n hh M
  rw [← S.exact_reinsertion M n]
  funext x y b
  rw [Frame.net,hp,hf]
  rfl

#print axioms frame_net
end Sockets

variable {V V₀ E₀ : Type*} {Y' F' : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {D : C.Choice T H W σ} [Fintype Y']

def Certified (H₀ : Diagram V₀ E₀) (G : SimpleGraph V) (f : V → X) (k : ℝ)
    (U : Frame X A) :=
  H₀.Realizes U.net ∧ Positive U.net ∧ Function.Injective f ∧
  ∀ x y, gd G x y ≤ distance U.net (f x) (f y) ∧ (distance U.net (f x) (f y) : ℝ) ≤ k*gd G x y

theorem Linkage.certify (B₀ : Linkage P H₀ Y' F') (A : Augmentation G R.graph)
    (hs : G.Connected) (sk : Skeleton D P Z)
    {k : ℝ} (hd : ∀ x y, gd G x y ≤ distance (layout R.graph Z) (A.inc x) (A.inc y) ∧
      (distance (layout R.graph Z) (A.inc x) (A.inc y) : ℝ) ≤ k * gd G x y)
    {o : List E} (ho : ∀ e, e ∈ o)
    {orders : E → List X} (hh : ∀ e, (Z e).order = orders e) :
    Certified H₀ G (Sum.inl ∘ A.inc) k (B₀.sockets.frame (Fintype.card V) o orders) := by
  obtain ⟨M⟩ := sk.interiors
  obtain ⟨ℓ,hℓ,he⟩ := B₀.sockets.lengths M _ (Fintype.card_pos_iff.mpr hs.nonempty)
    H.connected sk.distinct
  rw [Certified,B₀.sockets.frame_net ho _ hh M]
  exact ⟨⟨Y',‹_›,B₀.split,B₀.flip,B₀.sockets.divide M,ℓ,hℓ,he⟩,
    late_reinsertion A hs H.connected sk.distinct hd _⟩

#print axioms Linkage.certify
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
