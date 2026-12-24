import KiwiLean.R412.FoldedMap
import KiwiLean.R412.FoldTracks

/-!
# R412: the actual bounded family of inverse-slope tracks

Assign each graph vertex to one original interval and one
oriented passage through its new edge. In particular no point
on a folded stub is lost at the direction change, and ties
between incident intervals require no exclusivity assumption.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Bent

variable {H : Diagram V E} {O : Host Y E} {q : V → Y} {S : Finset E} {h : ℕ}
  {T : Host Z E} {p : V → Z} {G : SimpleGraph X}

variable (B : H.Bent O S h T p) (F : Interpolation G Y)

structure Slot (x : X) where
  old : E
  atOld : ℝ
  onOld : atOld ∈ Set.Icc 0 (O.length old)
  before : F.send x = O.atPos old atOld
  face : E × Bool
  leg : face ∈ (B.clock old).march.pieces
  atNew : ℝ
  after : atNew = (B.clock old).march.coord face ((B.clock old).rate * atOld)
  onNew : atNew ∈ Set.Icc 0 (T.length face.1)
  output : (B.push F).send x = T.atPos face.1 atNew

theorem slot (A : H.Intrinsic O q) (x : X) : Nonempty (B.Slot F x) := by
  obtain ⟨e,t,ht,hx⟩ := O.cover (F.send x)
  obtain ⟨i,hi,hu,he⟩ := (B.clock e).sample A ht
  exact ⟨⟨e,t,ht,hx,i,hi,_,rfl,hu,(B.at_pos F ht hx).trans he⟩⟩

namespace Slot

variable {B F} {x y : X} (u : B.Slot F x) (v : B.Slot F y)
  {D : ℝ}

def key := (u.old,u.face)

theorem inverse (A : H.Intrinsic O q) (hd : 0 ≤ D)
    (hinv : ∀ a b, gd G a b ≤ D*dist (F.send a) (F.send b)) (hk : u.key = v.key) :
    gd G x y ≤ D*((h:ℝ)+1)*|u.atNew-v.atNew| := by
  have he : u.old = v.old := congrArg Prod.fst hk
  have hf : u.face = v.face := congrArg Prod.snd hk
  refine (hinv x y).trans ?_
  rw [u.before,v.before,u.after,v.after,he,hf,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  have hl := lipschitzWith_iff_dist_le_mul.mp (O.lip v.old) u.atOld v.atOld
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  exact hl.trans ((B.clock _).inverse A _ _ _)

theorem long (A : H.Intrinsic O q) (he : u.old ∉ S) :
    u.face.1 = u.old ∧ u.atNew = u.atOld/((h:ℝ)+1) := by
  rw [u.after]
  exact (B.clock _).direct A he u.leg

theorem short (he : u.old ∈ S) :
    u.face.1 ∈ S ∧ H.Linked S (H.src u.old) (H.src u.face.1) := by
  rcases (B.clock _).localize _ u.leg with hf | h
  · rw [hf]
    exact ⟨he,.refl _⟩
  exact h.2

end Slot

theorem tracks [Fintype X] (A : H.Intrinsic O q) {D D₀ : ℝ}
    (hd : 0 ≤ D) (hD : D*((h:ℝ)+1) ≤ D₀/2)
    (hinv : ∀ x y, gd G x y ≤ D*dist (F.send x) (F.send y)) :
    Nonempty (Tracks (B.push F) T D₀ (E × E × Bool)) := by
  let u := fun x => Classical.choice (B.slot F A x)
  refine ⟨⟨fun i => univ.filter (fun x => (u x).key = i),fun i => i.2.1,
    fun _ x => (u x).atNew,fun x => ⟨_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,?_,?_⟩⟩
  · intro i x hx
    rw [← (mem_filter.mp hx).2]
    exact ⟨(u x).onNew,(u x).output⟩
  intro i x hx y hy
  exact ((u x).inverse (u y) A hd hinv
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)).trans
      (mul_le_mul_of_nonneg_right hD (abs_nonneg _))

theorem count [Fintype E] : Fintype.card (E × E × Bool) = 2*Fintype.card E^2 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  ring

end Diagram.Bent
end KiwiLean.R412.Routing
