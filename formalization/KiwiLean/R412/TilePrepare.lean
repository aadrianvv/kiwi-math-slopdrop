import KiwiLean.R412.TileRun

/-!
# R412: complete physical preprocessing for the used host

Start with only a connected covering witness and its inverse
inequality at the integral trial. Find the fixed spread gap,
run the forest replacement and label scan, cut three tiles per
long edge and certify all finite halo hypotheses. This does not
choose the original used subdiagram or solve the later LP.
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

namespace Diagram
open Spread

variable [Fintype X] [Fintype E] [Fintype V] [Nonempty E]
    {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
    {F : Interpolation G Y} {n i h : ℕ} {S : Finset E}

namespace Posts

variable {T : Host Z E} {z : V ⊕ ↥(H.deleted O.length S) → Z}
    {B : H.Bent O S h T (fun x => z (.inl x))}
    (U : H.Prepared O F n h i S T z B)

omit [Fintype X] [Fintype V] in
include U in
theorem run (R : H.Readout O p F n) (hc : H.Whole) (hh : 2 ≤ h)
    (he : Fintype.card E ≤ h) (hd : 1 ≤ n) :
    Nonempty (Run G H O.length S n (distanceUnit h i n) (searchRadius h i n) Z) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hd
  let M := fun l : Long S => Classical.choice (U.marks R hh l.property)
  obtain ⟨W⟩ := bundle M U hc
  obtain ⟨P⟩ := placed W U (Prepared.large (i := i) R hh)
  obtain ⟨tag,ht,hp,ha,hb⟩ := (H.shades S).recovered M W hc hn
  obtain ⟨L⟩ := P.tracks U
  let A := P.physical U hc hh hn ht hp ha hb
  have hr := radius_bounds hh hn i
  dsimp only at hr
  rw [distanceUnit_eq,searchRadius_eq]
  refine ⟨Hair.owners W.wire,fun s => (M s.1).mark (throat s.2),
    fun s => (M s.1).probe (throat s.2),P.target,W.embedding,L,A,?_,rfl,fun _ => rfl,ht⟩
  exact ⟨hr.2.2.1,W.cluster U hh hn he⟩

end Posts

theorem preprocess (hc : H.Whole) (A : H.Intrinsic O p) (hg : G.Connected)
    (F : Interpolation G Y) (hn : 1 ≤ n) (hh : 2 ≤ h)
    (he : Fintype.card V + 3*Fintype.card E ≤ h)
    (hinv : ∀ x y, gd G x y ≤ n * dist (F.send x) (F.send y)) :
    ∃ i ≤ h, ∃ S : Finset E, ∃ _m : MetricSpace (H.StubSpace O.length S h),
      Nonempty (Posts.Run G H O.length S n (distanceUnit h i n) (searchRadius h i n)
        (H.StubSpace O.length S h)) := by
  have hd : (0:ℝ) < n := by exact_mod_cast hn
  have he' : Fintype.card E ≤ h := by omega
  obtain ⟨R⟩ := readout A hg hd hinv
  obtain ⟨i,S,m,T,z,B,U⟩ := prepare hc A hg F hd hh he' hinv
  exact ⟨i,U.level,S,m,Posts.run U R hc hh he' hn⟩

end Diagram
end KiwiLean.R412.Routing
