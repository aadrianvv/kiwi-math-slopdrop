import KiwiLean.R404.Dec26OrdinaryPhysicalOrientedLoops
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.LocallyFinite

/-! No empty or discontinuous parametrization stands in for an actual
hexagonal interface. At a lattice vertex the incoming and outgoing
linear segments agree exactly, even when the clock is an integer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set unitInterval KiwiLean.R404.OrdinaryLoopMetric
open scoped unitInterval

theorem draw_join {X} (R : ℝ) (embed : (ℝ × ℝ) → X) {e f : Step} (join : last e = first f) :
    sourceDraw R embed e 1 = sourceDraw R embed f 0 := by simp [sourceDraw,interp,join]

def traversal {X : Type*} (draw : Step → ℝ → X) (p : ℤ) (a : ℤ → Step) (t : I) : X :=
  let u := (p:ℝ)*t
  draw (a ⌊u⌋) (u-⌊u⌋)

theorem traversal_mem {X : Type*} (draw : Step → ℝ → X)
    (join : ∀ e f, last e = first f → draw e 1 = draw f 0)
    {p : ℤ} {w : Config} {a : ℤ → Step} (c : IsCycle p w a) :
    traversal draw p a ∈ portraits draw p a := by
  let h (t : I) : ℝ := (p:ℝ)*(t:ℝ)
  have cp : (0:ℝ)<p := by exact_mod_cast c.positive
  refine ⟨h,continuous_const.mul continuous_subtype_val,
    fun _ _ ht => mul_lt_mul_of_pos_left ht cp,?_,?_⟩
  · simp [h]
  · intro t k low high
    change draw (a ⌊h t⌋) (h t-⌊h t⌋) = draw (a k) (h t-k)
    rcases lt_or_eq_of_le high with lt | top
    · rw [Int.floor_eq_iff.mpr ⟨low,lt⟩]
    · have eq : h t = ((k+1:ℤ):ℝ) := by simpa only [Int.cast_add,Int.cast_one] using top
      rw [eq,Int.floor_intCast,sub_self,Int.cast_add,Int.cast_one,add_sub_cancel_left]
      exact (join _ _ (c.follows k)).symm

theorem portraits_continuous {X : Type*} [TopologicalSpace X] {draw : Step → ℝ → X}
    (cd : ∀ e, Continuous (draw e)) {p : ℤ} {a : ℤ → Step} {g : I → X}
    (mem : g ∈ portraits draw p a) : Continuous g := by
  obtain ⟨h,ch,sh,_,read⟩ := mem
  let T := Icc ⌊h 0⌋ ⌊h 1⌋
  let : Finite T := (Set.finite_Icc _ _).to_subtype
  let W (k : T) : Set I := h ⁻¹' Icc ((k:ℤ):ℝ) ((k:ℤ)+1:ℝ)
  have cover : ⋃ k, W k = univ := by
    refine eq_univ_of_forall fun t => ?_
    have mem : ⌊h t⌋ ∈ T := ⟨Int.floor_mono (sh.monotone (show (0:I)≤t from bot_le)),
      Int.floor_mono (sh.monotone (show t≤(1:I) from le_top))⟩
    exact mem_iUnion.mpr ⟨⟨_,mem⟩,Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  apply (locallyFinite_of_finite W).continuous cover (fun k => isClosed_Icc.preimage ch)
  intro k
  apply ((cd (a k)).comp (ch.sub continuous_const)).continuousOn.congr
  intro t ht
  exact read t k ht.1 ht.2

theorem physical_source_path {X : Type*} [TopologicalSpace X] (R : ℝ)
    (embed : (ℝ×ℝ)→X) (ce : Continuous embed) {p : ℤ} {a : ℤ→Step}
    {w : Config} (c : IsCycle p w a) :
    (portraits (sourceDraw R embed) p a).Nonempty ∧
    ∀ g ∈ portraits (sourceDraw R embed) p a, Continuous g := by
  refine ⟨⟨_,traversal_mem _ (fun _ _ h => draw_join R embed h) c⟩,fun _ h => portraits_continuous ?_ h⟩
  intro e
  apply ce.comp
  unfold interp
  fun_prop

#print axioms traversal_mem
#print axioms physical_source_path
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

