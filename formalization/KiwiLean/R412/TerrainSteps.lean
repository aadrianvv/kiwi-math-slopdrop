import KiwiLean.R412.Terrain
import KiwiLean.R412.CutLength

/-!
# R412: the interpolation of a graph edge stays in its first star

If a sample is close to an interval end, the inverse estimate
puts it near that end in the graph. The ball containing that
auxiliary vertex cannot be mixed. Hence even a path allowed
to leave its initial physical edge can enter only edges of the
starting star.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

theorem close_tip (hx : F.send x = O.atPos e s)
    (hu : H.Tip O.length e t u) (ht : |s-t| ≤ 2) :
    T.tag x = T.sectors.tag u := by
  apply T.same
  apply T.inverse
  rw [hx,show F.send (T.port u) = O.atPos e t from (T.intrinsic.at_tip hu).symm]
  have hw := lipschitzWith_iff_dist_le_mul.mp (O.lip e) s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hw
  linarith

variable [Fintype E]

theorem contains_ball (hx : dist (F.send x) a ≤ 1) :
    a ∈ sheetSet O (T.sectors.star (T.tag x)) := by
  obtain ⟨f,s,hs,hf⟩ := O.cover (F.send x)
  obtain ⟨g,t,ht,hg⟩ := O.cover a
  refine ⟨g,T.sectors.mem_star.mpr ?_,t,ht,hg⟩
  rw [hf,hg] at hx
  rcases T.intrinsic.nearby hs ht (hx.trans_lt (by norm_num : (1:ℝ) < 2))
      (S := S) (fun k hk => by linarith [T.big hk]) with
    ⟨rfl,_⟩|⟨u,v,b,c,hu,hv,hl,hr⟩
  · exact T.position x f s hs hf
  have hp := T.close_tip hf hu (by linarith [abs_nonneg (t-c)])
  have hq := (T.sectors.fibre u v).mpr hl
  have he := (hp.trans hq).symm
  rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl he
  exact .inr he

theorem contains_arc (x y : X) : F.arc x y ⊆ sheetSet O (T.sectors.star (T.tag x)) := by
  rintro a ⟨t,ht,rfl⟩
  apply T.contains_ball
  rw [← F.start x y]
  refine (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) _ _).trans ?_
  rw [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1]
  exact ht.2

def axis (e : E) (x : X) :=
  H.reading O (T.sectors.star (T.tag x)) e (F.send x)

theorem read (hx : x ∈ T.core e) (hf : F.send x = O.atPos f t)
    (ht : t ∈ Set.Icc 0 (O.length f)) :
    T.axis e x = H.rod (T.sectors.star (T.tag x)) O.length e f t := by
  rw [axis,hf]
  exact T.intrinsic.read_at (T.sectors.acyclic _) (T.sectors.mem_star.mpr hx)
    (T.sectors.mem_star.mpr (T.position x f t ht hf)) ht

theorem own (hx : F.send x = O.atPos e t) (ht : t ∈ Set.Icc 0 (O.length e)) :
    T.axis e x = t :=
  (T.read (T.written _ ht hx) hx ht).trans (ite_eq_left rfl)

theorem extent (hx : x ∈ T.core e) :
    T.axis e x ∈ Set.Icc 0 (O.length e) :=
  T.intrinsic.read_range (T.sectors.acyclic _) (T.sectors.mem_star.mpr hx)
    (T.contains_ball (by rw [dist_self]; norm_num))

theorem interior (hx : x ∈ T.core e) (ht : T.axis e x ∈ Set.Ioo 0 (O.length e)) :
    O.atPos e (T.axis e x) = F.send x :=
  T.intrinsic.read_inside (T.sectors.acyclic _) (T.sectors.mem_star.mpr hx)
    (T.contains_ball (by rw [dist_self]; norm_num)) ht

end Terrain
end Diagram
end KiwiLean.R412.Routing
