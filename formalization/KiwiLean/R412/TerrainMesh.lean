import KiwiLean.R412.Terrain
import KiwiLean.R412.HaloMesh

/-!
# R412: actual samples on the whole interval and both halves

Near either endpoint use its own port. Else the covering
source arc has an endpoint within one, necessarily on this
very edge. On either side of the mark the chosen sample
has the corresponding tag, or lies near the mark in the graph.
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

include T in
theorem sample (e : E) (ht : t ∈ Set.Icc 0 (O.length e)) :
    ∃ x s, s ∈ Set.Icc 0 (O.length e) ∧ F.send x = O.atPos e s ∧ |s-t| ≤ 2 := by
  by_cases hl : t ≤ 2
  · exact ⟨_,0,⟨le_rfl,ht.1.trans ht.2⟩,T.start e,by rwa [zero_sub,abs_neg,abs_of_nonneg ht.1]⟩
  by_cases hr : O.length e - t ≤ 2
  · exact ⟨_,_,⟨ht.1.trans ht.2,le_rfl⟩,T.finish e,by rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)]⟩
  obtain ⟨x,y,r,h,he⟩ := F.covers (O.atPos e t)
  have he' : dist (O.atPos e t) (F.send x) ≤ 1 := by
    rw [he,← F.start x y]
    refine (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) _ _).trans ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2
  obtain ⟨f,s,hs,hf⟩ := O.cover (F.send x)
  rw [hf] at he'
  rcases T.intrinsic.nearby ht hs (he'.trans_lt (by norm_num : (1:ℝ) < 2)) (S := S)
      (fun k hk => by linarith [T.big hk]) with ⟨rfl,h₁⟩|⟨u,v,b,c,hu,_,_,hp⟩
  · exact ⟨x,s,hs,hf,by rwa [abs_sub_comm]⟩
  rcases hu with ⟨rfl,_⟩|⟨rfl,_⟩
  · linarith [abs_nonneg (s-c),le_abs_self (t-0)]
  linarith [abs_nonneg (s-c),neg_le_abs (t-O.length e)]

theorem segment (O : Host Y E) (e : E) (s t : ℝ) :
    dist (O.atPos e s) (O.atPos e t) ≤ |s-t| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
    lipschitzWith_iff_dist_le_mul.mp (O.lip e) s t

theorem near_mark (he : e ∉ S) (hx : F.send x = O.atPos e s) (hh : |s-T.time e| ≤ 5) :
    gd G x (T.mark e) ≤ D := by
  apply T.inverse
  rw [hx,← (T.seam e he).2.2]
  exact (segment _ _ _ _).trans hh

theorem fill (hf : e ∉ S) (ht : t ∈ Set.Icc 0 (O.length e)) :
    ∃ y, dist (F.send y) (O.atPos e t) ≤ 2 ∧
      (t ≤ T.time e → T.tag y = T.sectors.tag (H.src e) ∨ gd G y (T.mark e) ≤ D) ∧
      (T.time e ≤ t → T.tag y = T.sectors.tag (H.dst e) ∨ gd G y (T.mark e) ≤ D) := by
  obtain ⟨y,s,hs,hh,hd⟩ := T.sample e ht
  refine ⟨y,by rw [hh]; exact (segment _ _ _ _).trans hd,?_,?_⟩
  · intro h
    rcases lt_or_ge s (T.time e) with ht'|ht'
    · exact (T.orientation e hf _ _ hs hh).1 ht'
    exact .inr (T.near_mark hf hh (abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hd).2]⟩))
  intro h
  rcases lt_or_ge (T.time e) s with ht'|ht'
  · exact (T.orientation e hf _ _ hs hh).2 ht'
  exact .inr (T.near_mark hf hh (abs_le.mpr ⟨by linarith [(abs_le.mp hd).1],by linarith⟩))

end Terrain
end Diagram
end KiwiLean.R412.Routing
