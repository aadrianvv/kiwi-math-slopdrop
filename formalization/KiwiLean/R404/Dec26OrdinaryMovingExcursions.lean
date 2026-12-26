import KiwiLean.R404.Dec26OrdinaryLoopTraversals
import Mathlib.Combinatorics.Pigeonhole

/-! Scale-by-scale oscillation bounds for entire true loops, without fixing
the annular center, the contour, or its phase before observing the field.
A large number of disjoint chronological excursions in a given window
forces many passages of a single member of a deterministic spatial net. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

def movingTrips (n:ℕ)(V:Set Site)(s:ℕ):Set Config:=
  {w|∃ (p start:ℤ)(a:ℤ→Step)(u:Fin n→ClockVisit),IsCycle p w a ∧
       (∀ i,start≤(u i).lo ∧ (u i).hi<start+p) ∧
       (∀ i j,i≠j→Disjoint (Set.Icc (u i).lo (u i).hi) (Set.Icc (u j).lo (u j).hi)) ∧
       (∀i,rightSite (a ((u i).clock 0))∈V) ∧
       (∀i,s<latticeDist (rightSite (a ((u i).clock 0))) (rightSite (a ((u i).clock (u i).len))))}

theorem movingTrips_net {n k r b:ℕ}{V:Set Site} (S:Finset Site)
    (net:∀z∈V,∃c∈S,z∈boxAround c r)(many:S.card*k<n):
    movingTrips n V (b+r) ⊆ ⋃c∈S,oneLoopTrips k c r b:=by
  rintro ω ⟨p,start,a,u,cyc,ranges,dis,near,far⟩
  let z(i:Fin n):=rightSite (a ((u i).clock 0))
  choose f mem close using fun i=>net (z i) (near i)
  have size:S.card*k < (Finset.univ:Finset (Fin n)).card:=by simpa using many
  obtain ⟨v,hv,m⟩:=Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (s:=Finset.univ) (t:=S) (fun i _=>mem i) size
  let T:=Finset.univ.filter (fun i=>f i=v)
  obtain ⟨pick:Fin k ↪ ↥T⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin k) (β:=T)
    (by rw [Fintype.card_fin,Fintype.card_coe];exact m.le)
  let sel(i:Fin k):Fin n:=(pick i).val
  have maps(i:Fin k):f (sel i)=v:=(Finset.mem_filter.mp (pick i).property).2
  have same:Function.Injective sel:=fun _ _ h=>pick.injective (Subtype.ext h)
  apply mem_iUnion₂.mpr
  refine ⟨v,hv,p,start,a,u ∘ sel,cyc,fun i=>ranges _,fun i j ne=>dis _ _ (same.ne ne),?_,?_⟩
  · intro i
    exact (maps i) ▸ close (sel i)
  · intro i
    let finish:=rightSite (a ((u (sel i)).clock (u (sel i)).len))
    have trip:b+r<latticeDist (z (sel i)) finish:=far _
    have rad:latticeDist v (z (sel i))≤r := (maps i) ▸ close (sel i)
    have bound:=latticeDist_triangle (z (sel i)) v finish
    rw [latticeDist_comm (z (sel i)) v] at bound
    change ¬latticeDist v finish≤b
    omega

theorem fixed_net_oscillation_power :
    ∃ ξ K:ℝ,0<ξ ∧ 0<K ∧ ∀ (V:Set Site)(S:Finset Site)(r b k n:ℕ),(20 ≤ r) → (r ≤ b) →
      (∀z∈V,∃c∈S,z∈boxAround c r)→S.card*(6*k)<n→
      (siteLaw critical).real (movingTrips n V (b+r))≤
        (S.card:ℝ)*(K*((r:ℝ)/(b:ℝ))^ξ)^k:=by
  obtain ⟨ξ,K,xp,kp,H⟩:=one_loop_multiple_passage_power
  refine ⟨ξ,K,xp,kp,?_⟩
  intro V S r b k n hr rb net large
  calc _ ≤ (siteLaw critical).real (⋃c∈S,oneLoopTrips (6*k) c r b) :=
           measureReal_mono (movingTrips_net S net large) (measure_ne_top _ _)
       _ ≤ ∑c∈S,(siteLaw critical).real (oneLoopTrips (6*k) c r b) := measureReal_biUnion_finset_le _ _
       _ ≤ ∑_c∈S,(K*((r:ℝ)/(b:ℝ))^ξ)^k := Finset.sum_le_sum (fun c _=>H c r b k hr rb)
       _ = _ := by simp

#print axioms fixed_net_oscillation_power
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end


