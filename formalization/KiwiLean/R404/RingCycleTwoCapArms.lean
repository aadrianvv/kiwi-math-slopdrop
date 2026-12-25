import KiwiLean.R404.RingCycleChartIndex
import KiwiLean.R404.TriangularSingleEdgeContact
/-! # A jagged-wall separator supplies two genuinely disjoint opposite-colour paths
One starts at the *exact* near site; the second starts at a neighbor. The
first and second path can be clipped at different, arbitrary nested caps.
Only sites zon their actual caps must have the prescribed original color. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Function
open scoped Classical
def wallLedge (V K:Set Site):Set Site:={x|x∈K ∧ ∃v∈V,v∉K ∧ adjacent x v}
theorem closed_cycle_cap_arms (C:LatticeCycle) {V H G:Set Site} {ω:Config} {z y:Site}
  (inV:C.vertices⊆V) (zc:z∈C.vertices) (yc:y∈C.vertices) (zon:z∈G) (off:y∉H)
  (inc:G⊆H) (nb:∀x∈C.vertices,adjacent x z→x∈G) (closed:∀x∈C.vertices,x∈H→ω x=false):
  ∃ (U W:Set Site) (b u v:Site), Disjoint U W ∧ U⊆{x|ω x=false}∩V ∧ W⊆{x|ω x=false}∩V ∧
    adjacent b z ∧ u∈wallLedge V H ∧ v∈wallLedge V G ∧ Walk U z u ∧ Walk W b v:=by
  obtain ⟨k,hk,hz⟩:=(C.wallCv_range z).mp zc
  obtain ⟨j,hj,hy⟩:=(C.wallCv_range y).mp yc
  let n:=C.order+1
  have neq:k≠j:=by
    intro eq
    exact off ((hz.symm.trans ((congrArg C.wallCv eq).trans hy)) ▸ inc zon)
  obtain ⟨l,lo,hi,far⟩:∃l,k<l ∧ l<k+n ∧ C.wallCv l=y:=by
    by_cases h:k<j
    · exact ⟨j,h,by dsimp only [n];omega,hy⟩
    exact ⟨j+n,by dsimp only [n];omega,by omega,(C.wallCv_period j).trans hy⟩
  let I:=Icc k l
  let J:=Icc l (k+n-1)
  let b:=C.wallCv (k+n-1)
  have last:adjacent b z:=by
    have ed:=C.wallCv_adjacent (k+n-1)
    rw [show k+n-1+1=k+n by dsimp only [n];omega,C.wallCv_period,hz] at ed
    exact ed
  have bg:b∈G:=nb _ (C.wallCv_mem _) last
  have by₀:Walk (C.wallCv '' J) b y:=by
    simpa only [b,J,far] using (C.wallCv_walk_interval (show l≤k+n-1 by omega)).symm
  have zy:Walk (C.wallCv '' I) z y:=by
    simpa only [I,hz,far] using C.wallCv_walk_interval lo.le
  have trim {a:Set Site} {K:Set Site} {i:Site} (w:Walk a i y) (si:a⊆C.vertices) (atI:i∈K) (out:y∉K):
      ∃u∈wallLedge V K,Walk (a∩K) i u:=by
    rcases w.stay_or_first_exit atI with stay|⟨u,v,track,step,vin,vout⟩
    · exact (out (Walk.target_mem stay).2).elim
    exact ⟨u,⟨(Walk.target_mem track).2,v,inV (si vin),vout,step⟩,track⟩
  have ci(S:Set ℕ):C.wallCv '' S⊆C.vertices:=by rintro _ ⟨i,_,rfl⟩;exact C.wallCv_mem i
  obtain ⟨u,ue,uw⟩:=trim zy (ci I) (inc zon) off
  obtain ⟨v,ve,vw⟩:=trim by₀ (ci J) bg (fun h=>off (inc h))
  refine ⟨(C.wallCv '' I)∩H,(C.wallCv '' J)∩G,b,u,v,?_,?_,?_,last,ue,ve,uw,vw⟩
  · apply disjoint_left.mpr
    rintro a ⟨⟨i,h1,ea⟩,ka⟩ ⟨⟨j,h2,eb⟩,_⟩
    have ij:=LatticeCycle.wallCv_eq_of_same_period (k:=k) h1.1 (h1.2.trans_lt hi)
      (lo.le.trans h2.1) (h2.2.trans_lt (by dsimp only [n];omega)) (ea.trans eb.symm)
    have il:i=l:=le_antisymm h1.2 (ij ▸ h2.1)
    exact off ((ea.symm.trans ((congrArg C.wallCv il).trans far)) ▸ ka)
  · intro a h; exact ⟨closed a (ci I h.1) h.2,inV (ci I h.1)⟩
  intro a h; exact ⟨closed a (ci J h.1) (inc h.2),inV (ci J h.1)⟩
#print axioms closed_cycle_cap_arms
end KiwiLean.R404.Triangular
