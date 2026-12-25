import KiwiLean.R404.RingSpanningGeometry
import KiwiLean.R404.TriangularCylinderBK
/-! # The multiplicity of true spanning components satisfies the ordinary Bernoulli BK bound -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical
theorem roomPortCross_reads (V E F:Set Site):ReadsColors V (roomPortCross V E F):=by
  intro ω ν eq
  have sub:openSites ω∩V=openSites ν∩V:=by
    ext x;by_cases hx:x∈V
    · simp [openSites,hx,eq hx]
    · simp [hx]
  simp only [roomPortCross,mem_ofPred_eq,sub]
theorem roomPortCross_increasing (V E F:Set Site):IncreasingColors (roomPortCross V E F):=by
  rintro ω ν ⟨x,xe,y,yf,p⟩ bigger
  refine ⟨x,xe,y,yf,p.mono ?_⟩
  intro a ha
  exact ⟨bigger a ha.1,ha.2⟩
theorem spanning_forces_cross {V E F X:Set Site} {ω:Config} {fin:V.Finite}
    (h:X∈spanningPieces V E F (openSites ω) fin):ColorForces X ω (roomPortCross V E F):=by
  obtain ⟨_,sub,conn,⟨x,xp,xe⟩,y,yp,yf⟩:=spanningPieces_spec h
  intro ν eq
  refine ⟨x,xe,y,yf,(conn x xp y yp).mono ?_⟩
  intro z hz
  exact ⟨show ν z=true by rw [eq hz];exact (sub hz).1,(sub hz).2⟩
theorem spanning_count_repeated (V E F:Set Site) (fin:V.Finite) (ω:Config) (n:ℕ)
    (many:n≤(spanningPieces V E F (openSites ω) fin).card):
    ω∈repeatedColorOccurrence (roomPortCross V E F) n:=by
  let T:=spanningPieces V E F (openSites ω) fin
  obtain ⟨pick:Fin n ↪ T⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin n) (β:=T) (by simpa [T] using many)
  exact ⟨fun i=>(pick i).val,fun i j ne=>spanningPieces_pairwise (pick i).2 (pick j).2
    (fun e=>ne (pick.injective (Subtype.ext e))),fun i=>spanning_forces_cross (pick i).2⟩
theorem spanning_count_BK (p:Icc (0:ℝ) 1) (V E F:Set Site) (fin:V.Finite) (n:ℕ):
    (siteLaw p).real {ω|n≤(spanningPieces V E F (openSites ω) fin).card}≤
      ((siteLaw p).real (roomPortCross V E F))^n :=
  (measureReal_mono (fun _ mem=>spanning_count_repeated V E F fin _ n mem)).trans
    (siteLaw_BK_repeated p fin (roomPortCross_reads ..) (roomPortCross_increasing ..) n)
#print axioms spanning_count_BK
end KiwiLean.R398.Arm.Transform.Stop.Peel

