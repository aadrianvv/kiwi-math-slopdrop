import KiwiLean.R404.Dec26HoneycombRoomFrontier
import KiwiLean.R404.Dec25CorridorCanonicalDomain

/-! No small symmetric Hausdorff enclosure can hide one of the two forced
dual vertices. This uses precisely the open-interior site condition on the
competing finite region; the raw closed rectangle need not be contained in it.
The chosen side lies in a genuine horizontal triangular-lattice row. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.HexRadius
open Real Set Metric Cutoff.Moment.Seam

theorem every_enclosure_exposes_tip {l h b t:ℤ}(wide:l+4≤h)(height:b+2≤t)
    (V:Set Site)(fin:V.Finite)
    (encl:∀ i : Site, l < i.1 → i.1 < h → b < i.2 → i.2 < t → i ∈ V):
    ∃z∈domainDual V 1,∀w∈frontier (roomInterior l h b t),
      1/Real.sqrt 3≤dist (physical z) (physical w):=by
  let i:Site:=(l+2,b)
  have inside:i+(0,1)∈V:=by
    apply encl
    · change l < l+2+0; omega
    · change l+2+0 < h; omega
    · change b < b+1; omega
    · change b+1 < t; omega
  obtain ⟨j,hj,least⟩:=Set.exists_min_image V Prod.snd fin ⟨i+(0,1),inside⟩
  by_cases low:j.2≤b
  · have out:j+(0,-1)∉V:=by
      intro hx
      have hh:=least (j+(0,-1)) hx
      change j.2≤j.2+(-1) at hh
      omega
    obtain ⟨hz,hw⟩:=tip_on_dual_edge j (s:=-1) (Or.inr rfl)
    have step:adjacent j (j+(0,-1)):=by
      apply Or.inr;apply Or.inl
      constructor
      · change j.1+0=j.1;omega
      · change |j.2+(-1)-j.2|=1
        rw [show j.2+(-1)-j.2=(-1) by omega]
        decide
    refine ⟨tip j (-1),⟨j,j+(0,-1),hj,out,step,by simpa using hz,by simpa using hw⟩,?_⟩
    exact fun _ bw=>lowest_tip_far (by omega) (by omega) j low bw
  · have out:i∉V:=by
      intro hx
      have hh:=least i hx
      change j.2≤b at hh
      exact low hh
    obtain ⟨hz,hw⟩:=tip_on_dual_edge i (s:=1) (Or.inl rfl)
    have step:adjacent (i+(0,1)) i:=by
      apply Or.inr;apply Or.inl
      constructor
      · change i.1=i.1+0;omega
      · change |i.2-(i.2+1)|=1
        rw [show i.2-(i.2+1)=(-1) by omega]
        decide
    refine ⟨tip i 1,⟨i+(0,1),i,inside,out,step,by simpa using hw,by simpa using hz⟩,?_⟩
    exact fun _ bw=>middle_tip_far wide height bw

#print axioms every_enclosure_exposes_tip
end KiwiLean.R404.Triangular.GPSPlane.HexRadius
end
