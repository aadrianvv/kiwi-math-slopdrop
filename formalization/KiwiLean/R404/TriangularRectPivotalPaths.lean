import KiwiLean.R398.HexSquare
import KiwiLean.R404.TriangularPivotalFlanks

/-! # Exact rectangular Hex and the crossing pivotal paths

Pad the shorter side into a square with the color that forbids
the transverse crossing from using the padding. Crop the other
crossing at its first/last crossing of the original coordinate
slab. In a pivotal configuration, the white and black simple
paths in the two forced configurations both visit the pivot. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function SimpleGraph
open scoped Classical
noncomputable section

theorem hex_rectangle_crossing_dichotomy (w h : ℕ) (hw : 0<w) (hh : 0<h) (ω : Config) :
    ω∈horizontalRect 0 0 w h ∨ R398.flipColors ω∈verticalRect 0 0 w h := by
  by_cases le : w≤h
  · let ν : Config := fun x => if (w:ℤ)<x.1 then true else ω x
    rcases hex_square_crossing_dichotomy h hh ν with H|V
    · obtain ⟨l,r,hl,hr,p⟩ := H
      obtain ⟨a,b,ha,hb,P⟩ := p.crosses_coordinate_slab
        (by exact_mod_cast hw : (0:ℤ)<(w:ℤ)) hl.le (by rw [hr]; omega)
      refine Or.inl ⟨a,b,ha,by simpa only [zero_add] using hb,P.mono ?_⟩
      intro z hz
      have wp : ¬(w:ℤ)<z.1 := not_lt_of_ge hz.2.2
      have H : ν z=true := hz.1.1
      have op : ω z=true := by simpa only [ν,ite_eq_right wp] using H
      exact ⟨op,⟨⟨hz.2.1,by simpa only [zero_add] using hz.2.2⟩,hz.1.2.2⟩⟩
    · obtain ⟨b,t,hb,ht,p⟩ := V
      refine Or.inr ⟨b,t,hb,ht,p.mono ?_⟩
      intro z hz
      have bit : (!ν z)=true := hz.1
      have wp : z.1≤(w:ℤ) := by
        by_contra! h
        simp only [ν,ite_eq_left h,Bool.not_true] at bit
        contradiction
      exact ⟨by simpa only [openSites,mem_ofPred_eq,R398.flipColors,ν,ite_eq_right (not_lt_of_ge wp)] using bit,
        ⟨⟨hz.2.1.1,by simpa only [zero_add] using wp⟩,hz.2.2⟩⟩
  · let ν : Config := fun x => if (h:ℤ)<x.2 then false else ω x
    rcases hex_square_crossing_dichotomy w hw ν with H|V
    · obtain ⟨l,r,hl,hr,p⟩ := H
      refine Or.inl ⟨l,r,hl,hr,p.mono ?_⟩
      intro z hz
      have op : ν z=true := hz.1
      have hp : z.2≤(h:ℤ) := by
        by_contra! bad
        simp only [ν,ite_eq_left bad] at op
        contradiction
      exact ⟨by simpa only [openSites,mem_ofPred_eq,ν,ite_eq_right (not_lt_of_ge hp)] using op,
        ⟨hz.2.1,⟨hz.2.2.1,by simpa only [zero_add] using hp⟩⟩⟩
    · obtain ⟨b,t,hb,ht,p⟩ := V
      obtain ⟨a,d,ha,hd,P⟩ := p.crosses_row_slab
        (by exact_mod_cast hh : (0:ℤ)<(h:ℤ)) hb.le (by rw [ht]; omega)
      refine Or.inr ⟨a,d,ha,by simpa only [zero_add] using hd,P.mono ?_⟩
      intro z hz
      have hp : ¬(h:ℤ)<z.2 := not_lt_of_ge hz.2.2
      have color : (!ν z)=true := hz.1.1
      exact ⟨by simpa only [openSites,mem_ofPred_eq,R398.flipColors,ν,ite_eq_right hp] using color,
        ⟨hz.1.2.1,⟨hz.2.1,by simpa only [zero_add] using hz.2.2⟩⟩⟩

namespace RectPivotal

def pivotalRect (w h : ℕ) (x : Site) (ω : Config) : Prop :=
  Function.update ω x true ∈ horizontalRect 0 0 w h ∧
  Function.update ω x false ∉ horizontalRect 0 0 w h

structure CrossingPaths (w h : ℕ) (x : Site) (ω : Config) where
  l : Site
  r : Site
  b : Site
  t : Site
  white : latticeWalkGraph.Walk l r
  black : latticeWalkGraph.Walk b t
  leftSide : l.1=0
  rightSide : r.1=(w:ℤ)
  bottomSide : b.2=0
  topSide : t.2=(h:ℤ)
  whiteSimple : white.IsPath
  blackSimple : black.IsPath
  whiteThrough : x∈white.support
  blackThrough : x∈black.support
  whiteTiles : ∀ q∈white.support, q ∈ axisRectangle 0 0 w h ∧ (q≠x → ω q=true)
  blackTiles : ∀ q∈black.support, q ∈ axisRectangle 0 0 w h ∧ (q≠x → ω q=false)

private theorem full_walk_on_support {a b : Site} (p : latticeWalkGraph.Walk a b) :
    Walk {z | z∈p.support} a b := by
  have P := (Pivotal.walk_interval p (Nat.zero_le p.length) le_rfl).mono
    (show p.getVert '' Icc 0 p.length ⊆ {z | z∈p.support} from
      fun _ ⟨k,_,eq⟩ => eq ▸ p.getVert_mem_support k)
  simpa only [p.getVert_zero,p.getVert_length] using P

theorem exists_crossingPaths {w h : ℕ} (hw : 0<w) (hh : 0<h) {x : Site} {ω : Config}
    (piv : pivotalRect w h x ω) : Nonempty (CrossingPaths w h x ω) := by
  obtain ⟨l,r,hl,hr,W⟩ := piv.1
  obtain ⟨b,t,hb,ht,B⟩ := (hex_rectangle_crossing_dichotomy w h hw hh
    (Function.update ω x false)).resolve_left piv.2
  obtain ⟨P,ps,hP⟩ := Pivotal.exists_simple_walk W
  obtain ⟨Q,qs,hQ⟩ := Pivotal.exists_simple_walk B
  have rectP : {z | z∈P.support}⊆axisRectangle 0 0 w h := fun _ h => (hP _ h).2
  have rectQ : {z | z∈Q.support}⊆axisRectangle 0 0 w h := fun _ h => (hQ _ h).2
  have hr' : r.1=(w:ℤ) := by simpa only [zero_add] using hr
  have ht' : t.2=(h:ℤ) := by simpa only [zero_add] using ht
  have white (z : Site) (hz : z∈P.support) (ne : z≠x) : ω z=true := by
    have H : (Function.update ω x true) z=true := (hP z hz).1
    rwa [Function.update_of_ne ne] at H
  have black (z : Site) (hz : z∈Q.support) (ne : z≠x) : ω z=false := by
    have H : (!(Function.update ω x false) z)=true := (hQ z hz).1
    rw [Function.update_of_ne ne] at H
    exact Bool.eq_false_of_not_eq_true (fun hi => by rw [hi] at H; contradiction)
  obtain ⟨y,Y,Z⟩ := perpendicular_walks_meet hw rectP rectQ hl hr hb ht
    (full_walk_on_support P) (full_walk_on_support Q)
  have hy : y=x := by
    by_contra e
    exact Bool.false_ne_true ((black y Z.target_mem e).symm.trans (white y Y.target_mem e))
  subst y
  exact ⟨⟨l,r,b,t,P,Q,hl,hr',hb,ht',ps,qs,Y.target_mem,Z.target_mem,
    fun z h => ⟨rectP h,white z h⟩,fun z h => ⟨rectQ h,black z h⟩⟩⟩

end RectPivotal

#print axioms hex_rectangle_crossing_dichotomy
#print axioms RectPivotal.exists_crossingPaths

end
end KiwiLean.R404.Triangular

