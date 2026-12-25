import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R404.TriangularReservoirAtoms

/-! Each paint cell clipped to a square window is actually connected
when nonempty. If the cell is not the distinguished marked cell, its
distance from the distinguished center keeps it out of that inner hole.
These are exactly the geometric hypotheses for wiring whole cells. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set
open scoped Classical

private theorem walk_up_axis (f:ℤ→Site)(edge:∀ z,adjacent (f z) (f (z+1)))
    (U:Set Site)(a:ℤ)(n:ℕ)(inside:∀t:ℤ,a≤t→t≤a+n→f t∈U):
    Walk U (f a) (f (a+n)):=by
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero] using Walk.refl (inside a le_rfl (by omega))
  | succ n ih =>
    have step:=ih (fun t l h=>inside t l (by omega))
    have cap:f ((a+n)+1)∈U:=inside _ (by omega) (by omega)
    have last:=step.tail (edge (a+n)) cap
    convert last using 1; push_cast; ring_nf

theorem walk_between_axis (f:ℤ→Site)(edge:∀z,adjacent (f z) (f (z+1)))(U:Set Site)(a b:ℤ)
    (inside:∀t:ℤ,min a b≤t→t≤max a b→f t∈U):Walk U (f a) (f b):=by
  rcases le_total a b with le|le
  · have eq:a+((b-a).toNat:ℤ)=b:=by omega
    rw [←eq]
    apply walk_up_axis f edge U a
    intro t l h
    exact inside t (by omega) (by omega)
  · have eq:b+((a-b).toNat:ℤ)=a:=by omega
    apply Walk.symm
    rw [←eq]
    apply walk_up_axis f edge U b
    intro t l h
    exact inside t (by omega) (by omega)

def coordBetween (x z y:Site): Prop :=
  min x.1 y.1≤z.1 ∧ z.1≤max x.1 y.1 ∧ min x.2 y.2≤z.2 ∧ z.2≤max x.2 y.2

theorem walk_in_coordinate_interval (U:Set Site)(x y:Site)
    (inside:∀z,coordBetween x z y→z∈U):Walk U x y:=by
  obtain ⟨a,b⟩:=x
  obtain ⟨c,d⟩:=y
  have h:=walk_between_axis (fun t=>(t,b)) (fun t=>Or.inl ⟨by change |t+1-t|=1; simp,rfl⟩)
    U a c (fun t l h=> inside (t,b) ⟨l,h,min_le_left _ _,le_max_left _ _⟩)
  have v:=walk_between_axis (fun t=>(c,t)) (fun t=>Or.inr (Or.inl ⟨rfl,by change |t+1-t|=1; simp⟩))
    U b d (fun t l h=>inside (c,t) ⟨min_le_right _ _,le_max_right _ _,l,h⟩)
  exact h.trans v

theorem box_contains_between (c:Site)(r:ℕ){x y z:Site}
    (hx:x∈boxAround c r)(hy:y∈boxAround c r)(h:coordBetween x z y):z∈boxAround c r:=by
  change max (x.1-c.1).natAbs (x.2-c.2).natAbs≤r at hx
  change max (y.1-c.1).natAbs (y.2-c.2).natAbs≤r at hy
  change max (z.1-c.1).natAbs (z.2-c.2).natAbs≤r
  obtain ⟨l₁,u₁,l₂,u₂⟩:=h
  omega

theorem clipped_paint_connected {c i:Site}{r t:ℕ}{x y:Site}
    (l:x∈boxAround c t ∩ boxAround i r)(q:y∈boxAround c t ∩ boxAround i r):
    Walk (boxAround c t ∩ boxAround i r) x y:=
  walk_in_coordinate_interval _ _ _ (fun _ m=>
    ⟨box_contains_between _ _ l.1 q.1 m,box_contains_between _ _ l.2 q.2 m⟩)

theorem punctured_paint_connected {c i:Site}{r t s:ℕ}{x y:Site}
    (sep:r+s<latticeDist c i)
    (l:x∈(boxAround c t \ boxAround c s) ∩ boxAround i r)
    (q:y∈(boxAround c t \ boxAround c s) ∩ boxAround i r):
    Walk ((boxAround c t \ boxAround c s) ∩ boxAround i r) x y:=by
  have w:=clipped_paint_connected (c:=c) (i:=i) (r:=r) (t:=t) ⟨l.1.1,l.2⟩ ⟨q.1.1,q.2⟩
  apply w.mono
  rintro z ⟨inT,inR⟩
  refine ⟨⟨inT,?_⟩,inR⟩
  intro inS
  have H:=latticeDist_triangle c z i
  rw [latticeDist_comm z i] at H
  exact sep.not_ge (H.trans ((Nat.add_le_add (show latticeDist c z≤s from inS)
      (show latticeDist i z≤r from inR)).trans_eq (Nat.add_comm ..)))

#print axioms clipped_paint_connected
#print axioms punctured_paint_connected
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
