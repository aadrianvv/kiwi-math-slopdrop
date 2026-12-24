import KiwiLean.R404.Dec23TwoWiredWalls
/-! Place the bulk and wall shells on the actual axial square board.
Away from both radial walls every original cell and endpoint condition
follows by the lattice triangle inequality. On the inner wall the only
remaining local obstruction is the closest one of its four real corners. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal RectPivotal GPSLocal
open scoped Classical

def poleGap (c u:ℤ) (r:ℕ):ℕ:=min (u-(c+(r:ℤ))).natAbs (u-(c-(r:ℤ))).natAbs
def cornerGap (c x:Site) (r:ℕ):ℕ:=max (poleGap c.1 x.1 r) (poleGap c.2 x.2 r)

theorem poleGap_eq_modulus (c u:ℤ) (r:ℕ):poleGap c u r=(((u-c).natAbs:ℤ)-(r:ℤ)).natAbs:=by
  apply Int.ofNat_inj.mp
  simp only [poleGap,Nat.cast_min,Int.natCast_natAbs,abs_eq_max_neg]
  omega

theorem poleGap_away (c u z:ℤ) (r:ℕ) (on:(z-c).natAbs=r):poleGap c u r≤(z-u).natAbs:=by
  have wr:|z-c|=(r:ℤ):=by rw [←Int.natCast_natAbs,on]
  by_cases side:c≤z
  · rw [abs_of_nonneg (sub_nonneg.mpr side)] at wr
    have pos:z=c+(r:ℤ):=by omega
    have flip:(z-u).natAbs=(u-z).natAbs:=by rw [←Int.natAbs_neg (z-u),neg_sub]
    rw [flip,pos]
    exact min_le_left _ _
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge side))] at wr
    have neg:z=c-(r:ℤ):=by omega
    have flip:(z-u).natAbs=(u-z).natAbs:=by rw [←Int.natAbs_neg (z-u),neg_sub]
    rw [flip,neg]
    exact min_le_right _ _

theorem cornerGap_away {c x z:Site}{r:ℕ}(corner:z∈wallCorners c r):cornerGap c x r≤latticeDist x z:=by
  exact max_le_max (poleGap_away _ _ _ r corner.1) (poleGap_away _ _ _ r corner.2)

theorem cornerGap_at_most_inner_radius {c x:Site}{r:ℕ}(near:latticeDist c x≤2*r):cornerGap c x r≤r:=by
  change max (x.1-c.1).natAbs (x.2-c.2).natAbs≤2*r at near
  unfold cornerGap
  rw [poleGap_eq_modulus,poleGap_eq_modulus]
  have axis(v:ℕ) (h:v≤2*r):((v:ℤ)-(r:ℤ)).natAbs≤r:=by
    have bound:|(v:ℤ)-(r:ℤ)|≤(r:ℤ):=abs_le.mpr ⟨by omega,by omega⟩
    rw [←Int.natCast_natAbs] at bound
    exact_mod_cast bound
  exact max_le (axis _ ((le_max_left _ _).trans near)) (axis _ ((le_max_right _ _).trans near))

theorem radial_depth_is_coordinate {c x:Site}{r:ℕ}(inside:r≤latticeDist c x):
    latticeDist c x-r=poleGap c.1 x.1 r ∨ latticeDist c x-r=poleGap c.2 x.2 r:=by
  let a:=(x.1-c.1).natAbs
  let b:=(x.2-c.2).natAbs
  change r≤max a b at inside
  change max a b-r=_ ∨ max a b-r=_
  rw [poleGap_eq_modulus,poleGap_eq_modulus]
  have eq(v:ℕ) (h:r≤v):v-r=((v:ℤ)-(r:ℤ)).natAbs:=by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
    omega
  rcases le_total b a with ba|ab
  · rw [max_eq_left ba] at inside ⊢
    exact Or.inl (eq a inside)
  · rw [max_eq_right ab] at inside ⊢
    exact Or.inr (eq b inside)

/-- True for sites on either side of the square. -/
theorem symmetric_depth_is_coordinate (c x:Site) (r:ℕ):
    (((latticeDist c x:ℕ):ℤ)-(r:ℤ)).natAbs=poleGap c.1 x.1 r ∨
    (((latticeDist c x:ℕ):ℤ)-(r:ℤ)).natAbs=poleGap c.2 x.2 r:=by
  change (((max (x.1-c.1).natAbs (x.2-c.2).natAbs:ℕ):ℤ)-(r:ℤ)).natAbs=_ ∨ (((max (x.1-c.1).natAbs (x.2-c.2).natAbs:ℕ):ℤ)-(r:ℤ)).natAbs=_
  rw [poleGap_eq_modulus,poleGap_eq_modulus]
  rcases le_total (x.1-c.1).natAbs (x.2-c.2).natAbs with h|h
  · exact Or.inr (by rw [max_eq_right h])
  · exact Or.inl (by rw [max_eq_left h])

theorem bulk_site_placement {c x:Site}{r T n:ℕ}(left:r+n<latticeDist c x) (right:latticeDist c x+n<T):
    boxAround x n⊆boxAround c T∩(boxAround c (r-1))ᶜ ∧
    Disjoint (boxAround x n) (boxAround c r∪{z|latticeDist c z=T}):=by
  have bounds(y:Site) (inX:y∈boxAround x n):r<latticeDist c y ∧ latticeDist c y<T:=by
    have a:=latticeDist_triangle c y x
    rw [latticeDist_comm y x] at a
    have b:=latticeDist_triangle c x y
    have k:latticeDist x y≤n:=inX
    omega
  refine ⟨?_,?_⟩
  · intro z inz
    have b:=bounds z inz
    exact ⟨b.2.le,fun h=>by have hz:latticeDist c z≤r-1:=h;omega⟩
  · apply disjoint_left.mpr
    intro z inz wall
    have b:=bounds z inz
    exact wall.elim (fun h=>b.1.not_ge h) (fun h=>b.2.ne h)

theorem outer_site_placement {c x:Site}{r n:ℕ}(left:r+n<latticeDist c x):
    Disjoint (boxAround x n) (innerPort c r) ∧ Disjoint (boxAround x n) (boxAround c r):=by
  have off:Disjoint (boxAround x n) (boxAround c r):=by
    apply disjoint_left.mpr
    intro z hz close
    have dist:=latticeDist_triangle c z x
    rw [latticeDist_comm z x] at dist
    have zx:latticeDist x z≤n:=hz
    have cc:latticeDist c z≤r:=close
    omega
  exact ⟨off.mono_right (port_in_box _ _),off⟩

theorem inner_site_placement {c x:Site}{r T n:ℕ}(away:n<latticeDist c x)
    (corners:n<cornerGap c x r) (out:latticeDist c x+n<T):
    Disjoint (boxAround x n) (innerPort c r) ∧ Disjoint (boxAround x n) {z|latticeDist c z=T}:=by
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro z hz port
    rcases port with origin|corner
    · subst z;rw [latticeDist_comm] at away
      exact away.not_ge hz
    · exact corners.not_ge ((cornerGap_away corner).trans hz)
  · intro z hz wall
    have h:=latticeDist_triangle c x z
    have dd:latticeDist x z≤n:=hz
    have endz:latticeDist c z=T:=wall
    omega

#print axioms cornerGap_at_most_inner_radius
#print axioms radial_depth_is_coordinate
#print axioms bulk_site_placement
#print axioms inner_site_placement
end KiwiLean.R404.Triangular.ArmMenger