import KiwiLean.R404.SquareWires
import KiwiLean.R404.GateRim

/-! # Four disjoint inward wires from arbitrary distinct contacts

Only contacts in fixed corner neighborhoods are excluded. Contacts
on the same side may be adjacent. Four radial tracks from the outer
contacts reach four consecutive rims. One entire rim and one track
on either side of it survive every cut by at most three sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch.Square
open Set Wire Nolin Nolin.Gates
variable {R : ℕ}

namespace Face

def anchor (a : Face R 1) := a.atPt (R-1) a.y
def strip (a : Face R 1) : Set Site :=
  {z | ∃ l : ℤ, (R:ℤ)-4 ≤ l ∧ l ≤ (R:ℤ)-1 ∧ a.atPt l a.y = z}

theorem anchor_adj (a : Face R 1) : adjacent a.anchor a.center :=
  adjacent_orientSite (x:=(R-1,a.y)) (y:=(R,a.y)) (Or.inl ⟨by simp,rfl⟩) _ _

theorem strip_disjoint {a b : Face R 1} (ne : a.center ≠ b.center) :
    Disjoint a.strip b.strip := by
  apply Set.disjoint_left.mpr
  rintro z ⟨l,hl,lu,rfl⟩ ⟨m,hm,mu,eq⟩
  have ha := a.margin
  have hb := b.margin
  apply ne
  obtain ⟨s,t,y,_⟩ := a
  obtain ⟨v,w,z,_⟩ := b
  simp only [center,atPt] at *
  cases s <;> cases t <;> cases v <;> cases w <;> simp [orientSite] at * <;> omega

theorem strip_walk (a : Face R 1) (m : ℕ) (lo : R ≤ m+4) (hi : m+1 ≤ R) :
    Walk a.strip (a.atPt m a.y) a.anchor := by
  have path := walk_integer_row (T:={a.y}) (b:=a.y) (l:=m) (u:=R-1) (a:=m)
    (c:=R-1) rfl (by constructor <;> omega) (by constructor <;> omega)
  apply path.orient_of_mapsTo a.swap a.turn
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change y = a.y at hy
  subst y
  exact ⟨x,by obtain ⟨_,_⟩ := hx;omega,hx.2,rfl⟩

end Face

private theorem rim_path {m : ℕ} (mp : 2 ≤ m) {x y : Site} (hx : latticeDist 0 x = m)
    (hy : latticeDist 0 y = m) : Walk {z | latticeDist 0 z = m} x y := by
  rcases le_total (rimKey m x) (rimKey m y) with l | l
  · exact (rim_walk mp hx hy l).mono fun _ h => h.1
  exact (rim_walk mp hy hx l).symm.mono fun _ h => h.1

private theorem side_lattice (i : Fin 6) (m : ℕ) : latticeDist 0 (side i m 0) = m := by
  fin_cases i <;> simp [side,latticeDist,siteRadius]

private theorem fit (z : Site) : latticeDist 0 z ≤ hexRad z := by
  rw [latticeDist,sub_zero]
  exact le_max_left _ _

abbrev fourSix : 4 ≤ 6 := by decide

theorem tiny_uncut (a : Fin 4 → Face R 1) (inj : Function.Injective (fun i => (a i).center))
    (Z : Finset Site) (small : Z.card < 4) :
    ∃ i j, Walk (inner fourSix (R+1) \ (Z : Set Site)) (entry fourSix i) (a j).anchor := by
  have size := (a 0).margin
  obtain ⟨k,clear⟩ := uncut Z small (fun k => {z | latticeDist 0 z = R-(k.val+1)}) (by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q h g
    change latticeDist 0 q = R-(i.val+1) at h
    change latticeDist 0 q = R-(j.val+1) at g
    exact ne (Fin.ext (by omega)))
  let m := R-(k.val+1)
  have mp : 2 ≤ m := by unfold m;omega
  have lo : R ≤ m+4 := by unfold m;omega
  have hi : m+1 ≤ R := by unfold m;omega
  obtain ⟨i,left⟩ := uncut Z small (fun i => Wire.spoke m (Fin.castLE fourSix i))
    (fun _ _ ne => spoke_disjoint m (fun e => ne (Fin.ext (congrArg (@Fin.val 6) e))))
  obtain ⟨j,right⟩ := uncut Z small (fun j => (a j).strip)
    (fun _ _ ne => Face.strip_disjoint (inj.ne ne))
  let V := inner fourSix (R+1) \ (Z : Set Site)
  have sc : Wire.spoke m (Fin.castLE fourSix i) ⊆ V := by
    intro p h
    refine ⟨?_,left p h⟩
    obtain ⟨t,ht,le,rfl⟩ := h
    have e := side_rad (Fin.castLE fourSix i) (Nat.zero_le t)
    refine ⟨by omega,(fit _).trans (by omega),fun he => ⟨i,?_⟩⟩
    rw [show t = 1 by omega,corner]
    rfl
  have rc : {z | latticeDist 0 z = m} ⊆ V := by
    intro p h
    have e : latticeDist 0 p = m := h
    have := fit p
    exact ⟨inside fourSix (by omega) (by omega),clear p h⟩
  have margin := (a j).margin
  have strip : (a j).strip ⊆ V := by
    intro p h
    refine ⟨?_,right p h⟩
    obtain ⟨l,hl,lu,rfl⟩ := h
    apply inside fourSix
    · rw [Face.hex];omega
    rw [Face.rad];omega
  have endpt : latticeDist 0 ((a j).atPt m (a j).y) = m := by rw [Face.rad];omega
  have link := rim_path mp (side_lattice (Fin.castLE fourSix i) m) endpt
  exact ⟨i,j,((walk_spoke (by omega) _).mono sc).trans
    ((link.mono rc).trans (((a j).strip_walk m lo hi).mono strip))⟩

theorem pins (x : Fin 4 → Site) (inj : Function.Injective x)
    (rad : ∀ i, latticeDist 0 (x i) = R)
    (margin : ∀ i, min (x i).1.natAbs (x i).2.natAbs + 100 < R) :
    ∃ (σ : Equiv.Perm (Fin 4)) (V : Fin 4 → Set Site) (a : Fin 4 → Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ boxAround 0 (R-1) \ {0}) ∧
      (∀ i, Walk (V i) (entry fourSix i) (a i)) ∧ ∀ i, adjacent (a i) (x (σ i)) := by
  choose b eq using fun i => Face.represent (h:=1) (rad i) (by simpa using margin i)
  have gaps : Function.Injective (fun i => (b i).center) := by simpa only [eq] using inj
  have fin : (inner fourSix (R+1)).Finite :=
    (finite_boxAround 0 (R+1-2)).subset fun _ h => h.2.1
  obtain ⟨V,l,c,dis,sub,path⟩ := read_tracks (entry fourSix) (fun i => (b i).anchor)
    (tracks_of_uncut _ _ fin (tiny_uncut b gaps))
  refine ⟨l.symm.trans c,fun i => V (l.symm i),fun i => (b (c (l.symm i))).anchor,
    fun _ _ h => dis (l.symm.injective.ne h),?_,?_,?_⟩
  · intro i z hz
    obtain ⟨p,h,_⟩ := sub _ hz
    refine ⟨show latticeDist 0 z ≤ R-1 by omega,?_⟩
    rintro (e : z ∈ ({0} : Set Site))
    simp [mem_singleton_iff.mp e,hexRad] at p
  · intro i
    simpa only [Equiv.apply_symm_apply] using path (l.symm i)
  intro i
  rw [← eq,Equiv.trans_apply]
  exact Face.anchor_adj _

#print axioms pins
end KiwiLean.R404.Triangular.Switch.Square
