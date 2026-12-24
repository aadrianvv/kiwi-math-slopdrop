import KiwiLean.R404.HexWires
import KiwiLean.R404.TriangularGridOrient
import KiwiLean.R404.TriangularContourBoxes

/-! A square with up to six well-separated contacts. A cut of size below the number of contacts
misses a whole contact neighbourhood. A clear row and column then reach
one of six complete hexagonal rings while staying away from the origin. -/

namespace KiwiLean.R404.Triangular.Switch.Square
open Set Wire

structure Face (R h : ℕ) where
  swap : Bool
  turn : Bool
  y : ℤ
  margin : y.natAbs + 100*h < R

namespace Face
variable {R h : ℕ} (a : Face R h)

def atPt (u v : ℤ) := orientSite a.swap a.turn (u,v)
def center := a.atPt R a.y
def pin := a.atPt (R-2) a.y

theorem represent {z : Site} (rad : latticeDist 0 z = R)
    (margin : min z.1.natAbs z.2.natAbs + 100*h < R) : ∃ a : Face R h, a.center = z := by
  obtain ⟨x,y⟩ := z
  simp only [latticeDist,sub_zero,siteRadius] at rad margin
  by_cases e : x = R
  · exact ⟨⟨false,false,y,by omega⟩,by simp [center,atPt,orientSite,e]⟩
  by_cases g : x = -(R:ℤ)
  · exact ⟨⟨false,true,-y,by omega⟩,by simp [center,atPt,orientSite,g]⟩
  by_cases f : y = R
  · exact ⟨⟨true,false,x,by omega⟩,by simp [center,atPt,orientSite,f]⟩
  exact ⟨⟨true,true,-x,by omega⟩,by simp [center,atPt,orientSite,show y = -(R:ℤ) by omega]⟩

theorem rad (u v : ℤ) : latticeDist 0 (a.atPt u v) = max u.natAbs v.natAbs := by
  rw [latticeDist,sub_zero,atPt,siteRadius_orientSite]
  rfl

theorem dist (u v x y : ℤ) :
    latticeDist (a.atPt u v) (a.atPt x y) = max (x-u).natAbs (y-v).natAbs := by
  rw [atPt,atPt,latticeDist_orientSite]
  rfl

theorem hex (u v : ℤ) : hexRad (a.atPt u v) = max (max u.natAbs v.natAbs) (u+v).natAbs := by
  unfold atPt
  cases a.swap <;> cases a.turn <;> simp [orientSite,hexRad] <;> omega

theorem near_pin : a.pin ∈ boxAround a.center 2 := by
  change latticeDist _ _ ≤ 2
  rw [center,pin,dist]
  omega

end Face

variable {N : ℕ} (hn : N ≤ 6)

def entry (i : Fin N) := Clock.neighbor (Fin.castLE hn i)

def inner (R : ℕ) : Set Site :=
  {q | 0 < hexRad q ∧ latticeDist 0 q ≤ R-2 ∧ (hexRad q = 1 → q ∈ Set.range (entry hn))}

theorem inside {R : ℕ} {q : Site} (p : 2 ≤ hexRad q) (e : latticeDist 0 q ≤ R-2) :
    q ∈ inner hn R := ⟨by omega,e,by omega⟩

theorem access {R h m : ℕ} (a : Face R h) (pos : 1 ≤ h) (lo : 12 ≤ m) (hi : m ≤ 17)
    (Z : Finset Site) (small : Z.card < N)
    (clear : ∀ q ∈ boxAround a.center 6, q ∉ Z) :
    ∃ q, hexRad q = m ∧ Walk (inner hn R \ (Z : Set Site)) q a.pin := by
  have margin := a.margin
  obtain ⟨i,row⟩ := uncut Z small (fun i =>
    {q | ∃ u, q = a.atPt u (a.y + i.val)}) (by
      intro i j ne
      apply Set.disjoint_left.mpr
      rintro q ⟨u,rfl⟩ ⟨v,e⟩
      have g := (orientSite_involutive a.swap a.turn).injective e
      exact ne (Fin.ext (by have := congrArg Prod.snd g; simp only at this; omega)))
  obtain ⟨j,col⟩ := uncut Z small (fun j =>
    {q | ∃ v, q = a.atPt (3 + j.val) v}) (by
      intro i j ne
      apply Set.disjoint_left.mpr
      rintro q ⟨u,rfl⟩ ⟨v,e⟩
      have g := (orientSite_involutive a.swap a.turn).injective e
      exact ne (Fin.ext (by have := congrArg Prod.fst g; simp only at this; omega)))
  let x : ℤ := 3 + j.val
  let y : ℤ := a.y + i.val
  have hx : 3 ≤ x ∧ x ≤ 8 := by unfold x; omega
  have hy : a.y ≤ y ∧ y ≤ a.y + 5 := by unfold y; omega
  have c := walk_integer_column (T := {x}) (a := x) (l := 2-(R:ℤ)) (u := R-2)
    (b := m-x) (d := y) rfl (by constructor <;> omega) (by constructor <;> omega)
  have r := walk_integer_row (T := {y}) (b := y) (l := x) (u := R-2) (a := x)
    (c := R-2) rfl (by constructor <;> omega) (by constructor <;> omega)
  have t := walk_integer_column (T := {(R:ℤ)-2}) (a := R-2) (l := a.y) (u := y)
    (b := y) (d := a.y) rfl (by constructor <;> omega) (by constructor <;> omega)
  refine ⟨a.atPt x (m-x),by rw [Face.hex]; omega,
    (c.orient_of_mapsTo a.swap a.turn ?_).trans
      ((r.orient_of_mapsTo a.swap a.turn ?_).trans (t.orient_of_mapsTo a.swap a.turn ?_))⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = x at hu
    change 2-(R:ℤ) ≤ v ∧ v ≤ R-2 at hv
    subst u
    change a.atPt x v ∈ _
    exact ⟨inside hn (by rw [Face.hex]; omega) (by rw [Face.rad]; omega),col _ ⟨v,rfl⟩⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change v = y at hv
    change x ≤ u ∧ u ≤ (R:ℤ)-2 at hu
    subst v
    change a.atPt u y ∈ _
    exact ⟨inside hn (by rw [Face.hex]; omega) (by rw [Face.rad]; omega),row _ ⟨u,rfl⟩⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = (R:ℤ)-2 at hu
    change a.y ≤ v ∧ v ≤ y at hv
    subst u
    change a.atPt (R-2) v ∈ _
    refine ⟨inside hn (by rw [Face.hex]; omega) (by rw [Face.rad]; omega),clear _ ?_⟩
    change latticeDist a.center _ ≤ 6
    rw [Face.center,Face.dist]
    omega

end KiwiLean.R404.Triangular.Switch.Square
