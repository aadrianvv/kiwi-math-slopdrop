import KiwiLean.R404.CutPrefixes
import KiwiLean.R404.GateCutGrid

/-! A single bad event near a square rim, usable for both inward
and outward stopping. The four corners use only one-arm decay. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal Nolin.Gates
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {R r m n : ℕ} {a b c : Site} {ω : Config}

def corners (R : ℕ) : Finset Site :=
  {((R:ℤ),(R:ℤ)),(-(R:ℤ),(R:ℤ)),((R:ℤ),-(R:ℤ)),(-(R:ℤ),-(R:ℤ))}

def brink (R m n : ℕ) := (cutGrid R m n).filter (fun z => latticeDist 0 z ≤ R+m)

def cornerEvent (c : Site) (r R : ℕ) :=
  anywhere c (2*r) (R/4) ∪ (flipColors ⁻¹' anywhere c (2*r) (R/4))

def unsafeCut (R m r n : ℕ) :=
  (⋃ z ∈ corners R, cornerEvent z r R) ∪ (⋃ z ∈ brink R m n, collision z (4*m) r)

structure Mesh (R m r n : ℕ) : Prop where
  mp : 1 ≤ m
  np : 1 ≤ n
  mr : 4*m ≤ r
  rr : 8*r ≤ R
  grid : 2*R ≤ 160*n*m

def band (R : ℕ) : Set Site :=
  {z | R < 2*latticeDist 0 z ∧ latticeDist 0 z < 2*R}

theorem band_finite (R : ℕ) : (band R).Finite :=
  (finite_boxAround 0 (2*R)).subset fun _ h => h.2.le

theorem corners_radius (h : c ∈ corners R) : latticeDist 0 c = R := by
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [latticeDist,siteRadius]

theorem corners_card (R : ℕ) : (corners R).card ≤ 4 := by
  unfold corners
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_singleton _).le _)) _)) _)

theorem corner_reads : ReadsSites (boxAround c (R/4)) (cornerEvent c r R) := by
  intro ν η e
  have eq : EqOn ν η (boxAround c (R/4)) := fun {i} hi => e i hi
  exact or_congr (anywhere_reads eq) (dark_reads anywhere_reads eq)

theorem unsafe_reads (M : Mesh R m r n) : ReadsSites (band R) (unsafeCut R m r n) := by
  have rr := M.rr
  have mr := M.mr
  have mp := M.mp
  intro ν η e
  have eq {z x : Site} (lo : R ≤ latticeDist 0 z) (hi : latticeDist 0 z ≤ R+m)
      (sm : latticeDist z x ≤ R/4) : ν x = η x := by
    have low := latticeDist_triangle 0 x z
    rw [latticeDist_comm x z] at low
    have high := latticeDist_triangle 0 z x
    exact e _ ⟨by omega,by omega⟩
  simp only [unsafeCut,mem_union,mem_iUnion,exists_prop]
  apply or_congr
  · apply exists_congr
    intro z
    refine and_congr_right (fun hz => corner_reads _ _ ?_)
    exact fun _ hx => eq (corners_radius hz).ge ((corners_radius hz).le.trans (by omega)) hx
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp hz
  exact collision_reads _ _ fun _ hx => eq (cutGrid_far mem) bound
    ((show latticeDist _ _ ≤ r from hx).trans (by omega))

theorem far_from_band (outer : 2*latticeDist 0 a ≤ R ∨ 2*R ≤ latticeDist 0 a)
    (M : Mesh R m r n) (lo : R ≤ latticeDist 0 c) (hi : latticeDist 0 c ≤ R+m) :
    a ∉ boxAround c (R/4) := by
  intro hit
  have sm : latticeDist c a ≤ R/4 := hit
  have low := latticeDist_triangle 0 a c
  rw [latticeDist_comm a c] at low
  have high := latticeDist_triangle 0 c a
  have := M.mp
  have := M.mr
  have := M.rr
  omega

private theorem close_corner (near : min a.1.natAbs a.2.natAbs + 2*r ≥ R)
    (high : latticeDist 0 a ≤ R+r) :
    ∃ c ∈ corners R, latticeDist c a ≤ 2*r := by
  simp only [latticeDist,sub_zero,siteRadius] at high
  simp only [corners,Finset.mem_insert,Finset.mem_singleton]
  by_cases x : 0 ≤ a.1 <;> by_cases y : 0 ≤ a.2
  · exact ⟨_,.inl rfl,by rw [dist_formula]; dsimp; omega⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),by rw [dist_formula]; dsimp; omega⟩
  · exact ⟨_,.inr (.inl rfl),by rw [dist_formula]; dsimp; omega⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by rw [dist_formula]; dsimp; omega⟩

theorem corner_margin (M : Mesh R m r n) (safe : ω ∉ unsafeCut R m r n)
    {U : Set Site} {i : Bool} (col : ∀ z ∈ U, ω z = i)
    (start : 2*latticeDist 0 a ≤ R ∨ 2*R ≤ latticeDist 0 a)
    (w : Walk U b a) (near : latticeDist 0 b ≤ R+m) :
    min b.1.natAbs b.2.natAbs + 2*r < R := by
  by_contra! h
  have := M.mr
  have := M.rr
  obtain ⟨z,hz,hb⟩ := close_corner h (by omega)
  have out := far_from_band start M (corners_radius hz).ge ((corners_radius hz).le.trans (by omega))
  obtain ⟨x,hx,W⟩ := walk_first_hit_radius_prefix w
    (show b ∈ boxAround z (R/4) from hb.trans (by omega)) out
  apply safe
  refine Or.inl (mem_iUnion₂.mpr ⟨z,hz,?_⟩)
  cases i
  · right
    refine ⟨b,hb,x,hx,W.mono ?_⟩
    exact fun u hu => ⟨by simp [openSites,flipColors,col u hu.1],hu.2⟩
  left
  exact ⟨b,hb,x,hx,W.mono (fun u hu => And.intro (col u hu.1) hu.2)⟩

#print axioms unsafe_reads
#print axioms corner_margin
end KiwiLean.R404.Triangular.Shore
