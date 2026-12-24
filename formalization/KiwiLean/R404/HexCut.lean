import KiwiLean.R404.HexRing
import KiwiLean.R404.HexFan

/-! # A punctured triangular-lattice disk survives every cut of size at most three -/
namespace KiwiLean.R404.Triangular.Switch.Wire
open Set Function VertexMenger

def start (i : Fin 4) := Clock.neighbor (ray i)
def disk : Set Site :=
  {q | 0 < hexRad q ∧ hexRad q ≤ 12 ∧ (hexRad q = 1 → q ∈ Set.range start)}

theorem disk_finite : disk.Finite := by
  apply (finite_boxAround 0 12).subset
  intro q h
  change latticeDist 0 q ≤ _
  rw [latticeDist,sub_zero]
  exact (le_max_left _ _).trans h.2.1

theorem uncut_walk (x : Fin 4 → Site) (inj : Injective x) (radius : ∀ i, hexRad (x i) = 12)
    (Z : Finset Site) (small : Z.card < 4) :
    ∃ i j, Walk (disk \ (Z : Set Site)) (start i) (x j) := by
  obtain ⟨k,clear⟩ := uncut Z small (fun k => ringAt (5+k.val)) (by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q a b
    change hexRad q = 5+i.val at a
    change hexRad q = 5+j.val at b
    exact ne (Fin.ext (by omega)))
  let m := 5+k.val
  have hm : 5 ≤ m := by unfold m; omega
  have hr : m ≤ 12 := by unfold m; omega
  obtain ⟨i,left⟩ := uncut Z small (fun i => spoke m (ray i))
    (fun _ _ ne => spoke_disjoint m (fun e => ne (Fin.ext (congrArg (@Fin.val 6) e))))
  obtain ⟨V,z,dis,zone,hz,w⟩ := fan hm hr x inj radius
  obtain ⟨j,right⟩ := uncut Z small V dis
  have sc : spoke m (ray i) ⊆ disk \ (Z : Set Site) := by
    intro q h
    refine ⟨?_,left q h⟩
    obtain ⟨t,ht,le,rfl⟩ := h
    have e := side_rad (ray i) (Nat.zero_le t)
    refine ⟨by omega,by omega,fun he => ⟨i,?_⟩⟩
    rw [show t = 1 by omega,corner]
    rfl
  have rc : ringAt m ⊆ disk \ (Z : Set Site) := by
    intro q h
    refine ⟨?_,clear q h⟩
    change hexRad q = m at h
    exact ⟨by omega,by omega,fun _ => by omega⟩
  have vc : V j ⊆ disk \ (Z : Set Site) := by
    intro q h
    have low := (zone j h).1
    exact ⟨⟨by omega,(zone j h).2,fun _ => by omega⟩,right q h⟩
  have mid := walk_ring (r := m) (by omega) (side_rad (ray i) (Nat.zero_le m)) (hz j)
  exact ⟨i,j,(Walk.mono sc (walk_spoke (by omega) (ray i))).trans
    ((Walk.mono rc mid).trans (Walk.mono vc (w j)))⟩

section
variable {D : Set Site}

def trackLink (u v : ↥D) := adjacent u.val v.val
def trackEnds {N : ℕ} (D : Set Site) (x : Fin N → Site) : Set ↥D := {q | q.val ∈ Set.range x}

theorem tracks_of_uncut {N : ℕ} (start x : Fin N → Site) (fin : D.Finite)
    (survive : ∀ Z : Finset Site, Z.card < N → ∃ i j, Walk (D \ (Z : Set Site)) (start i) (x j)) :
    Packs N trackLink (trackEnds D start) (trackEnds D x) := by
  classical
  let : Fintype ↥D := fin.fintype
  apply packs_of_survives
  intro Z hZ
  obtain ⟨i,j,w⟩ := survive (Z.image Subtype.val)
    (Finset.card_image_le.trans_lt hZ)
  obtain ⟨n,u,ini,fin,step,zone⟩ := w.exists_path
  let idx (j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
  let v (j : ℕ) : ↥D := ⟨u (idx j),(zone _).1⟩
  let P : Track trackLink (trackEnds D start) (trackEnds D x) := {
    len := n
    site := v
    first := ⟨i,by change start i = u (idx 0); rwa [show idx 0 = 0 by ext; simp [idx],eq_comm]⟩
    last := ⟨j,by change x j = u (idx n); rwa [show idx n = Fin.last n by ext; simp [idx],eq_comm]⟩
    step := by
      intro l hl
      right
      change adjacent (u (idx l)) (u (idx (l+1)))
      let a : Fin n := ⟨l,hl⟩
      rw [show idx l = a.castSucc from Fin.ext (min_eq_left hl.le),
          show idx (l+1) = a.succ from Fin.ext (min_eq_left hl)]
      exact step a }
  refine ⟨P,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨l,_,rfl⟩ h
  exact (zone (idx l)).2 (Finset.mem_image.mpr ⟨_,h,rfl⟩)

end

abbrev link (u v : ↥disk) := trackLink u v
abbrev ends : (Fin 4 → Site) → Set ↥disk := trackEnds disk

theorem four_tracks (x : Fin 4 → Site) (inj : Injective x) (radius : ∀ i, hexRad (x i) = 12) :
    Packs 4 link (ends start) (ends x) := by
  exact tracks_of_uncut start x disk_finite (uncut_walk x inj radius)

end KiwiLean.R404.Triangular.Switch.Wire
