import KiwiLean.ClumsyPacking.AuditA4Square

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {k N : ℕ}
variable (C : ι → Shape k) (P : Set (ι×Point))

def planeTile (a : ι×Point) := translateTile (fun i => (C i).cells) a

def infinitePacking : Prop :=
  ∀ a∈P, ∀ b∈P, a≠b → Disjoint (planeTile C a) (planeTile C b)

def infiniteMaximal : Prop := ∀ i p, ∃ a∈P, p ∈ hitAnchors (fun i => (C i).cells) a i

def occupiedPlane : Set Point := {p | ∃ a∈P,p∈planeTile C a}

noncomputable def occupiedSquare (N : ℕ) : Finset Point := by
  classical
  exact (square 0 N).filter (fun p => p∈occupiedPlane C P)

def tileReduce (N : ℕ) (a : ι×Point) : ι×Torus N := (a.1,reducePoint N a.2)

noncomputable def interiorTiles (N : ℕ) : Finset (ι×Point) := by
  classical
  exact (Finset.univ ×ˢ square (k:ℤ) N).filter (fun a => a∈P)

noncomputable def retained (N : ℕ) : Finset (ι×Torus N) := by
  classical
  exact (interiorTiles (k:=k) P N).image (tileReduce N)

theorem mem_interiorTiles {t : ι×Point} :
    t∈interiorTiles (k:=k) P N ↔ t.2∈square (k:ℤ) N ∧ t∈P := by
  classical
  simp [interiorTiles]

omit [Fintype ι] in
theorem planeTile_in_square {a : ι×Point} (ha : a.2∈square (k:ℤ) N)
    {p : Point} (hp : p∈planeTile C a) : p∈square 0 N := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  change a.2+q∈square 0 N
  have H := shape_inBox (C a.1) ⟨q,hq⟩
  exact square_add_to_full ha ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩

omit [Fintype ι] in
theorem mem_tile_reduced {a : ι×Point} {x : Torus N} :
    x∈translateTile (fun i => reducedCells N (C i)) (tileReduce N a) ↔
      ∃ p∈planeTile C a, reducePoint N p=x := by
  constructor
  · intro hx
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a.2+u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,by rw [map_add]; exact he⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨reducePoint N u,Finset.mem_image_of_mem _ hu,by
      change reducePoint N a.2+reducePoint N u=reducePoint N (a.2+u)
      rw [map_add]⟩

theorem retained_packing (hP : infinitePacking C P) :
    isPacking (fun i => reducedCells N (C i)) (retained (k:=k) P N) := by
  classical
  intro a' ha' b' hb' hab
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨haS,haP⟩ := mem_interiorTiles P |>.mp ha
  obtain ⟨hbS,hbP⟩ := mem_interiorTiles P |>.mp hb
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,E⟩ := (mem_tile_reduced C).mp hx
  obtain ⟨q,hq,H⟩ := (mem_tile_reduced C).mp hy
  have he : p=q := reduce_square_injOn (planeTile_in_square C haS hp)
    (planeTile_in_square C hbS hq) (E.trans H.symm)
  exact Finset.disjoint_left.mp (hP a haP b hbP (fun he => hab (congrArg (tileReduce N) he))) hp (he ▸ hq)

theorem torus_blocked_interior (hP : infiniteMaximal C P) (c : ι) {x : Point}
    (hx : x∈square (3*(k:ℤ)) N) :
    ∃ a∈retained (k:=k) P N, reducePoint N x ∈ hitAnchors (fun i => reducedCells N (C i)) a c := by
  classical
  obtain ⟨b,hb,hHit⟩ := hP c x
  obtain ⟨p,hp,q,hq,HE⟩ := mem_hitAnchors.mp hHit
  have HE' : b.2=x-(p-q) := by
    calc
      _ = b.2+p-p := by abel
      _ = _ := by rw [HE]; abel
  have HB : InBox (2*(k:ℤ)) (p-q) := by
    have H := inBox_sub (shape_inBox (C b.1) ⟨p,hp⟩) (shape_inBox (C c) ⟨q,hq⟩)
    exact ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩
  have hs : b.2∈square (k:ℤ) N := by
    rw [HE']
    apply square_sub _ HB
    simpa only [show (k:ℤ)+2*(k:ℤ)=3*(k:ℤ) by ring] using hx
  refine ⟨tileReduce N b,Finset.mem_image_of_mem _ ((mem_interiorTiles P).mpr ⟨hs,hb⟩),?_⟩
  apply mem_hitAnchors.mpr
  refine ⟨reducePoint N p,Finset.mem_image_of_mem _ hp,reducePoint N q,Finset.mem_image_of_mem _ hq,?_⟩
  change reducePoint N b.2+reducePoint N p=reducePoint N x+reducePoint N q
  exact by simpa only [map_add] using congrArg (reducePoint N) HE

#print axioms retained_packing
#print axioms torus_blocked_interior
end KiwiLean.AuditA4
