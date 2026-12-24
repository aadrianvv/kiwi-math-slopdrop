import KiwiLean.R404.GateTransport
import KiwiLean.R404.GateAllArms
import KiwiLean.R404.CrossGates

/-! Four labelled arms and routes from their landing patches to
prescribed coordinate gates. Routing is a deterministic condition on
the square mesh. The finite Bernoulli event retains arbitrary paths
in the inner square. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock KiwiLean.R398 KiwiLean.R398.Arm
open scoped Classical

structure Seed (R m h : ℕ) (b : Bool) (u : Fin 4 → Site) (ω : Config) where
  A : Threads ω {z | latticeDist 0 z = R}
  first : A.first = b
  inside : ∀ i, A.region i ⊆ boxAround 0 R
  apart : ∀ i j, i ≠ j → ∀ x ∈ A.region i, R ≤ latticeDist 0 x + m →
      ∀ y ∈ A.region j, 2*m < latticeDist x y
  land : ∀ i, ∃ z ∈ boxAround (u i) h, latticeDist 0 z = R ∧
    Walk (A.region i ∩ insert z (boxAround 0 (R-1))) (neighbor (A.direction i)) z

def seed (R m h : ℕ) (b : Bool) (u : Fin 4 → Site) : Set Config :=
  {ω | Nonempty (Seed R m h b u ω)}

def lane (R : ℕ) (s t : Bool) : Set Site :=
  {z | z ≠ 0 ∧ -(R:ℤ) ≤ (orientSite s t z).1 ∧ (orientSite s t z).2.natAbs ≤ R}

structure Routing (W R m h N : ℕ) (b : Bool) (u : Fin 4 → Site) where
  slot : Bool → Bool → Fin 4
  nodes : Bool → Bool → Finset Site
  dest : Bool → Bool → Site
  length : ∀ s t, (nodes s t).card ≤ N
  colour : ∀ s t, parityColor b (slot s t) = !s
  way : ∀ s t, route (nodes s t) h (u (slot s t)) (dest s t)
  finish : ∀ s t, ∀ z ∈ boxAround (dest s t) h, 4*(W:ℤ) ≤ (orientSite s t z).1
  space : ∀ s t, tube (nodes s t) h ⊆ lane W s t
  away : ∀ s t, Disjoint (boxAround 0 1) (tube (nodes s t) h)
  localize : ∀ s t, ∀ z ∈ tube (nodes s t) h, z ∈ boxAround 0 R →
    latticeDist (u (slot s t)) z + h ≤ 2*m
  disjoint : ∀ t t', Disjoint (tube (nodes false t) h) (tube (nodes true t') h)

def routingProblem : Prop :=
  ∀ C : ℕ, 32 ≤ C → ∃ D N : ℕ, C ≤ D ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (b : Bool) (u : Fin 4 → Site), (∀ i, u i ∈ cutGrid R (R/D) D) →
      (seed R (R/C) (R/D) b u).Nonempty →
      ∀ W : ℕ, 4*R ≤ W → W ≤ 4*R+3 → Nonempty (Routing W R (R/C) (R/D) N b u)

variable {W R m h N : ℕ} {b : Bool} {u : Fin 4 → Site} {ω ν : Config}

def Seed.transfer (S : Seed R m h b u ω)
    (ok : ∀ i, ∀ z ∈ S.A.region i, ν z = parityColor b i) : Seed R m h b u ν :=
  { S with
    A := { S.A with colored := fun i z hz =>
      ⟨(S.A.colored i z hz).1,by rw [S.first]; exact ok i z hz⟩ } }

theorem seed_reads : ReadsColors (boxAround 0 R) (seed R m h b u) := by
  have move {ω ν : Config} (agree : EqOn ω ν (boxAround 0 R))
      (yes : ω ∈ seed R m h b u) : ν ∈ seed R m h b u := by
    obtain ⟨S⟩ := yes
    refine ⟨S.transfer ?_⟩
    intro i z hz
    rw [← agree (S.inside i hz), (S.A.colored i z hz).2, S.first]
  exact fun {_ _} he => ⟨move he,move he.symm⟩

theorem Seed.protected (S : Seed R m h b u ω) (P : Routing W R m h N b u)
    {s t : Bool} {i : Fin 4} {z : Site} (hz : z ∈ S.A.region i)
    (inTube : z ∈ tube (P.nodes s t) h) : ω z = !s := by
  have eq : P.slot s t = i := by
    by_contra ne
    obtain ⟨x,hx,edge,path⟩ := S.land (P.slot s t)
    have sep := S.apart _ _ ne x path.target_mem.1 (by omega) z hz
    have le := P.localize s t z inTube (S.inside i hz)
    have d := latticeDist_triangle x (u (P.slot s t)) z
    rw [latticeDist_comm x (u (P.slot s t))] at d
    have dx : latticeDist (u (P.slot s t)) x ≤ h := hx
    omega
  rw [(S.A.colored i z hz).2,S.first,←eq,P.colour]

private theorem reaches_spoke {a z : Site} {s t : Bool} (rp : 1 ≤ R)
    (near : adjacent 0 a) (endpt : 4*(R:ℤ) ≤ (orientSite s t z).1)
    (path : Walk (openSites ω ∩ lane R s t) a z) :
    orientConfig s t ω ∈ spoke R (4*R) := by
  let V := (openSites (orientConfig s t ω) ∩ track R (↑(4*R:ℕ))) \ {0}
  let U := openSites ω ∩ lane R s t
  let D := {x | (orientSite s t x).1 < 4*(R:ℤ)}
  have adj : adjacent 0 (orientSite s t a) := by
    simpa only [orientSite_zero] using adjacent_orientSite near s t
  have low : (orientSite s t a).1 ≤ 1 := by simpa using adjacent_first_le adj
  have keep {x : Site} (hx : x ∈ U) (le : (orientSite s t x).1 ≤ 4*(R:ℤ)) :
      orientSite s t x ∈ V := by
    obtain ⟨col,nz,first,second⟩ := hx
    have nonzero : orientSite s t x ≠ 0 := by
      rw [← orientSite_zero s t]
      exact fun he => nz ((orientSite_involutive s t).injective he)
    refine ⟨⟨?_,first,by omega,by omega,by omega⟩,nonzero⟩
    change ω (orientSite s t (orientSite s t x)) = true
    rw [orientSite_involutive s t x]
    exact col
  rcases path.stay_or_first_exit (D:=D) (by exact (show (orientSite s t a).1 < 4*(R:ℤ) by omega)) with
    through | ⟨x,y,before,step,inU,out⟩
  · exact (endpt.not_gt through.target_mem.2).elim
  have lx : (orientSite s t x).1 < 4*(R:ℤ) := before.target_mem.2
  have ly : ¬(orientSite s t y).1 < 4*(R:ℤ) := out
  have next := adjacent_orientSite step s t
  have bound := adjacent_first_le next
  have built : Walk V (orientSite s t a) (orientSite s t x) :=
    before.orient_of_mapsTo s t (fun _ hx => keep hx.1 (le_of_lt hx.2))
  exact ⟨_,_,adj,by omega,built.tail next (keep inU (by omega))⟩

def paint (s : Bool) (ω : Config) : Config := if s then flipColors ω else ω

theorem Seed.through (S : Seed R m h b u ω) (P : Routing W R m h N b u)
    (rp : 1 ≤ W) (rw : R ≤ W) (hp : 3 ≤ h) (s t : Bool) (ok : paint s ω ∈ linked (P.nodes s t) h) :
    orientConfig s t (paint s ω) ∈ spoke W (4*W) := by
  let i := P.slot s t
  let a := neighbor (S.A.direction i)
  obtain ⟨x,hx,_,w⟩ := S.land i
  have allowed : S.A.region i ⊆ openSites (paint s ω) ∩ lane W s t := by
    intro z hz
    refine ⟨?_,(S.A.colored i z hz).1,?_⟩
    · have eq : ω z = !s := by rw [(S.A.colored i z hz).2,S.first]; exact P.colour s t
      change paint s ω z = true
      cases s <;> simp [paint,flipColors,eq]
    · have bound : siteRadius (orientSite s t z) ≤ R := by
        rw [siteRadius_orientSite]
        simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using S.inside i hz
      unfold siteRadius at bound
      omega
  have near : a ∈ boxAround 0 1 := by
    have all (i : Fin 6) : latticeDist 0 (neighbor i) = 1 := by fin_cases i <;> rfl
    exact (all _).le
  obtain ⟨z,hz,path⟩ := linked_transfer hp (P.space s t)
    (fun h => disjoint_left.mp (P.away s t) near h) (P.way s t) hx (w.mono (inter_subset_left.trans allowed)) ok
  exact reaches_spoke rp (neighbor_adjacent _) (P.finish s t z hz) path

theorem Seed.cross_of_linked (S : Seed R m h b u ω) (P : Routing W R m h N b u)
    (rp : 1 ≤ W) (rw : R ≤ W) (hp : 3 ≤ h)
    (ok : ∀ s t, paint s ω ∈ linked (P.nodes s t) h) : ω ∈ cross W (4*W) (4*W) :=
  ⟨⟨S.through P rp rw hp false false (ok false false),S.through P rp rw hp false true (ok false true)⟩,
   ⟨S.through P rp rw hp true false (ok true false),S.through P rp rw hp true true (ok true true)⟩⟩

#print axioms Seed.protected
#print axioms Seed.cross_of_linked
end KiwiLean.R404.Triangular.Nolin.Gates
