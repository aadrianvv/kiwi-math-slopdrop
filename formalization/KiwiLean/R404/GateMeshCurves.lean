import KiwiLean.R404.GateRouting

/-! Sample four radial lattice curves by a mesh of width h. The
curves separate points at equal radii. The radial speed bound
turns this into disjointness of the full thickened routes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Relation Clock
open scoped Classical

structure Curves (R m h : ℕ) (b : Bool) (u : Fin 4 → Site) where
  slot : Bool → Bool → Fin 4
  colour : ∀ s t, parityColor b (slot s t) = !s
  arc : Bool → Bool → ℕ → Site
  start : ∀ s t, latticeDist (u (slot s t)) (arc s t R) ≤ h
  radial : ∀ s t, ∀ r : ℕ, R ≤ r → latticeDist 0 (arc s t r) = r
  speed : ∀ s t, ∀ r q : ℕ, R ≤ r → r ≤ q → latticeDist (arc s t r) (arc s t q) ≤ 27*(q-r)
  space : ∀ t t', ∀ r : ℕ, R ≤ r → m ≤ latticeDist (arc false t r) (arc true t' r)
  finish : ∀ s t, ∀ r : ℕ, 2*R ≤ r → arc s t r = orientSite s t ((r:ℤ),0)

variable {R W m h D : ℕ} {u : Fin 4 → Site} {b : Bool}

private theorem oriented_ball {t s : Bool} {r : ℕ} {z : Site} (near :
    z ∈ boxAround (orientSite s t ((r:ℤ),0)) h) :
    ((orientSite s t z).1 - r).natAbs ≤ h ∧ (orientSite s t z).2.natAbs ≤ h := by
  have d : latticeDist (orientSite s t ((r:ℤ),0)) z ≤ h := near
  rw [← latticeDist_orientSite s t _ z,orientSite_involutive s t _] at d
  simpa only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff] using d

private theorem close_radii {x y z : Site} (a : z ∈ boxAround x (9*h))
    (b : z ∈ boxAround y (9*h)) :
    latticeDist x y ≤ 18*h ∧ latticeDist 0 x ≤ latticeDist 0 y + 18*h ∧
      latticeDist 0 y ≤ latticeDist 0 x + 18*h := by
  have u := latticeDist_triangle x z y
  have v := latticeDist_triangle 0 x y
  have w := latticeDist_triangle 0 y x
  rw [latticeDist_comm z y] at u
  rw [latticeDist_comm y x] at w
  have xz : latticeDist x z ≤ 9*h := a
  have yz : latticeDist y z ≤ 9*h := b
  omega

namespace Curves
variable (P : Curves R m h b u)

def samples (W D : ℕ) (s t : Bool) : Finset Site :=
  (Finset.range (5000*D+1)).image (fun i => P.arc s t (min (R + i*(h/32)) (5*W)))

private theorem sample_radius {s t : Bool} {x : Site} (hx : x ∈ P.samples W D s t) (rw : R ≤ W) :
    ∃ r : ℕ, R ≤ r ∧ x = P.arc s t r := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,by omega,rfl⟩

private theorem samples_way (rw : R ≤ W) (far : 5*W ≤ R + 5000*D*(h/32)) (s t : Bool) :
    route (P.samples W D s t) h (u (P.slot s t)) (P.arc s t (5*W)) := by
  let j := fun i : ℕ => min (R+i*(h/32)) (5*W)
  have add (i : ℕ) (hi : i ≤ 5000*D) : P.arc s t (j i) ∈ P.samples W D s t :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have all (i : ℕ) (hi : i ≤ 5000*D) :
      route (P.samples W D s t) h (u (P.slot s t)) (P.arc s t (j i)) := by
    induction i with
    | zero =>
      apply ReflTransGen.single
      refine ⟨add _ hi,?_⟩
      rw [show j 0 = R by dsimp [j]; simp only [zero_mul,add_zero]; omega]
      exact P.start s t
    | succ i ih =>
      have inc : j i ≤ j (i+1) := by dsimp [j]; rw [Nat.succ_mul i (h/32)]; omega
      have step : j (i+1) ≤ j i + h/32 := by dsimp [j]; rw [Nat.succ_mul i (h/32)]; omega
      exact (ih (by omega)).tail ⟨add _ hi,(P.speed s t _ _ (by dsimp [j]; omega) inc).trans (by omega)⟩
  have endpt := all _ le_rfl
  rwa [show j (5000*D) = 5*W from min_eq_right far] at endpt

private theorem tubes_apart (rw : R ≤ W) (sep : 504*h < m) (t t' : Bool) :
    Disjoint (tube (P.samples W D false t) h) (tube (P.samples W D true t') h) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨x,hx,xz⟩ := mem_iUnion₂.mp a
  obtain ⟨y,hy,yz⟩ := mem_iUnion₂.mp b
  obtain ⟨r,rr,rfl⟩ := P.sample_radius hx rw
  obtain ⟨q,rq,rfl⟩ := P.sample_radius hy rw
  obtain ⟨d,l,g⟩ := close_radii xz yz
  rw [P.radial _ _ r rr,P.radial _ _ q rq] at l g
  rcases le_total r q with le|le
  · have step := P.speed true t' r q rr le
    rw [latticeDist_comm] at step
    have := (P.space t t' r rr).trans
      (latticeDist_triangle _ (P.arc true t' q) _)
    omega
  have step := P.speed false t q r rq le
  have := (P.space t t' q rq).trans
    (latticeDist_triangle _ (P.arc false t r) _)
  omega

private theorem samples_far (rw : R ≤ W) (small : 9*h+1 < R) (s t : Bool) :
    Disjoint (boxAround 0 1) (tube (P.samples W D s t) h) := by
  apply disjoint_left.mpr
  intro z near hit
  obtain ⟨x,hx,xz⟩ := mem_iUnion₂.mp hit
  obtain ⟨r,rr,rfl⟩ := P.sample_radius hx rw
  have high := latticeDist_triangle 0 z (P.arc s t r)
  rw [P.radial _ _ _ rr,latticeDist_comm z _] at high
  have d : latticeDist 0 z ≤ 1 := near
  have e : latticeDist (P.arc s t r) z ≤ 9*h := xz
  omega

private theorem samples_local (rw : R ≤ W) (sep : 504*h < m) (s t : Bool) :
    ∀ z ∈ tube (P.samples W D s t) h, z ∈ boxAround 0 R →
      latticeDist (u (P.slot s t)) z + h ≤ 2*m := by
  intro z hit near
  obtain ⟨x,hx,xz⟩ := mem_iUnion₂.mp hit
  obtain ⟨r,rr,rfl⟩ := P.sample_radius hx rw
  have high := latticeDist_triangle 0 z (P.arc s t r)
  rw [P.radial _ _ _ rr,latticeDist_comm z _] at high
  have d : latticeDist 0 z ≤ R := near
  have e : latticeDist (P.arc s t r) z ≤ 9*h := xz
  have a := P.start s t
  have step := P.speed s t R r le_rfl rr
  have first := latticeDist_triangle (u (P.slot s t)) (P.arc s t R) z
  have last := latticeDist_triangle (P.arc s t R) (P.arc s t r) z
  omega

private theorem samples_fit (big : 4*R ≤ W) (small : 9*h+1 < R) (s t : Bool) :
    tube (P.samples W D s t) h ⊆ lane W s t := by
  intro z hit
  have nz : z ≠ 0 := by
    rintro rfl
    exact disjoint_left.mp (P.samples_far (by omega : R ≤ W) small s t)
      (by simp [boxAround,latticeDist_self]) hit
  refine ⟨nz,?_⟩
  obtain ⟨x,hx,xz⟩ := mem_iUnion₂.mp hit
  obtain ⟨r,rr,rfl⟩ := P.sample_radius hx (by omega)
  rcases le_total r (2*R) with le|le
  · have high := latticeDist_triangle 0 (P.arc s t r) z
    rw [P.radial _ _ _ rr] at high
    have e : latticeDist (P.arc s t r) z ≤ 9*h := xz
    have d : siteRadius (orientSite s t z) ≤ W := by
      rw [siteRadius_orientSite]
      rw [latticeDist,sub_zero] at high
      omega
    unfold siteRadius at d
    omega
  rw [P.finish _ _ r le] at xz
  obtain ⟨a,b⟩ := oriented_ball xz
  omega

theorem routing (P : Curves R m h b u) (large : 4*R ≤ W) (small : 9*h+1 < R) (sep : 504*h < m)
    (far : 5*W ≤ R + 5000*D*(h/32)) : Nonempty (Routing W R m h (5000*D+1) b u) := by
  refine ⟨⟨P.slot,P.samples W D,fun s t => P.arc s t (5*W),?_,P.colour,
    P.samples_way (by omega) far,?_,P.samples_fit large small,P.samples_far (by omega) small,
    P.samples_local (by omega) sep,P.tubes_apart (by omega) sep⟩⟩
  · exact fun _ _ => Finset.card_image_le.trans (Finset.card_range _).le
  intro s t z hz
  rw [P.finish _ _ _ (by omega)] at hz
  obtain ⟨a,_⟩ := oriented_ball hz
  omega

end Curves

#print axioms Curves.routing
end KiwiLean.R404.Triangular.Nolin.Gates
