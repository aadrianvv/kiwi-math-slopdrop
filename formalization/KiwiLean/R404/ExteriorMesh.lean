import KiwiLean.R404.ExteriorCurves
import KiwiLean.R404.ExteriorRoute

/-! Discretize the inward arcs. The speed estimate gives boundedly
many steps at fixed aperture. Along the straight section disjointness
follows directly from the two axial coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Relation
open scoped Classical

variable {n R r m h N : ℕ} {z : Site} {u : Bool → Bool → Site}

theorem face_far_box (board : boxAround z r ⊆ axisRectangle 0 0 n n)
    {s t : Bool} {x : Site} (hf : face n s t x) : r ≤ latticeDist z x := by
  have a := board (a:=(z.1-r,z.2-r)) (by rw [boxAround_eq_prod]; exact ⟨⟨le_rfl,by omega⟩,le_rfl,by omega⟩)
  have b := board (a:=(z.1+r,z.2+r)) (by rw [boxAround_eq_prod]; exact ⟨⟨by omega,le_rfl⟩,by omega,le_rfl⟩)
  simp only [axisRectangle,mem_prod,mem_Icc,zero_add] at a b
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]
  unfold face at hf
  split_ifs at hf <;> omega

namespace InwardCurves
variable (P : InwardCurves z R m h u)

def samples (N : ℕ) (s t : Bool) : Finset Site :=
  (Finset.range (N+1)).image (fun i => P.arc s t (max (34*h) (2*R - i*(h/32))))

private theorem sample_radius {s t : Bool} {x : Site} (hx : x ∈ P.samples N s t)
    (large : 44*h ≤ R) : ∃ r : ℕ, 34*h ≤ r ∧ r ≤ 2*R ∧ x = P.arc s t r := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,by omega,by omega,rfl⟩

private theorem samples_way (large : 44*h ≤ R) (far : 2*R ≤ N*(h/32)) (s t : Bool) :
    route (P.samples N s t) h (u s t) (stop z h s (P.slot s t)) ∧
      stop z h s (P.slot s t) ∈ P.samples N s t := by
  let j := fun i : ℕ => max (34*h) (2*R-i*(h/32))
  have add (i : ℕ) (hi : i ≤ N) : P.arc s t (j i) ∈ P.samples N s t :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have all (i : ℕ) (hi : i ≤ N) :
      route (P.samples N s t) h (u s t) (P.arc s t (j i)) := by
    induction i with
    | zero =>
      apply ReflTransGen.single
      refine ⟨add _ hi,?_⟩
      rw [show j 0 = 2*R by dsimp [j]; simp only [zero_mul,Nat.sub_zero]; omega]
      exact P.start s t
    | succ i ih =>
      have dec : j (i+1) ≤ j i := by dsimp [j]; rw [Nat.succ_mul i (h/32)]; omega
      have step : j i ≤ j (i+1) + h/32 := by dsimp [j]; rw [Nat.succ_mul i (h/32)]; omega
      refine (ih (by omega)).tail ⟨add _ hi,?_⟩
      rw [latticeDist_comm]
      exact (P.speed s t _ _ dec (by dsimp [j]; omega)).trans (by omega)
  have eq : P.arc s t (j N) = stop z h s (P.slot s t) := by
    rw [show j N = 34*h by dsimp [j]; omega,P.finish _ _ _ (by omega)]
    rfl
  rw [←eq]
  exact ⟨all _ le_rfl,add _ le_rfl⟩

private theorem tube_coords {s t : Bool} {x : Site} (hit : x ∈ tube (P.samples N s t) h)
    (large : 44*h ≤ R) :
    ∃ r : ℕ, 34*h ≤ r ∧ r ≤ 2*R ∧ latticeDist (P.arc s t r) x ≤ 9*h ∧
      latticeDist z x ≤ r + 9*h ∧ r ≤ latticeDist z x + 9*h := by
  obtain ⟨a,ha,ax⟩ := mem_iUnion₂.mp hit
  obtain ⟨r,rr,hi,rfl⟩ := P.sample_radius ha large
  have hi' := latticeDist_triangle z (P.arc s t r) x
  have lo' := latticeDist_triangle z x (P.arc s t r)
  rw [P.radial _ _ r hi] at hi' lo'
  rw [latticeDist_comm x _] at lo'
  exact ⟨r,rr,hi,ax,hi'.trans (Nat.add_le_add_left ax _),lo'.trans (Nat.add_le_add_left ax _)⟩

private theorem inner_safe {s t : Bool} (hp : 0 < h) (large : 44*h ≤ R) :
    Disjoint (tube (P.samples N s t) h) (innerStrip z h (!s)) := by
  apply disjoint_left.mpr
  rintro x hit ⟨near,short⟩
  obtain ⟨r,rr,_,d,_,lo⟩ := P.tube_coords hit large
  rw [P.finish _ _ _ (by omega)] at d
  cases v : P.slot s t <;> cases s <;> simp [v,latticeDist,siteRadius,orientSite] at d short <;> omega

private theorem tubes_apart (hp : 0 < h) (large : 44*h ≤ R) (sep : 504*h < m) (t t' : Bool) :
    Disjoint (tube (P.samples N false t) h) (tube (P.samples N true t') h) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨r,rr,hr,dx,lr,ur⟩ := P.tube_coords a large
  obtain ⟨q,qq,hq,dy,lq,uq⟩ := P.tube_coords b large
  have d := latticeDist_triangle (P.arc false t r) x (P.arc true t' q)
  rw [latticeDist_comm x _] at d
  by_cases small : r ≤ R ∧ q ≤ R
  · have dd := d.trans (Nat.add_le_add dx dy)
    rw [P.finish _ _ _ small.1,P.finish _ _ _ small.2,latticeDist_add_left] at dd
    cases e : P.slot false t <;> cases f : P.slot true t' <;>
      simp [e,f,latticeDist,siteRadius,orientSite] at dd <;> omega
  let k := max R (min r q)
  have kR : R ≤ k := le_max_left _ _
  have top : k ≤ 2*R := by unfold k; omega
  have diff : latticeDist (P.arc false t k) (P.arc false t r) ≤
      27*(k-r)+27*(r-k) := by
    rcases le_total k r with le|le
    · exact (P.speed _ _ _ _ le hr).trans (by omega)
    rw [latticeDist_comm]
    exact (P.speed _ _ _ _ le top).trans (by omega)
  have diff' : latticeDist (P.arc true t' q) (P.arc true t' k) ≤
      27*(k-q)+27*(q-k) := by
    rcases le_total q k with le|le
    · exact (P.speed _ _ _ _ le top).trans (by omega)
    rw [latticeDist_comm]
    exact (P.speed _ _ _ _ le hq).trans (by omega)
  have high := (P.space t t' _ kR top).trans
    (latticeDist_triangle _ (P.arc false t r) _)
  have mid := latticeDist_triangle (P.arc false t r) (P.arc true t' q) (P.arc true t' k)
  have bd : (k-r)+(r-k)+(k-q)+(q-k) ≤ 18*h := by unfold k; omega
  omega

theorem inward (P : InwardCurves z R m h u) (hp : 0 < h) (large : 44*h ≤ R) (sep : 504*h < m)
    (far : 2*R ≤ N*(h/32))
    (board : boxAround z (2*R+9*h+1) ⊆ axisRectangle 0 0 n n) :
    Nonempty (Inward n z (2*R) m h (N+1) u) := by
  refine ⟨⟨P.slot,P.samples N,?_,fun s t => (P.samples_way large far s t).1,
    fun s t => (P.samples_way large far s t).2,?_,?_,?_,
    fun _ _ => P.inner_safe hp large,P.tubes_apart hp large sep⟩⟩
  · intro s t
    exact Finset.card_image_le.trans (Finset.card_range _).le
  · intro s t x hx
    obtain ⟨r,rr,hi,_,up,low⟩ := P.tube_coords hx large
    refine ⟨board (show latticeDist z x ≤ 2*R+9*h+1 by omega),?_⟩
    rintro rfl
    rw [latticeDist_self] at low
    omega
  · intro s t x face hit
    obtain ⟨r,_,hi,_,up,_⟩ := P.tube_coords hit large
    have := face_far_box board face
    omega
  intro s t x hit near
  obtain ⟨r,_,hi,d,up,_⟩ := P.tube_coords hit large
  have step := P.speed s t _ _ hi le_rfl
  rw [latticeDist_comm] at step
  have a := latticeDist_triangle (u s t) (P.arc s t (2*R)) x
  have b := latticeDist_triangle (P.arc s t (2*R)) (P.arc s t r) x
  have := P.start s t
  omega

end InwardCurves
#print axioms InwardCurves.inward
end KiwiLean.R404.Triangular.Nolin.Gates
