import KiwiLean.R404.BlockDetour
import KiwiLean.R404.GateSimpleArms
import KiwiLean.R404.GateRim

/-! Exterior contacts of a pivotal block. The two forced crossings are
simple in their respective colours. Stop each from both ends at its
first encounter with the cut. Opposite colours close to one another in
the cut band force a four-arm event on a small ball. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Pivotal ArmMenger
open scoped Classical

def face (n : ℕ) (s t : Bool) (x : Site) : Prop :=
  (if s then x.2 else x.1) = if t then 0 else (n:ℤ)

/-- `s` is the direction (horizontal or vertical) and `t` selects
its positive or negative side. -/
structure Exterior (n : ℕ) (z : Site) (R m : ℕ) (ω : Config) where
  region : Bool → Bool → Set Site
  wall : Bool → Bool → Site
  hit : Bool → Bool → Site
  side : ∀ s t, face n s t (wall s t)
  edge : ∀ s t, latticeDist z (hit s t) = R
  board : ∀ s t, region s t ⊆ axisRectangle 0 0 n n
  colour : ∀ s t, ∀ q ∈ region s t, ω q = !s
  outer : ∀ s t, region s t ⊆ insert (hit s t) (boxAround z R)ᶜ
  road : ∀ s t, Walk (region s t) (wall s t) (hit s t)
  apart : ∀ s t u, ∀ q ∈ region s t, latticeDist z q ≤ R+m →
    ∀ x ∈ region (!s) u, 2*m < latticeDist q x

def exterior (n : ℕ) (z : Site) (R m : ℕ) : Set Config :=
  {ω | Nonempty (Exterior n z R m ω)}

variable {n t R r m k : ℕ} {z : Site} {ω : Config}

private structure Forced (n : ℕ) (z : Site) (t : ℕ) (ω : Config) (s : Bool) where
  a : Site
  b : Site
  low : face n s true a
  high : face n s false b
  path : latticeWalkGraph.Walk a b
  simple : path.IsPath
  board : ∀ x ∈ path.support, x ∈ axisRectangle 0 0 n n
  colour : ∀ x ∈ path.support, x ∉ boxAround z t → ω x = !s

private theorem forced {s : Bool} (np : 0 < n)
    (yes : ω ∈ blockPivot (horizontalRect 0 0 n n) (boxAround z t)) :
    Nonempty (Forced n z t ω s) := by
  obtain ⟨⟨ν,⟨a,b,ha,hb,h⟩,agree⟩,⟨μ,miss,f⟩⟩ := yes
  cases s
  · obtain ⟨p,hp,cov⟩ := exists_simple_walk h
    exact ⟨⟨a,b,ha,by simpa only [face,Bool.false_eq_true,ite_false,zero_add] using hb,
      p,hp,fun x hx => (cov x hx).2,fun x hx away => (agree away).trans (cov x hx).1⟩⟩
  obtain ⟨l,u,hl,hu,v⟩ := (hex_rectangle_crossing_dichotomy n n np np μ).resolve_left miss
  obtain ⟨p,hp,cov⟩ := exists_simple_walk v
  refine ⟨⟨l,u,hl,by simpa [face] using hu,p,hp,fun x hx => (cov x hx).2,?_⟩⟩
  intro x hx away
  have eq : (!μ x) = true := (cov x hx).1
  simp only [Bool.not_eq_true'] at eq
  exact (f away).trans eq

theorem face_meet {s : Bool} {A B : Set Site} {a b c d : Site}
    (np : 0 < n) (ha : face n s true a) (hb : face n s false b)
    (hc : face n (!s) true c) (hd : face n (!s) false d)
    (hA : A ⊆ axisRectangle 0 0 n n) (hB : B ⊆ axisRectangle 0 0 n n)
    (p : Walk A a b) (q : Walk B c d) : ∃ x ∈ A, x ∈ B := by
  cases s
  · obtain ⟨x,hx,hy⟩ := perpendicular_walks_meet np hA hB ha (by simpa [face] using hb)
      hc (by simpa [face] using hd) p q
    exact ⟨x,hx.target_mem,hy.target_mem⟩
  obtain ⟨x,hx,hy⟩ := perpendicular_walks_meet np hB hA hc (by simpa [face] using hd)
    ha (by simpa [face] using hb) q p
  exact ⟨x,hy.target_mem,hx.target_mem⟩

private theorem face_far {a : Site} {s u : Bool}
    (deep : innerBlock n z R)
    (away : ∀ q ∈ boxAround z R, 0 < q.2 ∧ q.2 < (n:ℤ))
    (hf : face n s u a) : R < latticeDist z a := by
  by_contra! h
  have := (deep a h).2
  have := away a h
  unfold face at hf
  split_ifs at hf <;> omega

namespace Forced
variable {s : Bool} (P : Forced n z t ω s)

private def tiles : Set Site := {x | x ∈ P.path.support}

private theorem full : Walk P.tiles P.a P.b := by
  have h := walk_interval P.path (Nat.zero_le P.path.length) le_rfl
  rw [P.path.getVert_zero,P.path.getVert_length] at h
  exact h.mono (by rintro _ ⟨k,_,rfl⟩; exact P.path.getVert_mem_support k)

private theorem touch (Q : Forced n z t ω (!s)) (np : 0 < n) :
    ∃ x ∈ P.tiles, x ∈ boxAround z t := by
  obtain ⟨x,hx,hy⟩ := face_meet np P.low P.high Q.low Q.high
    (fun x hx => P.board x hx) (fun x hx => Q.board x hx) P.full Q.full
  refine ⟨x,hx,?_⟩
  by_contra h
  have eq := (P.colour x hx h).symm.trans (Q.colour x hy h)
  cases s <;> contradiction

private theorem cut (Q : Forced n z t ω (!s)) (np : 0 < n) (inside : t < R)
    (deep : innerBlock n z R) (away : ∀ q ∈ boxAround z R, 0 < q.2 ∧ q.2 < (n:ℤ))
    (u : Bool) :
    ∃ a b, face n s u a ∧ latticeDist z b = R ∧
      Walk (P.tiles ∩ insert b (boxAround z R)ᶜ) a b := by
  obtain ⟨x,hx,small⟩ := P.touch Q np
  obtain ⟨i,atI,le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have start : ∃ a, face n s u a ∧ Walk P.tiles a x := by
    cases u
    · have h := (walk_interval P.path le le_rfl).symm
      rw [P.path.getVert_length,atI] at h
      exact ⟨P.b,P.high,h.mono (by rintro _ ⟨k,_,rfl⟩; exact P.path.getVert_mem_support k)⟩
    have h := walk_interval P.path (Nat.zero_le i) le
    rw [P.path.getVert_zero,atI] at h
    exact ⟨P.a,P.low,h.mono (by rintro _ ⟨k,_,rfl⟩; exact P.path.getVert_mem_support k)⟩
  obtain ⟨a,ha,w⟩ := start
  rcases w.stay_or_first_exit (D := (boxAround z R)ᶜ)
      (not_le.mpr (face_far deep away ha)) with h | ⟨c,b,v,e,hb,hb'⟩
  · exact (h.target_mem.2 ((show latticeDist z x ≤ t from small).trans inside.le)).elim
  have hi : latticeDist z b ≤ R := not_not.mp hb'
  have lo : ¬ latticeDist z c ≤ R := v.target_mem.2
  have bd := (latticeDist_triangle z b c).trans (Nat.add_le_add_left
    (adjacent_latticeDist_le_one (adjacent_symm e)) _)
  exact ⟨a,b,ha,by omega,(v.mono (show _ ⊆ P.tiles ∩ insert b (boxAround z R)ᶜ from fun _ h => ⟨h.1,Or.inr h.2⟩)).tail e ⟨hb,Or.inl rfl⟩⟩

private theorem transit {c x : Site} (inner : t+r < latticeDist z c)
    (deep : innerBlock n z (R+3*r))
    (away : ∀ q ∈ boxAround z (R+3*r), 0 < q.2 ∧ q.2 < (n:ℤ))
    (wide : 3*m+1 ≤ r) (near : latticeDist z c ≤ R+2*r)
    (hx : x ∈ P.tiles) (xc : latticeDist c x ≤ 3*m) :
    Nonempty (ColorArmBundle (Fin 2)
      (fun _ => {v | ω v = !s} ∩ (boxAround c (3*m+1-1))ᶜ) c (3*m+1) r) := by
  have far {q : Site} {u : Bool} (face : face n s u q) : q ∉ boxAround c r := by
    have := latticeDist_triangle z c q
    have := face_far deep away face
    change ¬latticeDist c q ≤ r
    omega
  obtain ⟨U⟩ := two_arms_of_transit (U:=P.tiles) (by omega) wide P.path P.simple
    (fun _ h => h) (far P.low) (far P.high) ⟨x,hx,by simpa only [Nat.add_sub_cancel] using! xc⟩
  refine ⟨{ U with colored := ?_ }⟩
  intro i q hq
  obtain ⟨⟨hq,out⟩,inr⟩ := U.colored i hq
  refine ⟨⟨P.colour q hq ?_,out⟩,inr⟩
  have := latticeDist_triangle z q c
  rw [latticeDist_comm q c] at this
  have : latticeDist c q ≤ r := inr
  change ¬latticeDist z q ≤ t
  omega
end Forced

theorem exterior_separates (_tp : 0 < t) (inner : t+r < R)
    (deep : innerBlock n z (R+3*r))
    (away : ∀ q ∈ boxAround z (R+3*r), 0 < q.2 ∧ q.2 < (n:ℤ))
    (mp : 0 < m) (kp : 1 ≤ k) (wide : 3*m+1 ≤ r) (size : 2*R ≤ 160*k*m) :
    blockPivot (horizontalRect 0 0 n n) (boxAround z t) \
      (⋃ y ∈ cutGrid R m k, phaseEvent 2 (z+y) (3*m+1) r) ⊆ exterior n z R m := by
  rintro ω ⟨yes,clear⟩
  have np : 0 < n := by
    have := away z (by simp [boxAround,latticeDist_self])
    omega
  let P := fun s => Classical.choice (forced (s:=s) np yes)
  have sub : boxAround z R ⊆ boxAround z (R+3*r) :=
    fun _ h => le_trans h (Nat.le_add_right R _)
  choose a b wall rim path using fun s => (P s).cut (P (!s)) np (by omega : t < R)
    (fun _ h => deep _ (sub h)) (fun _ h => away _ (sub h))
  let U := fun s u => (P s).tiles ∩ insert (b s u) (boxAround z R)ᶜ
  have band (s u : Bool) {q : Site} (hq : q ∈ U s u) : R ≤ latticeDist z q := by
    rcases hq.2 with eq | out
    · rw [eq,rim]
    exact (lt_of_not_ge (show ¬latticeDist z q ≤ R from out)).le
  refine ⟨⟨U,a,b,wall,rim,fun s _ x hx => (P s).board x hx.1,
    fun s u q hq => (P s).colour q hq.1 (not_le.mpr (lt_of_lt_of_le (by omega) (band s u hq))),
    fun _ _ => inter_subset_right,path,?_⟩⟩
  intro s u v q hq edge x hx
  by_contra! close
  have dz : latticeDist 0 (q-z) = latticeDist z q := by simp [latticeDist]
  obtain ⟨y,hy,yd⟩ := cutGrid_cover size mp kp
    (show R ≤ latticeDist 0 (q-z)+m by rw [dz]; have := band s u hq; omega)
    (by rw [dz]; exact edge)
  have cq : latticeDist (z+y) q ≤ m := by
    simpa only [add_sub_cancel,add_comm z q,add_sub_cancel_right] using
      (show latticeDist (z+y) (z+(q-z)) ≤ m by rw [latticeDist_add_left]; exact yd)
  have low : t+r < latticeDist z (z+y) := by
    simpa only [add_zero,latticeDist_add_left] using
      (show t+r < latticeDist (z+0) (z+y) by rw [latticeDist_add_left]; exact inner.trans_le (cutGrid_far hy))
  have top : latticeDist z (z+y) ≤ R+2*r := by
    have := latticeDist_triangle z q (z+y)
    rw [latticeDist_comm q (z+y)] at this
    omega
  obtain ⟨I⟩ := (P s).transit low deep away wide top hq.1 (by omega)
  obtain ⟨J⟩ := (P (!s)).transit low deep away wide top hx.1
    (by have := latticeDist_triangle (z+y) q x; omega)
  apply clear
  apply mem_iUnion₂.mpr
  refine ⟨y,hy,?_⟩
  cases s
  · exact ⟨annularJoin (w:=ω) I J⟩
  exact ⟨annularJoin (w:=ω) J I⟩

#print axioms exterior_separates
end KiwiLean.R404.Triangular.Nolin.Gates
