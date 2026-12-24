import KiwiLean.R404.FiveAngular

/-! Route five ordered points towards the outer and inner ports. The two
positive horizontal arms need space outside, but can coalesce inside. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Nolin.Gates

private def key (h r : ℤ) : Fin 5 → ℤ := ![r,3*r-h,3*r+h,5*r,7*r]

private theorem bounds {h r : ℕ} (hr : h ≤ r) (i : Fin 5) :
    0 ≤ key h r i ∧ key h r i ≤ 16*(r:ℤ) := by
  fin_cases i <;> norm_num [key] <;> omega

private theorem outer_gap {h r : ℕ} (hr : 6*h ≤ r) {i j : Fin 5} (ij : i < j) :
    key h r i + 2*h ≤ key h r j ∧ key h r j + 2*h ≤ key h r i + 8*(r:ℤ) := by
  fin_cases i <;> fin_cases j <;> norm_num [key] at * <;> omega

private theorem inner_gap (r : ℕ) {i j : Fin 5} (ij : i < j) (ne : kind i ≠ kind j) :
    key 0 r i + 2*r ≤ key 0 r j ∧ key 0 r j + 2*r ≤ key 0 r i + 8*(r:ℤ) := by
  fin_cases i <;> fin_cases j <;> norm_num [key,kind] at * <;> omega

private theorem port_eq {h r : ℕ} (hr : h ≤ r) (i : Fin 5) :
    cyclic r (key h r i) = orientSite (!(kind i)) (corner i)
      ((r:ℤ),if i = 1 then -(h:ℤ) else if i = 2 then (h:ℤ) else 0) := by
  apply Prod.ext <;> fin_cases i <;> norm_num [key,kind,corner,cyclic,orientSite,rimAt] <;>
    split_ifs <;> (try dsimp only) <;> omega

private theorem port_speed (h : ℕ) {r s : ℕ} (rs : r ≤ s) (i : Fin 5) :
    latticeDist (cyclic r (key h r i)) (cyclic s (key h s i)) ≤ 64*(s-r) := by
  apply cyclic_lip rs <;> fin_cases i <;> norm_num [key] <;> omega

theorem outside {Q m : ℕ} {x : Fin 5 → Site} (A : Layout Q m x) (qp : 1 ≤ Q) (mq : m ≤ Q) :
    Nonempty (Outside Q m x) := by
  let B (i : Fin 5) := key Q (↑(6*Q : ℕ)) i
  have pq : Q < 6*Q := by omega
  have boundsB (i) : 0 ≤ B i ∧ B i ≤ 16*(↑(6*Q : ℕ) : ℤ) :=
    bounds (show Q ≤ 6*Q by omega) i
  let f (i : Fin 5) (r : ℕ) :=
    if r ≤ 6*Q then ray Q (6*Q) (A.key i) (B i) r else cyclic r (key Q r i)
  have near (i) {r} (le : r ≤ 6*Q) : f i r = ray Q (6*Q) (A.key i) (B i) r :=
    ite_eq_left le
  have far (i) {r} (ge : 6*Q ≤ r) : f i r = cyclic r (key Q r i) := by
    rcases ge.eq_or_lt with rfl|u
    · rw [near i le_rfl,ray_finish pq]
    exact ite_eq_right u.not_ge
  have early (i) {r s : ℕ} (rs : r ≤ s) (sq : s ≤ 6*Q) :
      latticeDist (f i r) (f i s) ≤ 64*(s-r) := by
    rw [near i (rs.trans sq),near i sq]
    have := A.bounds i
    have := boundsB i
    apply ray_speed pq rs <;> omega
  have late (i) {r s : ℕ} (rs : r ≤ s) (qr : 6*Q ≤ r) :
      latticeDist (f i r) (f i s) ≤ 64*(s-r) := by
    rw [far i qr,far i (qr.trans rs)]
    exact port_speed Q rs i
  have gap {i j} (ij : i < j) {r : ℕ} (qr : Q ≤ r) :
      m ≤ latticeDist (f i r) (f j r) := by
    rcases le_total r (6*Q) with l|g
    · rw [near i l,near j l]
      apply ray_gap pq (A.bounds i) (boundsB i) (A.bounds j) (boundsB j) qr l (A.gap i j ij)
      have := outer_gap (show 6*Q ≤ 6*Q by omega) ij
      unfold B
      omega
    rw [far i g,far j g]
    exact mq.trans (cyclic_gap (bounds (by omega : Q ≤ r) i).1
      (bounds (by omega : Q ≤ r) j).2 (outer_gap g ij))
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [near i pq.le,ray_start pq,A.loc]
  · intro i r qr
    rcases le_total r (6*Q) with l|g
    · rw [near i l]
      exact cyclic_dist (angular_bound pq (A.bounds i) (boundsB i) qr l)
    rw [far i g]
    exact cyclic_dist (bounds (by omega : Q ≤ r) i)
  · intro i r s _ rs
    rcases le_total s (6*Q) with l|g
    · exact early i rs l
    rcases le_total (6*Q) r with u|v
    · exact late i rs u
    have := latticeDist_triangle (f i r) (f i (6*Q)) (f i s)
    have := early i v le_rfl
    have := late i g le_rfl
    omega
  · intro i j ij r qr
    rcases lt_or_gt_of_ne ij with u|v
    · exact gap u qr
    rw [latticeDist_comm]
    exact gap v qr
  · intro i r g
    rw [far i g,port_eq (by omega : Q ≤ r)]

theorem inside {R m : ℕ} {x : Fin 5 → Site} (A : Layout (4*R) m x) (rp : 1 ≤ R) (mr : m ≤ R) :
    Nonempty (Inside R m x) := by
  have pq : R < 4*R := by omega
  have boundsB := bounds (Nat.zero_le R)
  let f (i : Fin 5) (r : ℕ) :=
    if R ≤ r then ray R (4*R) (key (↑(0:ℕ)) R i) (A.key i) r else cyclic r (key 0 r i)
  have far (i) {r} (le : R ≤ r) : f i r = ray R (4*R) (key (↑(0:ℕ)) R i) (A.key i) r :=
    ite_eq_left le
  have near (i) {r} (ge : r ≤ R) : f i r = cyclic r (key 0 r i) := by
    rcases ge.eq_or_lt with rfl|u
    · rw [far i le_rfl,ray_start pq,Nat.cast_zero]
    exact ite_eq_right u.not_ge
  have late (i) {r s : ℕ} (rs : r ≤ s) (qr : R ≤ r) :
      latticeDist (f i r) (f i s) ≤ 64*(s-r) := by
    rw [far i qr,far i (qr.trans rs)]
    have := A.bounds i
    have := boundsB i
    apply ray_speed pq rs <;> omega
  have early (i) {r s : ℕ} (rs : r ≤ s) (sq : s ≤ R) :
      latticeDist (f i r) (f i s) ≤ 64*(s-r) := by
    rw [near i (rs.trans sq),near i sq]
    exact port_speed 0 rs i
  have gap {i j} (ij : i < j) (ne : kind i ≠ kind j) {r : ℕ} (qr : R ≤ r) (l : r ≤ 4*R) :
      m ≤ latticeDist (f i r) (f j r) := by
    rw [far i qr,far j qr]
    apply ray_gap pq (boundsB i) (A.bounds i) (boundsB j) (A.bounds j) qr l _ (A.gap i j ij)
    have := inner_gap R ij ne
    simp only [Nat.cast_zero]
    omega
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [far i pq.le,ray_finish pq,A.loc]
  · intro i r l
    rcases le_total R r with qr|g
    · rw [far i qr]
      exact cyclic_dist (angular_bound pq (boundsB i) (A.bounds i) qr l)
    rw [near i g]
    exact cyclic_dist (bounds (Nat.zero_le r) i)
  · intro i r s rs _
    rcases le_total s R with l|g
    · exact early i rs l
    rcases le_total R r with u|v
    · exact late i rs u
    have := latticeDist_triangle (f i r) (f i R) (f i s)
    have := early i v le_rfl
    have := late i g le_rfl
    omega
  · intro i j ij r qr l
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ij (congrArg kind e)) with u|v
    · exact gap u ij qr l
    rw [latticeDist_comm]
    exact gap v ij.symm qr l
  · intro i r g
    rw [near i g]
    simpa using port_eq (Nat.zero_le r) i

#print axioms outside
#print axioms inside
end KiwiLean.R404.Triangular.Five
