import KiwiLean.R404.ExteriorOrder
import KiwiLean.R404.ExteriorPatch

/-! Four paths on the square mesh go from the outer contacts to
cardinal directions at half the radius. The remainder is straight.
Only opposite colours have to be kept apart. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Clock
open scoped Classical

structure InwardCurves (z : Site) (R m h : ℕ) (u : Bool → Bool → Site) where
  arc : Bool → Bool → ℕ → Site
  slot : Bool → Bool → Bool
  start : ∀ s t, latticeDist (u s t) (arc s t (2*R)) ≤ h
  radial : ∀ s t, ∀ r : ℕ, r ≤ 2*R → latticeDist z (arc s t r) = r
  speed : ∀ s t, ∀ r q : ℕ, r ≤ q → q ≤ 2*R → latticeDist (arc s t r) (arc s t q) ≤ 27*(q-r)
  space : ∀ t t', ∀ r : ℕ, R ≤ r → r ≤ 2*R → m ≤ latticeDist (arc false t r) (arc true t' r)
  finish : ∀ s t, ∀ r : ℕ, r ≤ R → arc s t r = z + orientSite s (slot s t) ((r:ℤ),0)

variable {n R m h : ℕ} {z : Site} {ω : Config} {u : Bool → Bool → Site}

private def inward (R : ℕ) (c : Bool) (i : Fin 4) (x : Site) (r : ℕ) : ℤ :=
  if R ≤ r then lerp R (port c i R) (rimKey (2*R) x) ((r:ℤ)-R)
  else port c i r

private theorem inward_range (rp : 1 ≤ R) {c : Bool} {i : Fin 4} {x : Site}
    (hx : latticeDist 0 x = 2*R) {r : ℕ} (hi : r ≤ 2*R) :
    0 ≤ inward R c i x r ∧ inward R c i x r ≤ 10*(r:ℤ) := by
  unfold inward
  split
  · have a := port_range c i (Int.natCast_nonneg R)
    have b := rim_bounds (by omega) hx
    have low := lerp_mono (by omega : 0 < (R:ℤ)) (by omega : 0 ≤ (r:ℤ)-R) (by omega) a.1 b.1
    have high := lerp_mono (by omega : 0 < (R:ℤ)) (by omega : 0 ≤ (r:ℤ)-R) (by omega)
      (show port c i R ≤ 0+10*(R:ℤ) by omega)
      (show rimKey (2*R) x ≤ 0+10*(R:ℤ)+10*R by omega)
    rw [lerp_shift (by omega : 0 < (R:ℤ))] at high
    rw [show lerp R 0 0 ((r:ℤ)-R) = 0 by simp [lerp]] at high low
    omega
  have := port_range c i (Int.natCast_nonneg r)
  omega

private theorem inward_inner (rp : 1 ≤ R) (c : Bool) (i : Fin 4) (x : Site)
    {r : ℕ} (le : r ≤ R) : inward R c i x r = port c i r := by
  unfold inward
  split
  · rw [show r = R by omega,sub_self,(lerp_ends (by omega : 0 < (R:ℤ)) _ _).1]
  rfl

private theorem inward_end (rp : 1 ≤ R) (c : Bool) (i : Fin 4) {x : Site}
    (hx : latticeDist 0 x = 2*R) : rimAt (↑(2*R:ℕ)) (inward R c i x (2*R)) = x := by
  unfold inward
  rw [ite_eq_left (show R ≤ 2*R by omega),show ((2*R:ℕ):ℤ)-R = R by omega,
    (lerp_ends (by omega : 0 < (R:ℤ)) _ _).2,rimAt_key hx]

private theorem inward_speed (rp : 1 ≤ R) (c : Bool) (i : Fin 4) {x : Site}
    (hx : latticeDist 0 x = 2*R) {r q : ℕ} (le : r ≤ q) :
    latticeDist (rimAt r (inward R c i x r)) (rimAt q (inward R c i x q)) ≤ 27*(q-r) := by
  have small {a b : ℕ} (ab : a ≤ b) (br : b ≤ R) :
      inward R c i x a - inward R c i x b ≤ 18*((b:ℤ)-a) ∧
        inward R c i x b - inward R c i x a ≤ 18*((b:ℤ)-a) := by
    rw [inward_inner rp _ _ _ (ab.trans br),inward_inner rp _ _ _ br]
    have p := port_range c i (by omega : 0 ≤ (b:ℤ)-a)
    rw [show port c i ((b:ℤ)-a) = port c i b - port c i a by unfold port; ring] at p
    omega
  have big {a b : ℕ} (ra : R ≤ a) (ab : a ≤ b) :
      inward R c i x a - inward R c i x b ≤ 18*((b:ℤ)-a) ∧
        inward R c i x b - inward R c i x a ≤ 18*((b:ℤ)-a) := by
    have p := port_range c i (Int.natCast_nonneg R)
    have xk := rim_bounds (by omega) hx
    have pay := lerp_lip (a:=port c i R) (b:=rimKey (2*R) x) (by omega : 0 < (R:ℤ))
      (by omega : (a:ℤ)-R ≤ (b:ℤ)-R) (by omega) (by omega)
    unfold inward
    rw [ite_eq_left ra,ite_eq_left (ra.trans ab)]
    omega
  have lip : inward R c i x r - inward R c i x q ≤ 18*((q:ℤ)-r) ∧
        inward R c i x q - inward R c i x r ≤ 18*((q:ℤ)-r) := by
    rcases le_total R r with lr|lr
    · exact big lr le
    rcases le_total q R with lq|lq
    · exact small le lq
    have := small lr le_rfl
    have := big le_rfl lq
    omega
  have := rimAt_lip (Int.natCast_nonneg r) (by omega : (r:ℤ) ≤ q) lip.2 lip.1
  omega

private theorem inward_gap (rp : 1 ≤ R) (mr : m ≤ R) (c : Bool) {i j : Fin 4} (ij : i < j)
    {x y : Site} (hx : latticeDist 0 x = 2*R) (hy : latticeDist 0 y = 2*R)
    (far : 2*m < latticeDist x y) (le : rimKey (2*R) x ≤ rimKey (2*R) y)
    {r : ℕ} (lo : R ≤ r) (hi : r ≤ 2*R) :
    m ≤ latticeDist (rimAt r (inward R c i x r)) (rimAt r (inward R c j y r)) := by
  apply rimAt_gap (inward_range rp hx hi).1 (inward_range rp hy hi).2
  all_goals
    have a := port_gap c ij (Int.natCast_nonneg R)
    have b := rimKey_gap hx hy far le
    have H := lerp_gap (a:=port c i R) (b:=rimKey (2*R) x) (c:=port c j R)
      (d:=rimKey (2*R) y) (m:=(m:ℤ)) (by omega : 0 < (R:ℤ))
      (by omega : 0 ≤ (r:ℤ)-R) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold inward
    rw [ite_eq_left lo,ite_eq_left lo]
    omega

private theorem exists_slot (c s : Bool) (i : Fin 4) (color : (!s) = parityColor c i) :
    ∃ t, rank c s t = i := by
  cases c <;> cases s <;> fin_cases i <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction

theorem anchored_curves (np : 0 < n) (rp : 1 ≤ R) (mr : m ≤ R)
    (board : boxAround z (2*R) ⊆ axisRectangle 0 0 n n)
    (yes : ω ∈ anchored n z (2*R) m h u) : Nonempty (InwardCurves z R m h u) := by
  obtain ⟨A,near⟩ := yes
  obtain ⟨f,order,c,colors⟩ := A.ordering np (by omega) board
  let idx := fun s t => f.symm (s,t)
  have col (s t : Bool) : (!s) = parityColor c (idx s t) := by
    simpa only [idx,Equiv.apply_symm_apply] using colors (idx s t)
  choose slot rankSlot using fun s t => exists_slot c s (idx s t) (col s t)
  let arc := fun s t (r : ℕ) => z + rimAt r (inward R c (idx s t) (A.contact (s,t)) r)
  refine ⟨⟨arc,slot,?_,?_,?_,?_,?_⟩⟩
  · intro s t
    unfold arc
    rw [inward_end rp c _ (A.radius _),Exterior.contact,add_sub_cancel]
    exact near s t
  · intro s t r hi
    have dist := inward_range (c:=c) (i:=idx s t) rp (A.radius (s,t)) hi
    unfold arc
    rw [show ∀ x : Site, latticeDist z (z+x) = latticeDist 0 x by intro x; simp [latticeDist]]
    exact Int.ofNat_inj.mp (rimAt_dist dist.1 dist.2)
  · intro s t r q rq _
    unfold arc
    rw [latticeDist_add_left]
    exact inward_speed rp c _ (A.radius _) rq
  · intro t t' r lo hi
    have far := A.gap (i:=(false,t)) (j:=(true,t')) (by simp)
    have ne : idx false t ≠ idx true t' := f.symm.injective.ne (by simp)
    unfold arc
    rw [latticeDist_add_left]
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact inward_gap rp mr c lt (A.radius _) (A.radius _) far
        (by simpa only [idx,Equiv.apply_symm_apply] using order lt.le) lo hi
    rw [latticeDist_comm]
    exact inward_gap rp mr c lt (A.radius _) (A.radius _) (by rwa [latticeDist_comm])
      (by simpa only [idx,Equiv.apply_symm_apply] using order lt.le) lo hi
  intro s t r le
  unfold arc
  rw [inward_inner rp _ _ _ le,← rankSlot s t,port_site _ _ _ (Int.natCast_nonneg _)]

#print axioms anchored_curves
end KiwiLean.R404.Triangular.Nolin.Gates
