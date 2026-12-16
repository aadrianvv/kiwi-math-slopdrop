import KiwiLean.R404.TriangularShortcutSeparator

/-! R404 SHORTCUTS §2. Follow the two opposite arcs of the checked
simple separator and trim at their first exit. This gives the two
genuinely closed and disjoint arms, rather than a separator loop
without arm witnesses. -/

noncomputable section

open Set Relation Function
open scoped Classical

namespace KiwiLean.R404.Triangular

namespace LatticeCycle

private def cv (C : LatticeCycle) (i : ℕ) : Site :=
  C.vertex (⟨i%(C.order+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (C.order+1)).castSucc

private theorem cv_period (C : LatticeCycle) (i : ℕ) : C.cv (i+(C.order+1)) = C.cv i := by
  unfold cv
  congr 2
  exact Fin.ext (Nat.add_mod_right _ _)

private theorem cv_range (C : LatticeCycle) (x : Site) :
    x ∈ C.vertices ↔ ∃ k < C.order+1, C.cv k = x := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨0,Nat.succ_pos _,?_⟩
      rw [C.closes]
      rfl
    · refine ⟨j.val,j.isLt,?_⟩
      unfold cv
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  · rintro ⟨k,_,rfl⟩
    exact ⟨_,rfl⟩

private theorem cv_mem (C : LatticeCycle) (k : ℕ) : C.cv k ∈ C.vertices := ⟨_,rfl⟩

private theorem cv_adjacent (C : LatticeCycle) (k : ℕ) :
    adjacent (C.cv k) (C.cv (k+1)) := by
  let n := C.order+1
  let j := k%n
  have hn : 0 < n := Nat.succ_pos _
  have hj : j < n := Nat.mod_lt _ hn
  have hmod : (k+1)%n = (j+1)%n := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod]
    simp only [j,Nat.mod_mod]
  let i : Fin (C.order+1) := ⟨j,hj⟩
  have he := C.edge i
  have hsource : C.cv k = C.vertex i.castSucc := rfl
  by_cases h : j+1 < n
  · have htarget : C.cv (k+1) = C.vertex i.succ := by
      unfold cv
      congr 1
      apply Fin.ext
      change (k+1)%n = j+1
      exact hmod.trans (Nat.mod_eq_of_lt h)
    simpa only [hsource,htarget] using he
  · have hLast : j+1 = n := by omega
    have hEnd : i.succ = Fin.last (C.order+1) := Fin.ext hLast
    have htarget : C.cv (k+1) = C.vertex 0 := by
      unfold cv
      congr 1
      apply Fin.ext
      change (k+1)%n = 0
      rw [hmod,hLast,Nat.mod_self]
    rw [hEnd,C.closes] at he
    simpa only [hsource,htarget] using he

private theorem cv_eq_of_same_period {C : LatticeCycle} {k a b : ℕ}
    (ha₁ : k ≤ a) (ha₂ : a < k+(C.order+1)) (hb₁ : k ≤ b) (hb₂ : b < k+(C.order+1))
    (h : C.cv a = C.cv b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb₁ hb₂ ha₁ ha₂ h.symm (by omega)).symm
  have he : a ≡ b [MOD C.order+1] :=
    congrArg Fin.val (C.simple (show C.cv a = C.cv b from h))
  by_contra hn
  have hdvd := (Nat.modEq_iff_dvd' hab).mp he
  have hh := Nat.le_of_dvd (show 0 < b-a by omega) hdvd
  omega

private theorem cv_walk_interval (C : LatticeCycle) {i j : ℕ} (hij : i ≤ j) :
    Walk (C.cv '' Icc i j) (C.cv i) (C.cv j) := by
  have h (k : ℕ) (hk : k ≤ j-i) : Walk (C.cv '' Icc i j) (C.cv i) (C.cv (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl (show C.cv i ∈ C.cv '' Icc i j from ⟨i,⟨le_rfl,hij⟩,rfl⟩)
    | succ k ih =>
      have hw := ih (by omega)
      have ht : C.cv (i+(k+1)) ∈ C.cv '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using C.cv_adjacent (i+k)) ht
  simpa only [Nat.add_sub_of_le hij] using h (j-i) le_rfl

end LatticeCycle

theorem walk_first_hit_radius_prefix {U : Set Site} {c x y : Site} {r : ℕ}
    (h : Walk U x y) (hx : x ∈ boxAround c r) (hy : y ∉ boxAround c r) :
    ∃ z, latticeDist c z = r ∧ Walk (U ∩ boxAround c r) x z := by
  rcases h.stay_or_first_exit hx with ht | ⟨u,v,hu,huv,_,hv⟩
  · exact (hy (Walk.target_mem ht).2).elim
  · have hU : latticeDist c u ≤ r := (Walk.target_mem hu).2
    have hV : r < latticeDist c v := lt_of_not_ge hv
    have H := (latticeDist_triangle c u v).trans
      (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one huv))
    exact ⟨u,by omega,hu⟩

def TwoClosedArms (ω : Config) (c : Site) (r t : ℕ) : Prop :=
  ∃ (U V : Set Site) (a b u v : Site), Disjoint U V ∧
    U ⊆ {x | ω x = false} ∩ boxAround c t ∧ V ⊆ {x | ω x = false} ∩ boxAround c t ∧
    a ∈ boxAround c r ∧ b ∈ boxAround c r ∧ latticeDist c u = t ∧ latticeDist c v = t ∧
    Walk U a u ∧ Walk V b v

theorem twoClosedArms_of_separator {ω : Config} {c : Site} {r t T : ℕ}
    (hr : r+1 ≤ t) (hT : t ≤ T) (C : LatticeCycle)
    (hNear : (C.vertices ∩ boxAround c r).Nonempty)
    (hFar : (C.vertices ∩ (boxAround c t)ᶜ).Nonempty)
    (hClosed : ∀ a ∈ C.vertices, a ∈ boxAround c T → ω a = false) :
    TwoClosedArms ω c (r+1) t := by
  obtain ⟨x,hxC,hx⟩ := hNear
  obtain ⟨y,hyC,hy⟩ := hFar
  obtain ⟨k,hk,hkX⟩ := (C.cv_range x).mp hxC
  obtain ⟨l₀,hl₀,hl₀Y⟩ := (C.cv_range y).mp hyC
  let n := C.order+1
  have hkl : k ≠ l₀ := by
    intro he
    rw [← he,hkX] at hl₀Y
    exact hy (show y ∈ boxAround c t from hl₀Y ▸ ((show latticeDist c x ≤ r from hx).trans (by omega)))
  obtain ⟨l,hkl₁,hkl₂,hlY⟩ : ∃ l, k < l ∧ l < k+n ∧ C.cv l = y := by
    by_cases h : k < l₀
    · exact ⟨l₀,h,by dsimp only [n]; omega,hl₀Y⟩
    · exact ⟨l₀+n,by dsimp only [n]; omega,by omega,
        (C.cv_period l₀).trans hl₀Y⟩
  let I := Icc (k+1) l
  let J := Icc l (k+n-1)
  let a := C.cv (k+1)
  let b := C.cv (k+n-1)
  have he₁ : adjacent x a := by
    simpa only [a,hkX] using C.cv_adjacent k
  have he₂ : adjacent x b := by
    have H := C.cv_adjacent (k+n-1)
    have h := show k+n-1+1 = k+n by dsimp only [n]; omega
    rw [h,C.cv_period,hkX] at H
    exact adjacent_symm H
  have ha : a ∈ boxAround c (r+1) := (latticeDist_triangle c x a).trans
    (Nat.add_le_add hx (adjacent_latticeDist_le_one he₁))
  have hb : b ∈ boxAround c (r+1) := (latticeDist_triangle c x b).trans
    (Nat.add_le_add hx (adjacent_latticeDist_le_one he₂))
  have hw₁ : Walk (C.cv '' I) a y := by
    simpa only [I,a,hlY] using C.cv_walk_interval (show k+1 ≤ l by omega)
  have hw₂ : Walk (C.cv '' J) b y := by
    simpa only [J,b,hlY] using (C.cv_walk_interval (show l ≤ k+n-1 by omega)).symm
  obtain ⟨u,hu,huW⟩ := walk_first_hit_radius_prefix hw₁ ((show latticeDist c a ≤ r+1 from ha).trans hr) hy
  obtain ⟨v,hv,hvW⟩ := walk_first_hit_radius_prefix hw₂ ((show latticeDist c b ≤ r+1 from hb).trans hr) hy
  refine ⟨(C.cv '' I) ∩ boxAround c t,(C.cv '' J) ∩ boxAround c t,a,b,u,v,?_,?_,?_,ha,hb,hu,hv,huW,hvW⟩
  · refine Set.disjoint_left.mpr ?_
    rintro w ⟨⟨i,hi,hiw⟩,hw⟩ ⟨⟨j,hj,hjw⟩,_⟩
    have he := LatticeCycle.cv_eq_of_same_period (k := k)
      (show k ≤ i from (Nat.le_succ k).trans hi.1) (hi.2.trans_lt hkl₂)
      (hkl₁.le.trans hj.1) (hj.2.trans_lt (by dsimp only [n]; omega)) (hiw.trans hjw.symm)
    have hEq : i = l := by
      have h₁ := hi.2
      have h₂ := hj.1
      omega
    rw [hEq,hlY] at hiw
    exact hy (hiw.symm ▸ hw)
  · rintro a' ⟨⟨j,_,rfl⟩,hj⟩
    exact ⟨hClosed _ (C.cv_mem _) ((show latticeDist c (C.cv j) ≤ t from hj).trans hT),hj⟩
  · rintro b' ⟨⟨j,_,rfl⟩,hj⟩
    exact ⟨hClosed _ (C.cv_mem _) ((show latticeDist c (C.cv j) ≤ t from hj).trans hT),hj⟩

theorem twoClosedArms_of_no_shortcut {ω : Config} {c x y x' y' : Site} {r t T : ℕ}
    (hr : r+1 ≤ t) (hT : t ≤ T)
    (hx : x ∈ boxAround c r) (hy : y ∈ boxAround c r)
    (hX : Walk (openSites ω ∩ boxAround c T) x x')
    (hY : Walk (openSites ω ∩ boxAround c T) y y')
    (hx' : x' ∉ boxAround c t) (hy' : y' ∉ boxAround c t)
    (hNo : ¬Walk (openSites ω ∩ boxAround c T) x y) :
    TwoClosedArms ω c (r+1) t := by
  obtain ⟨C,_,hNear,hFar,hClosed⟩ := exists_shortcut_separator_crossing_annulus hx hy hX hY hx' hy' hNo
  exact twoClosedArms_of_separator hr hT C hNear hFar hClosed

#print axioms twoClosedArms_of_no_shortcut

end KiwiLean.R404.Triangular
