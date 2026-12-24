import KiwiLean.R404.CutoffFan

/-! # Replacing punctures by disks inside a protected frame -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set Function ArmMenger Pivotal

variable {u : Config} {r t : ℕ} {x y i : Site}

private theorem port_or_shell (wide : r < t) (rim : latticeDist 0 x = t)
    (W : Walk (patchSites t u true) x y) :
    Walk (shellSites r t u true) x y ∨ ∃ P : Passage u r t true, P.tip = x := by
  let D := (boxAround 0 r)ᶜ
  have far : x ∈ D := by change ¬latticeDist 0 x ≤ r;omega
  rcases W.stay_or_first_exit far with stay | ⟨v,z,p,adj,_,inside⟩
  · exact Or.inl stay
  have l1 : latticeDist 0 z ≤ r := not_not.mp inside
  have l2 : ¬latticeDist 0 v ≤ r := p.target_mem.2
  have l3 := (latticeDist_triangle 0 z v).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm adj)))
  exact Or.inr ⟨⟨v,x,by omega,rim,p.symm⟩,rfl⟩

theorem punctured (wide : r+1 < t) (arms : physicalArms 0 t u)
    (safe : u ∉ phaseEvent 3 0 (r+1) t)
    (rx : latticeDist 0 x = t) (ry : latticeDist 0 y = t)
    (W : Walk (patchSites t u true) x y) : Walk (shellSites r t u true) x y := by
  obtain ⟨A,loc⟩ := (at_origin t u).mp arms
  obtain ⟨F⟩ := make_fan wide A loc
  rcases port_or_shell (by omega : r < t) rx W with h|⟨P,px⟩
  · exact h
  rcases port_or_shell (by omega : r < t) ry W.symm with h|⟨Q,qy⟩
  · exact h.symm
  rw [← px,← qy] at W ⊢
  exact F.bypass P Q safe W

theorem erase_disk {D : Set Site} (wide : r+1 < t) (arms : physicalArms i t u)
    (safe : shiftConfig i u ∉ phaseEvent 3 0 (r+1) t)
    (agree : ∀ z ∈ boxAround i t, z ∈ D ↔ z ≠ i ∧ u z = true)
    (hx : t ≤ latticeDist i x) (hy : t ≤ latticeDist i y) :
    Walk D x y ↔ Walk (D \ boxAround i r) x y := by
  apply exterior_replacement (z:=i) (t:=t) ?_ ?_ hx hy
  · intro z far
    exact ⟨fun h => ⟨h,by change ¬latticeDist i z ≤ r;omega⟩,And.left⟩
  intro a b ha hb
  refine ⟨fun path => ?_,?_⟩
  swap
  · intro path
    apply path.mono
    exact fun _ h => ⟨h.1.1,h.2⟩
  rw [shifted_walk _ i] at path ⊢
  have tr (z : Site) : latticeDist 0 (-i+z) = latticeDist i z := by
    rw [←origin_dist_moved i,add_neg_cancel_left]
  have sub : (fun v => i+v) ⁻¹' (D ∩ boxAround i t) ⊆ patchSites t (shiftConfig i u) true := by
    rintro z ⟨h,loc⟩
    obtain ⟨ne,col⟩ := (agree _ loc).mp h
    exact ⟨(origin_dist_moved i z).symm.trans_le loc,
      fun eq => ne (by simp [eq]),col⟩
  have four : physicalArms 0 t (shiftConfig i u) :=
    (physical_shift i 0 t u).mp (by simpa only [add_zero] using arms)
  have bypass := punctured wide four safe ((tr a).trans ha) ((tr b).trans hb) (path.mono sub)
  apply bypass.mono
  rintro z ⟨⟨loc,ne,col⟩,far⟩
  have m : i+z ∈ boxAround i t := (origin_dist_moved i z).trans_le loc
  refine ⟨⟨(agree _ m).mpr ⟨?_,col⟩,fun h => far ((origin_dist_moved i z).symm.trans_le h)⟩,m⟩
  exact fun eq => ne (add_left_cancel (eq.trans (add_zero _).symm))

#print axioms erase_disk
end KiwiLean.R404.Triangular.GPSLocal
