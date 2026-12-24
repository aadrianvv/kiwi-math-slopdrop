import KiwiLean.R418.FiniteSupportEscape

/-!
# From a finite support to an isolated swap

Two permutations whose supports meet only in a single moved point
give a three-cycle by taking a commutator. Varying the third point
and taking a second commutator gives an isolated swap on any prescribed
finite test. In a closed reduced action this is impossible.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset

variable {α : Type*} {G : Subgroup (Equiv.Perm α)}

private theorem cycle {x : α} (g h : G) (gx : g.val x ≠ x) (hx : h.val x ≠ x)
    (apart : ∀ a, g.val a ≠ a → h.val a ≠ a → a = x) :
    ∃ c : G, c.val x = g.val x ∧ c.val (g.val x) = h.val x ∧
      ∀ a, a ≠ x → a ≠ g.val x → a ≠ h.val x → c.val a = a := by
  let c := g*h*(h*g)⁻¹
  have act (a : α) : c.val (h.val (g.val a)) = g.val (h.val a) := by
    change (g*h).val ((h*g).val.symm ((h*g).val a)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have gh (a : α) (ne : h.val a ≠ a) (off : a ≠ x) : g.val a = a :=
    Classical.byContradiction fun no => off (apart a no ne)
  have hg (a : α) (ne : g.val a ≠ a) (off : a ≠ x) : h.val a = a :=
    Classical.byContradiction fun no => off (apart a ne no)
  have hgi := hg (g.val x) (fun e => gx (g.val.injective e)) gx
  have ghi := gh (h.val x) (fun e => hx (h.val.injective e)) hx
  refine ⟨c,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := h.val.surjective x
    have ne : a ≠ x := fun e => hx (e ▸ ha)
    have ga := gh a (fun e => ne (e.symm.trans ha)) ne
    simpa only [ga,ha] using act a
  · have perm := act x
    rw [hgi,ghi] at perm
    exact perm
  · intro a ax ag ah
    obtain ⟨b,hb⟩ := h.val.surjective a
    obtain ⟨t,ht⟩ := g.val.surjective b
    have val := act t
    rw [ht,hb] at val
    have bx : b ≠ x := fun e => ah (hb.symm.trans (congrArg h.val e))
    by_cases gt : g.val t = t
    · have eq : t = b := gt.symm.trans ht
      rw [eq,hb] at val
      by_cases ha : h.val a = a
      · have ba : b = a := h.val.injective (hb.trans ha.symm)
        rw [ba] at eq
        rw [← eq,gt] at val
        exact eq ▸ val
      · exact val.trans (gh a ha ax)
    · have tx : t ≠ x := by
        intro e
        have bg : b = g.val x := ht.symm.trans (congrArg g.val e)
        exact ag (hb.symm.trans ((congrArg h.val bg).trans hgi))
      have fb := hg b (fun e => gt (ht.trans (g.val.injective (e.trans ht.symm)))) bx
      rw [hg t gt tx,ht,← fb,hb] at val
      exact val

private theorem swap_of_cycles (closed : finiteAgreementClosure G = G) (x y : α) (ne : x ≠ y)
    (many : ∀ D : Finset α, ∃ (z : α) (c : G), z ∉ D ∧ c.val x = y ∧
      c.val y = z ∧ ∀ a, a ≠ x → a ≠ y → a ≠ z → c.val a = a) : SwapPair G x y := by
  classical
  rw [swap_pair_iff,← closed]
  intro D
  obtain ⟨z,c,off,cx,cy,cf⟩ := many (insert x (insert y D))
  obtain ⟨w,e,out,ex,ey,ef⟩ := many (insert z (insert x (insert y D)))
  simp only [mem_insert,not_or] at off out
  have ez := ef z off.1 off.2.1 (Ne.symm out.1)
  have cw := cf w out.2.1 out.2.2.1 out.1
  let p := c*e*(e*c)⁻¹
  have act (a : α) : p.val (e.val (c.val a)) = c.val (e.val a) := by
    change (c*e).val ((e*c).val.symm ((e*c).val a)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have closeCycle (a : α) (h : G) (first : h.val x = y) (second : h.val y = a)
      (fixed : ∀ t, t ≠ x → t ≠ y → t ≠ a → h.val t = t) (ax : a ≠ x) : h.val a = x := by
    obtain ⟨t,ht⟩ := h.val.surjective x
    have tx : t ≠ x := fun eq => ne (ht.symm.trans ((congrArg h.val eq).trans first))
    have ty : t ≠ y := fun eq => ax (second.symm.trans ((congrArg h.val eq.symm).trans ht))
    by_cases ta : t = a
    · exact ta ▸ ht
    · exact (tx ((fixed t tx ty ta).symm.trans ht)).elim
  have cz := closeCycle z c cx cy cf off.1
  have ew := closeCycle w e ex ey ef out.2.1
  refine ⟨p.val,p.property,fun a ha => ?_⟩
  by_cases ax : a = x
  · subst a
    rw [Equiv.swap_apply_left]
    simpa only [cw,ew,cx] using act w
  by_cases ay : a = y
  · subst a
    rw [Equiv.swap_apply_right]
    simpa only [cz,ex,ez] using act z
  have ca := cf a ax ay (fun eq => off.2.2 (eq ▸ ha))
  have ea := ef a ax ay (fun eq => out.2.2.2 (eq ▸ ha))
  rw [Equiv.swap_apply_of_ne_of_ne ax ay]
  simpa only [ca,ea] using act a

theorem no_finite_support (closed : finiteAgreementClosure G = G) (red : Reduced G)
    (u : G) (small : {a | u.val a ≠ a}.Finite) (a : α) : u.val a = a := by
  classical
  by_contra moved
  let S := small.toFinset
  have mem (t : α) : t ∈ S ↔ u.val t ≠ t := small.mem_toFinset
  obtain ⟨x,hx,avoid⟩ := isolate red (show S.Nonempty from ⟨a,(mem a).mpr moved⟩)
  have ux := (mem x).mp hx
  have target : u.val x ∈ S := (mem _).mpr (fun e => ux (u.val.injective e))
  apply ux
  symm
  apply red.1
  apply swap_of_cycles closed x _ (Ne.symm ux)
  intro D
  obtain ⟨g,gx,off⟩ := avoid (D ∪ S)
  let v := g*u*g⁻¹
  have val (t : α) : v.val t = g.val (u.val (g.val.symm t)) := rfl
  have vx : v.val x = g.val (u.val x) := by
    rw [val,g.val.symm_apply_eq.mpr gx.symm]
  have outside : v.val x ∉ D := by
    rw [vx]
    exact fun h => off _ target ux (mem_union_left _ h)
  have nonzero : v.val x ≠ x := by
    rw [vx]
    exact fun e => ux (g.val.injective (e.trans gx.symm))
  have apart (t : α) (ut : u.val t ≠ t) (vt : v.val t ≠ t) : t = x := by
    have inS : g.val.symm t ∈ S := by
      apply (mem _).mpr
      intro fix
      apply vt
      rw [val,fix,g.val.apply_symm_apply]
    by_contra ne
    have miss : g.val.symm t ≠ x := fun e => ne ((g.val.symm_apply_eq.mp e).trans gx)
    have h := off _ inS miss
    rw [g.val.apply_symm_apply] at h
    exact h (mem_union_right _ ((mem t).mpr ut))
  obtain ⟨c,cx,cy,cf⟩ := cycle u v ux nonzero apart
  exact ⟨v.val x,c,outside,cx,cy,cf⟩

#print axioms no_finite_support

end KiwiLean.R418.CanonicalLayers
