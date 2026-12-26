import KiwiLean.R404.TriangularShortcutClosedArms
/-! An exact two-point alternative on any finite triangular board,
not only in concentric annuli. Failure of an allowed path produces a
SINGLE simple forbidden-site circuit separating the given tips; an
arbitrary disconnected cutset is not used. Only a one-neighbor collar
of the board is needed and all vertices of the cycle lie in that collar. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set
open scoped Classical
noncomputable section

private theorem from_isolated {U B:Set Site}
    (step:∀a∈U,∀b,adjacent a b → b∈B) {x y:Site}
    (hx:x∈U)(w:Walk (U∪Bᶜ) x y):Walk U x y:=by
  obtain ⟨_,walk⟩:=w
  induction walk with
  | refl => exact Walk.refl hx
  | tail _ e ih => exact ih.tail e.1 (e.2.elim id
      (fun outside=>(outside (step _ ih.target_mem _ e.1)).elim))

theorem bounded_simple_separator {U B:Set Site} (bounded:B.Finite)
    (sub:U⊆B)(step:∀a∈U,∀b,adjacent a b→b∈B){x y:Site}(hx:x∈U)(hy:y∈U):
    (¬Walk U x y) ↔ ∃C:LatticeCycle,y∉C.inside x ∧ C.vertices⊆B\U:=by
  constructor
  · intro no
    let c:Site:=(max x.1 y.1+1,0)
    let r:=bounded.toFinset.sup (latticeDist c)
    have within {z:Site}(inside:z∈B): latticeDist c z≤r:=
      Finset.le_sup (f:=latticeDist c) (bounded.mem_toFinset.mpr inside)
    have x0:x∉boxAround c 0:=by
      rw [boxAround_eq_prod]
      rintro ⟨⟨m,_⟩,_⟩
      change max x.1 y.1+1-(0:ℕ)≤x.1 at m
      omega
    have y0:y∉boxAround c 0:=by
      rw [boxAround_eq_prod]
      rintro ⟨⟨m,_⟩,_⟩
      change max x.1 y.1+1-(0:ℕ)≤y.1 at m
      omega
    let ω:Config:=fun z=>decide (z∈U∪Bᶜ)
    have op:openSites ω=U∪Bᶜ:=by ext z;simp[openSites,ω]
    have atTip (z:Site)(hz:z∈U): z∈openSites ω∩boxAround c (r+1):=by
      rw [op]
      exact ⟨Or.inl hz,(within (sub hz)).trans (Nat.le_succ _)⟩
    have noBig:¬Walk (openSites ω∩boxAround c (r+1)) x y:=by
      rw [op]
      intro w
      exact no (from_isolated step hx (w.mono inter_subset_left))
    obtain ⟨C,separate,⟨v,cv,near⟩,_,all⟩:=exists_shortcut_separator_crossing_annulus
      (show x∈boxAround c r from within (sub hx)) (show y∈boxAround c r from within (sub hy))
      (Walk.refl (atTip x hx)) (Walk.refl (atTip y hy)) x0 y0 noBig
    have localWhite {z:Site}(cz:z∈C.vertices)(d:z∈boxAround c (r+1)):z∈B\U:=by
      have h:z∉U∪Bᶜ:=of_decide_eq_false (all z cz d)
      exact ⟨by by_contra out;exact h (Or.inr out),fun uz=>h (Or.inl uz)⟩
    refine ⟨C,separate,?_⟩
    intro z cz
    by_cases small:z∈boxAround c (r+1)
    · exact localWhite cz small
    have vn:v∈boxAround c (r+1):=(show latticeDist c v≤r from near).trans (Nat.le_succ _)
    obtain ⟨w,dist,part⟩:=walk_first_hit_radius_prefix (C.walk_vertices cv cz) vn small
    have wB:=(localWhite part.target_mem.1 part.target_mem.2).1
    have bad:=within wB
    omega
  rintro ⟨C,sep,white⟩ path
  have off:Disjoint U C.vertices:=disjoint_left.mpr fun _ u c=>(white c).2 u
  exact sep (C.inside_of_walk_disjoint_vertices (C.center_mem_inside (fun v=>(white v).2 hx)) path off)

#print axioms bounded_simple_separator
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

