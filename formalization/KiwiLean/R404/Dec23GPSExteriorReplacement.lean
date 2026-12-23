import KiwiLean.R404.TriangularReservoirScale

/-! Local-to-global replacement through a lattice collar. Two site sets
that agree at and outside the collar and give the same connections
between all of its rim vertices give the same walks between all exterior
vertices, even for walks making arbitrarily many random excursions. -/
noncomputable section
open Real Set Relation
namespace KiwiLean.R404.Triangular.GPSLocal

private theorem exterior_lift {U V:Set Site} {z x y:Site} {t:ℕ}
    (outside:∀v,t≤latticeDist z v→v∈U→v∈V)
    (rim:∀a b,latticeDist z a=t→latticeDist z b=t→
      Walk (U∩boxAround z t) a b→Walk (V∩boxAround z t) a b)
    (hx:t≤latticeDist z x) (hy:t≤latticeDist z y) (W:Walk U x y) : Walk V x y := by
  let state (v:Site):=v∈U ∧ (t≤latticeDist z v → Walk V x v) ∧
    (latticeDist z v<t→∃a:Site,latticeDist z a=t ∧ Walk V x a ∧ Walk (U∩boxAround z t) a v)
  have carry (v:Site) (p:ReflTransGen (fun a b=>adjacent a b ∧ b∈U) x v) : state v := by
    induction p with
    | refl => exact ⟨W.1,fun _=>Walk.refl (outside _ hx W.1),
        fun inside=>(hx.not_gt inside).elim⟩
    | @tail a b _ step ih =>
      have ab:=(latticeDist_triangle z a b).trans (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one step.1))
      have ba:=(latticeDist_triangle z b a).trans (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm step.1)))
      refine ⟨step.2,?_,?_⟩
      · intro be
        by_cases ae:t≤latticeDist z a
        · exact (ih.2.1 ae).tail step.1 (outside _ be step.2)
        · obtain ⟨last,hL,done,trail⟩:=ih.2.2 (lt_of_not_ge ae)
          have bR:latticeDist z b=t:=by omega
          exact done.trans ((rim last b hL bR (trail.tail step.1 ⟨step.2,bR.le⟩)).mono inter_subset_left)
      · intro bi
        by_cases ae:t≤latticeDist z a
        · have atR:latticeDist z a=t:=by omega
          have base:Walk (U∩boxAround z t) a a:=Walk.refl (U:=U∩boxAround z t) ⟨ih.1,atR.le⟩
          exact ⟨a,atR,ih.2.1 ae,base.tail step.1 ⟨step.2,bi.le⟩⟩
        · obtain ⟨last,hL,done,trail⟩:=ih.2.2 (lt_of_not_ge ae)
          exact ⟨last,hL,done,trail.tail step.1 ⟨step.2,bi.le⟩⟩
  exact (carry y W.2).2.1 hy

theorem exterior_replacement {U V:Set Site} {z x y:Site} {t:ℕ}
    (outside:∀v,t≤latticeDist z v→(v∈U↔v∈V))
    (rim:∀a b,latticeDist z a=t→latticeDist z b=t→
      (Walk (U∩boxAround z t) a b↔Walk (V∩boxAround z t) a b))
    (hx:t≤latticeDist z x) (hy:t≤latticeDist z y) : Walk U x y↔Walk V x y :=
  ⟨exterior_lift (fun v h=>(outside v h).mp) (fun a b c d=>(rim a b c d).mp) hx hy,
   exterior_lift (fun v h=>(outside v h).mpr) (fun a b c d=>(rim a b c d).mpr) hx hy⟩

#print axioms exterior_replacement
end KiwiLean.R404.Triangular.GPSLocal
