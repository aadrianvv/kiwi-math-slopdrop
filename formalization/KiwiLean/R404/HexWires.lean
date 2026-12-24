import KiwiLean.R404.HexCut

/-! # Four disjoint wires from consecutive neighbours to prescribed ring sites -/
namespace KiwiLean.R404.Triangular.Switch
open Set Function VertexMenger
open Wire

theorem read_tracks {D : Set Site} {N : ℕ} (start x : Fin N → Site)
    (pack : Packs N trackLink (trackEnds D start) (trackEnds D x)) :
    ∃ (V : Fin N → Set Site) (a b : Equiv.Perm (Fin N)),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (∀ i, V i ⊆ D) ∧
        ∀ i, Walk (V i) (start (a i)) (x (b i)) := by
  obtain ⟨P,dis⟩ := pack
  let V (i : Fin N) : Set Site := Subtype.val '' (P i).used
  have vd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
    exact Set.disjoint_left.mp (dis ne) hp ((Subtype.ext e : q = p) ▸ hq)
  have mem (i : Fin N) (l : ℕ) (h : l ≤ (P i).len) : ((P i).site l).val ∈ V i :=
    ⟨_,⟨l,h,rfl⟩,rfl⟩
  have path (i : Fin N) (l : ℕ) (h : l ≤ (P i).len) :
      Walk (V i) ((P i).site 0).val ((P i).site l).val := by
    induction l with
    | zero => exact Walk.refl (mem i 0 h)
    | succ l ih =>
      have prev := ih (by omega)
      rcases (P i).step l h with same|e
      · rwa [← same]
      · exact prev.tail e (mem _ _ h)
  choose a ha using fun i => show ∃ j, start j = ((P i).site 0).val from (P i).first
  choose b hb using fun i => show ∃ j, x j = ((P i).site (P i).len).val from (P i).last
  have perm (f : Fin N → Fin N) (y : Fin N → Site) (hit : ∀ i, y (f i) ∈ V i) :
      Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,rfl⟩
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (vd ne) (hit i) (e.symm ▸ hit j)
  refine ⟨V,Equiv.ofBijective a (perm a start (fun i => (ha i).symm ▸ mem i 0 (Nat.zero_le _))),
    Equiv.ofBijective b (perm b x (fun i => (hb i).symm ▸ mem i _ le_rfl)),vd,?_,?_⟩
  · rintro i _ ⟨q,_,rfl⟩
    exact q.property
  · intro i
    change Walk (V i) (start (a i)) (x (b i))
    rw [ha,hb]
    exact path i _ le_rfl

theorem init_wires (x : Fin 4 → Site) (inj : Function.Injective x) (radius : ∀ i, hexRad (x i) = 12) :
    ∃ (σ : Equiv.Perm (Fin 4)) (V : Fin 4 → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ {q | 0 < hexRad q ∧ hexRad q ≤ 12 ∧
        (hexRad q = 1 → q = Clock.neighbor (Fin.castLE (by decide : 4 ≤ 6) i))}) ∧
      ∀ i, Walk (V i) (Clock.neighbor (Fin.castLE (by decide : 4 ≤ 6) i)) (x (σ i)) := by
  obtain ⟨V,a,b,dis,sub,path⟩ := read_tracks start x (four_tracks x inj radius)
  have w (i : Fin 4) : Walk (V (a.symm i)) (start i) (x (b (a.symm i))) := by
    simpa only [Equiv.apply_symm_apply] using path (a.symm i)
  refine ⟨a.symm.trans b,fun i => V (a.symm i),fun _ _ h => dis (a.symm.injective.ne h),?_,w⟩
  intro i q h
  have z := sub _ h
  refine ⟨z.1,z.2.1,fun e => ?_⟩
  obtain ⟨j,rfl⟩ := z.2.2 e
  have ji : j = i := by
    by_contra ne
    exact Set.disjoint_left.mp (dis (a.symm.injective.ne ne)) (w j).1 h
  subst j
  rfl

#print axioms init_wires
end KiwiLean.R404.Triangular.Switch
