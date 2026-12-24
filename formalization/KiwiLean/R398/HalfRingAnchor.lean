import KiwiLean.R398.PlacedCircuits

/-! The physical (unconditioned) anchor for a conformal half-ring.
Two literal open square-side circuits and one long strip give an
inside-to-boundary contact with probability bounded uniformly below.
The geometric chart and the later escape test are deliberately not
part of this discrete anchor lemma. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Relation MeasureTheory
open scoped ENNReal Classical
noncomputable section

def placedOpenCircuit (c : Site) (a R : ℕ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds c ∧
    ∀ x ∈ C.vertices, a < latticeDist c x ∧ latticeDist c x ≤ R ∧ x ∈ openSites ω}

private theorem placedOpenCircuit_shift_subset (c : Site) (a R : ℕ) :
    shiftConfig c ⁻¹' openCircuit a R ⊆ placedOpenCircuit c a R := by
  rintro ω ⟨C,hC,h⟩
  refine ⟨C.shift c,by simpa only [add_zero] using C.shift_surrounds c hC,?_⟩
  intro x hx
  let y := -c+x
  have eq : c+y=x := by dsimp [y]; abel
  have v := h y ((C.shift_mem_vertices_iff c y).mp (eq.symm ▸ hx))
  have b : latticeDist c x = latticeDist 0 y := by
    calc
      latticeDist c x = latticeDist (c+0) (c+y) := by rw [add_zero,eq]
      _ = latticeDist 0 y := latticeDist_add_left c 0 y
  exact ⟨b.symm ▸ v.1,b.symm ▸ v.2.1,by
    have ee : ω (c+y) = true := v.2.2
    exact eq ▸ ee⟩

theorem placedOpenCircuit_local (c : Site) (a R : ℕ) :
    SiteLocal (boxAround c R) (placedOpenCircuit c a R) := by
  intro ω ν he
  have tr {ω' ν' : Config} (he' : ∀ x ∈ boxAround c R, ω' x=ν' x) :
      ω' ∈ placedOpenCircuit c a R → ν' ∈ placedOpenCircuit c a R := by
    rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun x hx => let V := h x hx; ⟨V.1,V.2.1,(he' x V.2.1).symm.trans V.2.2⟩⟩
  exact ⟨tr he,tr (fun x hx => (he x hx).symm)⟩

theorem openSites_subset_of_le {ω ν : Config} (h : ω ≤ ν) : openSites ω ⊆ openSites ν := by
  intro x hx
  have H := h x
  change ω x = true at hx
  change ν x=true
  rw [hx] at H
  by_contra hn
  rw [Bool.eq_false_of_not_eq_true hn] at H
  exact (by decide : ¬ true ≤ false) H

theorem placedOpenCircuit_upper (c : Site) (a R : ℕ) : IsUpperSet (placedOpenCircuit c a R) := by
  rintro ω ν h ⟨C,hC,hV⟩
  exact ⟨C,hC,fun x hx => let z := hV x hx; ⟨z.1,z.2.1,openSites_subset_of_le h z.2.2⟩⟩

theorem StripRSW.placedCircuit_lower {p : ℝ} (rs : StripRSW p) (c : Site)
    {r k a R : ℕ} (hk : 0 < k) (hm : k < r) (hw : 2*r ≤ 803*k)
    (lo : a < r-k) (hi : r ≤ R) :
    p^4 ≤ (siteLaw critical).real (placedOpenCircuit c a R) := by
  have sub : squareSideTests r k ⊆ openCircuit a R := by
    intro ω h
    obtain ⟨C,hC,hP⟩ := squareSideTests_surrounds hk hm h
    exact ⟨C,hC,fun x hx => let h := hP x hx; ⟨lo.trans_le h.1,h.2.1.trans hi,h.2.2⟩⟩
  exact (((rs.squareSides_lower hk hm hw).trans (measureReal_mono sub)).trans
    ((measurePreserving_shiftConfig critical c).measureReal_preimage
      ((openCircuit_local a R).measurableSet (finite_boxAround 0 R)).nullMeasurableSet).symm.le).trans
    (measureReal_mono (placedOpenCircuit_shift_subset c a R))

/-- The outside of the actual finite domain has adjacency escape,
also relative to any translated square rather than just the origin. -/
theorem Domain.escape_box {V : Set Site} (dom : Domain V) (c a : Site) (ha : a ∉ V) (R : ℕ) :
    ∃ b ∉ boxAround c R, Walk Vᶜ a b := by
  obtain ⟨b,w,far⟩ := dom.2.2.2 a ha (2*((siteRadius c+R:ℕ):ℝ))
  refine ⟨b,?_ ,w⟩
  intro h
  have H : siteRadius b ≤ siteRadius c+latticeDist c b := by
    simpa only [show latticeDist 0 b = siteRadius b by simp [latticeDist],
      show latticeDist 0 c = siteRadius c by simp [latticeDist]] using latticeDist_triangle (0:Site) c b
  have h' : latticeDist c b ≤ R := h
  have le : siteRadius b ≤ siteRadius c+R := H.trans (Nat.add_le_add_left h' _)
  have le' : (siteRadius b:ℝ) ≤ ((siteRadius c+R:ℕ):ℝ) := by exact_mod_cast le
  exact far.not_ge ((euclideanRadius_le_lattice b).trans (mul_le_mul_of_nonneg_left le' (by norm_num)))

private theorem Walk.exit_V {S V : Set Site} {x y : Site} (p : Walk S x y)
    (hx : x ∈ V) (hy : y ∉ V) :
    ∃ a ∈ V, ∃ b ∉ V, adjacent a b ∧ Walk (S ∩ V) x a := by
  obtain ⟨ox,p⟩ := p
  have A {z : Site} (p : ReflTransGen (fun u v => adjacent u v ∧ v ∈ S) x z) :
      Walk (S ∩ V) x z ∨ ∃ a ∈ V, ∃ b ∉ V, adjacent a b ∧ Walk (S ∩ V) x a := by
    induction p with
    | refl => exact Or.inl (Walk.refl ⟨ox,hx⟩)
    | @tail a b _ e ih =>
      rcases ih with g|h
      · by_cases hb : b ∈ V
        · exact Or.inl (g.tail e.1 ⟨e.2,hb⟩)
        · exact Or.inr ⟨a,g.target_mem.2,b,hb,e.1,g⟩
      · exact Or.inr h
  exact (A p).resolve_left (fun h => hy h.target_mem.2)

/-- A full inner circuit and a true exposed terminal edge, with the
connecting walk cut at first exit. Colors are open here; flip the
critical law to use the same event for black barriers. -/
def physicalAnchor (V : Set Site) (c : Site) (n : ℕ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds c ∧ C.vertices ⊆ V ∧
    (∀ x ∈ C.vertices, 38*n < latticeDist c x ∧ latticeDist c x ≤ 40*n ∧ x ∈ openSites ω) ∧
    ∃ z ∈ C.vertices, ∃ x ∈ V, ∃ y ∉ V, adjacent x y ∧
      Walk (openSites ω ∩ (V ∩ boxAround c (13000*n))) z x}

theorem physicalAnchor_local (V : Set Site) (c : Site) (n : ℕ) :
    SiteLocal (boxAround c (13000*n)) (physicalAnchor V c n) := by
  intro ω ν h
  have tr {ω' ν' : Config} (eq : ∀ x ∈ boxAround c (13000*n), ω' x=ν' x) :
      ω' ∈ physicalAnchor V c n → ν' ∈ physicalAnchor V c n := by
    rintro ⟨C,hC,hV,hOpen,z,hz,x,hx,y,hy,edge,p⟩
    refine ⟨C,hC,hV,?_,z,hz,x,hx,y,hy,edge,p.mono ?_⟩
    · intro a ha
      obtain ⟨lo,hi,ho⟩ := hOpen a ha
      exact ⟨lo,hi,(eq a (hi.trans (by omega))).symm.trans ho⟩
    · exact fun a ha => ⟨(eq a ha.2.2).symm.trans ha.1,ha.2⟩
  exact ⟨tr h,tr (fun x hx => (h x hx).symm)⟩

theorem physicalAnchor_upper (V : Set Site) (c : Site) (n : ℕ) : IsUpperSet (physicalAnchor V c n) := by
  rintro ω ν h ⟨C,hC,hV,hOpen,z,hz,x,hx,y,hy,edge,p⟩
  refine ⟨C,hC,hV,?_,z,hz,x,hx,y,hy,edge,p.mono (inter_subset_inter_left _ (openSites_subset_of_le h))⟩
  intro a ha
  have g := hOpen a ha
  exact ⟨g.1,g.2.1,openSites_subset_of_le h g.2.2⟩

private theorem anchored_strip_subset {V : Set Site} (dom : Domain V) {c : Site} {n : ℕ}
    (hn : 0 < n) (inV : boxAround c (40*n) ⊆ V) (nearOut : ∃ a ∈ boxAround c (11000*n), a ∉ V) :
    placedOpenCircuit c (38*n) (40*n) ∩
      (placedOpenCircuit c (11800*n) (12000*n) ∩ horizontalRect c.1 c.2 (13000*n) (20*n)) ⊆
      physicalAnchor V c n := by
  rintro ω ⟨⟨I,hI,iAnn⟩,⟨O,hO,oAnn⟩,⟨l,r,hl,hr,p⟩⟩
  let K := openSites ω ∩ boxAround c (13000*n)
  have insideI := I.annular_inside_sandwich hI (fun _ hx => (iAnn _ hx).1) (fun _ hx => (iAnn _ hx).2.1)
  have insideO := O.annular_inside_sandwich hO (fun _ hx => (oAnn _ hx).1) (fun _ hx => (oAnn _ hx).2.1)
  have subK : openSites ω ∩ axisRectangle c.1 c.2 (13000*n) (20*n) ⊆ K := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [boxAround_eq_prod,mem_prod]
    have h₁ : c.1 ≤ x.1 := hx.2.1.1
    have h₂ : x.1 ≤ c.1+((13000*n:ℕ):ℤ) := hx.2.1.2
    have h₃ : c.2 ≤ x.2 := hx.2.2.1
    have h₄ : x.2 ≤ c.2+((20*n:ℕ):ℤ) := hx.2.2.2
    change (c.1-((13000*n:ℕ):ℤ) ≤ x.1 ∧ x.1 ≤ c.1+((13000*n:ℕ):ℤ)) ∧
      c.2-((13000*n:ℕ):ℤ) ≤ x.2 ∧ x.2 ≤ c.2+((13000*n:ℕ):ℤ)
    omega
  have pK : Walk K l r := p.mono subK
  have bl : l ∈ boxAround c (38*n) := by
    rw [boxAround_eq_prod,mem_prod]
    have hL : c.2≤l.2 ∧ l.2≤c.2+((20*n:ℕ):ℤ) := p.1.2.2
    change (c.1-((38*n:ℕ):ℤ) ≤ l.1 ∧ l.1 ≤ c.1+((38*n:ℕ):ℤ)) ∧
      c.2-((38*n:ℕ):ℤ) ≤ l.2 ∧ l.2 ≤ c.2+((38*n:ℕ):ℤ)
    omega
  have rOut : r ∉ boxAround c (12000*n) := by
    intro h
    rw [boxAround_eq_prod,mem_prod] at h
    have e : r.1 ≤ c.1+((12000*n:ℕ):ℤ) := h.1.2
    omega
  have rI : r ∉ I.inside c := fun hx => rOut ((show latticeDist c r ≤ 40*n from insideI.2 hx).trans (by omega))
  have rO : r ∉ O.inside c := fun hx => rOut (insideO.2 hx)
  obtain ⟨u,hu,pu⟩ := LatticeCycle.meets_of_inside_out (C := I) pK (insideI.1 bl) rI
  obtain ⟨v,hv,pv⟩ := LatticeCycle.meets_of_inside_out (C := O) pK
    (insideO.1 ((show latticeDist c l ≤ 38*n from bl).trans (by omega))) rO
  obtain ⟨a,ha,haV⟩ := nearOut
  have ai : a ∈ O.inside c := insideO.1 ((show latticeDist c a ≤ 11000*n from ha).trans (by omega))
  obtain ⟨b,hb,pb⟩ := dom.escape_box c a haV (12000*n)
  obtain ⟨w,hw,pw⟩ := LatticeCycle.meets_of_inside_out (C := O) pb ai (fun hx => hb (insideO.2 hx))
  have tsub : O.vertices ⊆ K := fun x hz =>
    let e := oAnn x hz; ⟨e.2.2,e.2.1.trans (by omega)⟩
  have openTail : Walk K v w := (O.vertices_connected hv hw).mono tsub
  have actual : Walk K u w := (walk_reverse pu).trans (pv.trans openTail)
  have hIn : u ∈ V := inV (iAnn u hu).2.1
  obtain ⟨x,hx,y,hy,adj,W⟩ := Walk.exit_V actual hIn pw.target_mem
  refine ⟨I,hI,fun x hx => inV (iAnn x hx).2.1,iAnn,u,hu,x,hx,y,hy,adj,W.mono ?_⟩
  exact fun _ h => ⟨h.1.1,h.2,h.1.2⟩

theorem StripRSW.physicalAnchor_lower {p : ℝ} (rs : StripRSW p) {V : Set Site} (dom : Domain V)
    {c : Site} {n : ℕ} (hn : 0 < n) (inV : boxAround c (40*n) ⊆ V)
    (nearOut : ∃ x ∈ boxAround c (11000*n), x ∉ V) :
    p^9 ≤ (siteLaw critical).real (physicalAnchor V c n) := by
  let μ := siteLaw critical
  let I := placedOpenCircuit c (38*n) (40*n)
  let O := placedOpenCircuit c (11800*n) (12000*n)
  let X := horizontalRect c.1 c.2 (13000*n) (20*n)
  have L : p^4 ≤ μ.real I := rs.placedCircuit_lower (r := 40*n) (k := n) c (by omega) (by omega)
    (by omega) (by omega) le_rfl
  have R : p^4 ≤ μ.real O := rs.placedCircuit_lower (r := 12000*n) (k := 40*n) c (by omega) (by omega)
    (by omega) (by omega) le_rfl
  have C : p ≤ μ.real X := rs.horizontal_lower (by omega) (by omega) (by omega) c.1 c.2
  have OR : p^4*p ≤ μ.real (O∩X) :=
    (mul_le_mul R C rs.pos.le measureReal_nonneg).trans
      (critical_harris (finite_boxAround c (12000*n)) (axisRectangle_finite _ _ _ _)
        (placedOpenCircuit_upper _ _ _) (upper_horizontalRect _ _ _ _)
        (placedOpenCircuit_local _ _ _) (local_horizontalRect _ _ _ _))
  have H : p^4*(p^4*p) ≤ μ.real (I∩(O∩X)) :=
    (mul_le_mul L OR (mul_nonneg (pow_nonneg rs.pos.le _) rs.pos.le) measureReal_nonneg).trans
      (critical_harris (finite_boxAround c (40*n)) ((finite_boxAround c (12000*n)).union (axisRectangle_finite _ _ _ _))
        (placedOpenCircuit_upper _ _ _) ((placedOpenCircuit_upper _ _ _).inter (upper_horizontalRect _ _ _ _))
        (placedOpenCircuit_local _ _ _) ((placedOpenCircuit_local _ _ _).inter (local_horizontalRect _ _ _ _)))
  rw [show p^9=p^4*(p^4*p) by ring]
  exact H.trans (measureReal_mono (anchored_strip_subset dom hn inV nearOut))

#print axioms StripRSW.physicalAnchor_lower

end
end KiwiLean.R398.Arm

