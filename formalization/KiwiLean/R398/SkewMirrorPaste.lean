import KiwiLean.R398.HexSkewBoard
import KiwiLean.R398.GlobalLowest

/-! Deterministic last gluing in the mirror proof: left and right
hooks escaping into opposite halves of the upper boundary must
join. A hook may append one virtual terminal along that boundary,
but this cannot create a spurious open-site intersection. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function
open scoped Classical
noncomputable section

def skewAcross (l r lo hi : ℤ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = l ∧ y.1 = r ∧ Walk (openSites ω ∩ skewSites l r lo hi) x y}

def rightHook (l a r lo hi : ℤ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = l ∧ Walk (openSites ω ∩ skewSites l r lo hi) x y ∧
    (y.1 = r ∨ ∃ z ∈ skewSites l r lo hi,
      a ≤ z.1 ∧ hi-1 ≤ skewHeight z ∧ (y=z ∨ a<z.1 ∧ adjacent y z))}

def leftHook (l a r lo hi : ℤ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = r ∧ Walk (openSites ω ∩ skewSites l r lo hi) x y ∧
    (y.1 = l ∨ ∃ z ∈ skewSites l r lo hi,
      z.1 ≤ a ∧ hi-1 ≤ skewHeight z ∧ (y=z ∨ z.1<a ∧ adjacent y z))}

theorem leftHook_of_reflect_rightHook {l a r lo hi : ℤ} (e : l+r=2*a) {ω : Config}
    (h : reflectSkewConfig a ω ∈ rightHook l a r lo hi) : ω ∈ leftHook l a r lo hi := by
  obtain ⟨x,y,hx,p,h⟩ := h
  have inv : MapsTo (reflectSkew a) (skewSites l r lo hi) (skewSites l r lo hi) := by
    intro w hw
    have hh := hw.2.2
    exact ⟨by change l≤2*a-w.1; have := hw.2.1; omega,by change 2*a-w.1≤r; have := hw.1; omega,
      by rw [skewHeight_reflectSkew]; exact hh.1,by rw [skewHeight_reflectSkew]; exact hh.2⟩
  refine ⟨reflectSkew a x,reflectSkew a y,by change 2*a-x.1=r; omega,
    p.reflectSkew_of_mapsTo a (fun _ hz => ⟨hz.1,inv hz.2⟩),?_⟩
  rcases h with hr|⟨z,hz,hz₁,hz₂,hq⟩
  · exact Or.inl (by change 2*a-y.1=l; omega)
  · refine Or.inr ⟨reflectSkew a z,inv hz,by change 2*a-z.1≤a; omega,
      by rw [skewHeight_reflectSkew]; exact hz₂,?_⟩
    rcases hq with he|⟨hf,ha⟩
    · exact Or.inl (congrArg (reflectSkew a) he)
    · exact Or.inr ⟨by change 2*a-z.1<a; omega,adjacent_reflectSkew a ha⟩

theorem skew_hooks_glue {w : ℕ} (hw : 0 < w) {a lo hi : ℤ}
    (height : ∀ z ∈ skewSites (w:ℤ) (2*(w:ℤ)) lo hi,
      -(3*(w:ℤ)) ≤ z.2 ∧ z.2 < 3*(w:ℤ)) :
    rightHook (w:ℤ) a (2*(w:ℤ)) lo hi ∩ leftHook (w:ℤ) a (2*(w:ℤ)) lo hi ⊆
      skewAcross (w:ℤ) (2*(w:ℤ)) lo hi := by
  rintro ω ⟨⟨l,r,hL,p,hR⟩,⟨b,t,hB,q,hT⟩⟩
  let U := openSites ω ∩ skewSites (w:ℤ) (2*(w:ℤ)) lo hi
  change Walk U l r at p
  change Walk U b t at q
  rcases hR with hr|⟨u,uU,ua,uH,ue⟩
  · exact ⟨l,r,hL,hr,p⟩
  rcases hT with ht|⟨v,vU,va,vH,ve⟩
  · exact ⟨t,b,ht,hB,R398.Arm.walk_reverse q⟩
  by_contra no
  let P : Set Site := {z | Walk U l z}
  let Q : Set Site := {z | Walk U b z}
  have meet {z : Site} (hP : z ∈ P) (hQ : z ∈ Q) : False :=
    no ⟨l,b,hL,hB,(show Walk U l z from hP).trans (R398.Arm.walk_reverse hQ)⟩
  have Pe : r ∈ P := p
  have Qe : t ∈ Q := q
  have uP (hU : u ∈ U) : u ∈ P := by
    rcases ue with e|⟨_,e⟩
    · exact e ▸ Pe
    · exact p.tail e hU
  have vQ (hU : v ∈ U) : v ∈ Q := by
    rcases ve with e|⟨_,e⟩
    · exact e ▸ Qe
    · exact q.tail e hU
  have unique_end {x z : Site} (hx : x ∈ skewSites (w:ℤ) (2*(w:ℤ)) lo hi)
      (hz : hi-1 ≤ skewHeight z) (eq : x.1 = z.1) (le : z.2 ≤ x.2) : x = z := by
    have hh := hx.2.2.2
    dsimp only [skewHeight] at hh hz
    exact Prod.ext eq (by omega)
  have ulower : (w:ℤ) ≤ u.1 := uU.1
  have uupper : u.1 ≤ 2*(w:ℤ) := uU.2.1
  have vlower : (w:ℤ) ≤ v.1 := vU.1
  have vupper : v.1 ≤ 2*(w:ℤ) := vU.2.1
  have sep : v.1 < u.1 := by
    by_contra! h
    have eq : u.1 = v.1 := by omega
    have ueq : r=u := ue.resolve_right (fun he => (not_lt_of_ge va) (eq ▸ he.1))
    have veq : t=v := ve.resolve_right (fun he => (not_lt_of_ge ua) (eq.symm ▸ he.1))
    have ev : u=v := by
      by_cases h : v.2 ≤ u.2
      · exact unique_end uU vH eq h
      · exact (unique_end vU uH eq.symm (by omega)).symm
    exact meet Pe (ueq.trans (ev.trans veq.symm) ▸ Qe)
  let H : ℤ := 3*(w:ℤ)
  let Va : Set Site := ({u.1} : Set ℤ) ×ˢ Icc u.2 H
  let Ha : Set Site := Icc u.1 (2*(w:ℤ)) ×ˢ ({H} : Set ℤ)
  let Vb : Set Site := ({v.1} : Set ℤ) ×ˢ Icc v.2 (H+1)
  let A := P ∪ (Va ∪ Ha)
  let B := Q ∪ Vb
  have pu : Walk A l u := by
    have d : Walk A l r :=
      (p.restrict_of_component (V := P) (fun _ hz => hz)).mono (fun _ hz => Or.inl hz.2)
    rcases ue with hr|⟨_,he⟩
    · exact hr ▸ d
    · exact d.tail he (Or.inr (Or.inl ⟨rfl,⟨le_rfl,(height u uU).2.le⟩⟩))
  have qv : Walk B b v := by
    have d : Walk B b t :=
      (q.restrict_of_component (V := Q) (fun _ hz => hz)).mono (fun _ hz => Or.inl hz.2)
    rcases ve with ht|⟨_,he⟩
    · exact ht ▸ d
    · exact d.tail he (Or.inr ⟨rfl,⟨le_rfl,by have := (height v vU).2; dsimp [H]; omega⟩⟩)
  have um : Walk Va u (u.1,H) := by
    have hh : u.2 ≤ H := (height u uU).2.le
    have h : Walk Va (u.1,u.2) (u.1,H) :=
      walk_integer_column (mem_singleton _) ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩
    exact (Prod.eta u) ▸ h
  have urm : Walk Ha (u.1,H) (2*(w:ℤ),H) :=
    walk_integer_row (mem_singleton _) ⟨le_rfl,uupper⟩ ⟨uupper,le_rfl⟩
  have vm : Walk Vb v (v.1,H+1) := by
    have hh : v.2 ≤ H+1 := by have := (height v vU).2; dsimp [H]; omega
    have h : Walk Vb (v.1,v.2) (v.1,H+1) :=
      walk_integer_column (mem_singleton _) ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩
    exact (Prod.eta v) ▸ h
  have pA := pu.trans ((um.mono (fun _ h => Or.inr (Or.inl h))).trans
    (urm.mono (fun _ h => Or.inr (Or.inr h))))
  have qB := qv.trans (vm.mono (fun _ h => Or.inr h))
  have rect : A ⊆ attachmentRectangle w := by
    intro z hz
    rcases hz with hp|hv|hh
    · have hU := (Walk.target_mem (show Walk U l z from hp)).2
      exact ⟨⟨hU.1,hU.2.1⟩,⟨(height z hU).1,(height z hU).2.le⟩⟩
    · have e : z.1=u.1 := hv.1
      exact ⟨⟨e.symm ▸ ulower,e.symm ▸ uupper⟩,⟨(height u uU).1.trans hv.2.1,hv.2.2⟩⟩
    · have e : z.2=H := hh.2
      exact ⟨⟨ulower.trans hh.1.1,hh.1.2⟩,⟨by dsimp [H] at e; omega,by omega⟩⟩
  have hD : Disjoint A B := Set.disjoint_left.mpr (by
    intro z hz h'z
    rcases hz with hp|hv|hh <;> rcases h'z with hq|hv'
    · exact meet hp hq
    · have zz := Walk.target_mem (show Walk U l z from hp)
      have e := unique_end zz.2 vH hv'.1 hv'.2.1
      exact meet hp (e.symm ▸ vQ (e ▸ zz))
    · have zz := Walk.target_mem (show Walk U b z from hq)
      have e := unique_end zz.2 uH hv.1 hv.2.1
      exact meet (e.symm ▸ uP (e ▸ zz)) hq
    · have e₁ : z.1=u.1 := hv.1
      have e₂ : z.1=v.1 := hv'.1
      omega
    · have zz := height z (Walk.target_mem (show Walk U b z from hq)).2
      have e : z.2=H := hh.2
      dsimp [H] at e
      omega
    · have e : z.1=v.1 := hv'.1
      have hu : u.1≤z.1 := hh.1.1
      omega)
  obtain ⟨c,hc⟩ := RectangleCrossing.exists_vertices_subset_of_walk rect hw hL rfl pA
  have hEnd : b.2 < (c.path (Fin.last (c.length+1))).2 := by
    let x := c.path (Fin.last (c.length+1))
    have xR : x.1 = 2*(w:ℤ) := c.right
    have hX : x ∈ A := hc ⟨_,rfl⟩
    rcases hX with xp|xv|xh
    · exact False.elim (no ⟨l,x,hL,xR,xp⟩)
    · have xU : x.1=u.1 := xv.1
      have hBU : b.1=u.1 := hB.trans (xR.symm.trans xU)
      have hbu : b.2 < u.2 := by
        by_contra! h
        have be := unique_end q.1.2 uH hBU h
        exact meet (be.symm ▸ uP (be ▸ q.1)) (Walk.refl q.1)
      exact hbu.trans_le xv.2.1
    · have hh : x.2=H := xh.2
      exact hh.symm ▸ (height b q.1.2).2
  have bandB (z : Site) (hz : z ∈ B) : sitePoint z ∈ RectangleCrossing.exteriorBand w := by
    have le : (w:ℤ) ≤ z.1 ∧ z.1 ≤ 2*(w:ℤ) := by
      rcases hz with hp|hx
      · have uu := (Walk.target_mem (show Walk U b z from hp)).2
        exact ⟨uu.1,uu.2.1⟩
      · have e : z.1 = v.1 := hx.1
        exact ⟨e.symm ▸ vlower,e.symm ▸ vupper⟩
    change (w:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ 2*(w:ℝ)
    exact_mod_cast le
  have join := c.joinedIn_of_disjoint_walk bandB
    (Set.disjoint_left.mpr fun x hb hv => Set.disjoint_left.mp hD (hc hv) hb) qB
  have bLow := c.right_wall_below hw hB hEnd
  have top : 3*(w:ℝ) < (sitePoint (v.1,H+1)).2 := by
    change 3*(w:ℝ) < ((3*(w:ℤ)+1:ℤ):ℝ)
    push_cast
    linarith
  exact Set.disjoint_left.mp c.upper_lower_disjoint ⟨_,top,join⟩ bLow

#print axioms skew_hooks_glue

end
end KiwiLean.R404.Triangular

