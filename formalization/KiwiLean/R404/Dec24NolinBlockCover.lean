import KiwiLean.R404.Dec24NolinBlockCrossing

/-! A true crossing of an n by 40n (easy) rectangle must meet one of
120 translates or axial rotations of an n by 20n crossing. The location
is selected from the starting height, not fixed after seeing the law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory

private theorem cells (n:ℕ){k:ℕ}{t:ℤ}(pos:0≤t)(hi:t<(k:ℤ)*n):
    ∃ j:Fin k,(j.val:ℤ)*n ≤ t ∧ t < (j.val:ℤ)*n+n:=by
  induction k with
  | zero => simp at hi;omega
  | succ k ih =>
    by_cases small:t<(k:ℤ)*n
    · obtain ⟨j,l,u⟩:=ih small
      exact ⟨⟨j.val,by omega⟩,l,u⟩
    · refine ⟨⟨k,by omega⟩,le_of_not_gt small,?_⟩
      simpa only [Nat.cast_succ,add_mul,one_mul] using hi

private theorem vertical_piece {x t:ℤ}{ω:Config}{n:ℕ}{U:Set Site}{a b:Site}
    (np:2≤n)(W:Walk U a b)(inside:∀z∈U,ω z=true ∧ x<z.1 ∧ z.1<x+(n:ℤ))
    (lo:a.2≤t+1)(hi:t+(n:ℤ)-1≤b.2):
    ω ∈ orientConfig true false ⁻¹' core t x n (20*n):=by
  obtain ⟨s,r,hs,hr,Q⟩:=W.cross_coord_strip Prod.snd (fun {_ _} h=>adjacent_second_le_add_one h)
    (by omega:t+1≤t+(n:ℤ)-1) lo hi
  refine ⟨orientSite true false s,orientSite true false r,hs,hr,Q.orient_of_mapsTo true false ?_⟩
  rintro z ⟨h,yl,yu⟩
  obtain ⟨color,xl,xu⟩:=inside z h
  change t+1≤z.2 at yl
  change z.2≤t+(n:ℤ)-1 at yu
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ω (orientSite true false (orientSite true false z))=true
    rw [orientSite_involutive true false z]
    exact color
  · change t<z.2;omega
  · change z.2<t+(n:ℤ);omega
  · exact xl
  · change z.1<x+((20*n:ℕ):ℤ);push_cast;omega

def lands (x:ℤ)(n:ℕ)(j:Fin 40):Set Config:=
  let z:ℤ:=(j.val:ℤ)*n
  (core x (z-2*n) n (20*n) ∪ (orientConfig true false ⁻¹' core (z-2*n) x n (20*n))) ∪
    (orientConfig true false ⁻¹' core (z+n) x n (20*n))

theorem tall_covered {x:ℤ}{n H:ℕ}(np:2≤n)(hp:H≤40*n):
    core x 0 n H ⊆ ⋃ j:Fin 40,lands x n j:=by
  rintro ω ⟨a,b,ha,hb,P⟩
  let U:=openSites ω∩strictBox x 0 n H
  have inside (z:Site)(h:z∈U):ω z=true ∧ x<z.1 ∧ z.1<x+(n:ℤ):=⟨h.1,h.2.1,h.2.2.1⟩
  have yp:=P.1.2.2.2
  change 0<a.2 ∧ a.2<0+(H:ℤ) at yp
  obtain ⟨j,jlo,jhi⟩:=cells (k:=40) n yp.1.le (by push_cast;omega)
  apply Set.mem_iUnion.mpr
  refine ⟨j,?_⟩
  let c:ℤ:=(j.val:ℤ)*n
  change c≤a.2 at jlo
  change a.2<c+n at jhi
  by_cases low:∃z:Site,Walk U a z ∧ z.2≤c-2*n
  · obtain ⟨z,W,hz⟩:=low
    exact Or.inl (Or.inr (vertical_piece np W.symm inside (by omega) (by omega)))
  by_cases high:∃z:Site,Walk U a z ∧ c+3*n≤z.2
  · obtain ⟨z,W,hz⟩:=high
    exact Or.inr (vertical_piece np W inside (by omega) (by omega))
  apply Or.inl;apply Or.inl
  refine ⟨a,b,ha,hb,?_⟩
  have Q:=P.restrict_of_component (V:={z:Site|c-2*n<z.2 ∧ z.2<c+3*n}) (fun z hz=>
    ⟨lt_of_not_ge (fun h=>low ⟨z,hz,h⟩),lt_of_not_ge (fun h=>high ⟨z,hz,h⟩)⟩)
  apply Q.mono
  rintro z ⟨⟨color,xl,xu,_,_⟩,yl,yu⟩
  refine ⟨color,xl,xu,yl,?_⟩
  change z.2<c+3*n at yu
  change z.2<c-2*n+((20*n:ℕ):ℤ);push_cast;omega

#print axioms tall_covered
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end
