import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.TriangularAttachmentCrossing
/-! Nolin (2008), §2.1: on the two end sides the sites of a
crossing need not have the requested color; all remaining vertices lie
strictly between all four sides. Remove the two endpoint vertices, then
crop a translated parallelogram of extra height two. The resulting
native closed-rectangle crossing includes the colored endpoints.
This exact inclusion costs only two sites of height in (3.4). -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
def strictBox (x y:ℤ)(w h:ℕ) : Set Site :=
  {z| x<z.1 ∧ z.1<x+(w:ℤ) ∧ y<z.2 ∧ z.2<y+(h:ℤ)}
def relaxedHorizontal (x y:ℤ)(w h:ℕ) : Set Config := {ω |
    ∃ l r:Site,l.1=x ∧ r.1=x+(w:ℤ) ∧ l.2∈Icc y (y+h) ∧ r.2∈Icc y (y+h) ∧
      (adjacent l r ∨ ∃ a b:Site,adjacent l a ∧ adjacent b r ∧ Walk (openSites ω∩strictBox x y w h) a b)}
private theorem first_coord {u v:Site}(h:adjacent u v) : v.1≤u.1+1 := by
  rcases h with ⟨step,_⟩|⟨step,_⟩|⟨_,step⟩
  · have := (le_abs_self (v.1-u.1)).trans_eq step
    omega
  · omega
  · have := (le_abs_self (v.1-u.1)).trans_eq step
    omega

theorem strip_trim {n:ℕ} (hn:1≤n) :
    relaxedHorizontal (-1) (-1) (803*(n+2)) (n+2) ⊆ horizontalRect 0 0 (803*n) n := by
  rintro ω ⟨l,r,hl,hr,_,_,one|⟨a,b,left,right,path⟩⟩
  · have h:=first_coord one
    push_cast at hr
    omega
  · have lo:=first_coord left
    have hi:=first_coord right
    push_cast at hr
    obtain ⟨s,t,hs,ht,P⟩:=path.crosses_coordinate_slab
      (by exact_mod_cast (show 0<803*n by omega) : (0:ℤ)<((803*n:ℕ):ℤ))
      (by omega : a.1≤0) (by push_cast;omega : ((803*n:ℕ):ℤ)≤b.1)
    refine ⟨s,t,hs,by simpa using ht,P.mono ?_⟩
    rintro z ⟨⟨c,_,_,dy,uy⟩,slab⟩
    refine ⟨c,⟨?_,?_⟩⟩
    · change 0 ≤ z.1 ∧ z.1 ≤ 0+((803*n:ℕ):ℤ)
      change 0 ≤ z.1 ∧ z.1 ≤ ((803*n:ℕ):ℤ) at slab
      simpa only [zero_add] using slab
    · change 0 ≤ z.2 ∧ z.2 ≤ 0+(n:ℤ)
      change z.2< -1+((n+2:ℕ):ℤ) at uy
      push_cast at uy
      omega

/-- Only need Nolin's (3.4) crossing estimate for the untranslated
color convention at the fixed translate (-1,-1), up to dR. -/
theorem strips_from_relaxed {p:ℝ→Set.Icc (0:ℝ) 1} {d q:ℝ} (dp:0<d)
    (rsw:∀ᶠ R:ℝ in atTop,∀ m:ℕ,3≤m→(m:ℝ)≤d*R →
      q≤(siteLaw (unitInterval.symm (p R))).real (relaxedHorizontal (-1) (-1) (803*m) m)) :
    ∀ᶠ R:ℝ in atTop, ∀ n:ℕ,1≤n→(n:ℝ)≤(d/2)*R →
      q≤(siteLaw (unitInterval.symm (p R))).real (horizontalRect 0 0 (803*n) n) := by
  filter_upwards [rsw,eventually_ge_atTop (4/d)] with R h big n hn hi
  have large := (div_le_iff₀ dp).mp big
  have : ((n+2:ℕ):ℝ)≤d*R := by push_cast; linarith only [large,hi]
  exact (h (n+2) (by omega) this).trans (measureReal_mono (strip_trim hn))
#print axioms strip_trim
#print axioms strips_from_relaxed
end KiwiLean.R404.Triangular.OrdinaryArms
