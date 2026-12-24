import KiwiLean.R404.Dec24NolinStripSource
/-! Genuine finite crossing estimate beyond a fixed multiple of the
characteristic length, with Nolin's *own* open-sided square event.
All the intermediate coloured vertices lie in the strict interior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory RectPivotal
private theorem append_left (x:Site):adjacent (x.1-1,x.2) x := by
  apply Or.inl
  change |x.1-(x.1-1)|=1 ∧ x.2=x.2
  simp
private theorem append_right (x:Site):adjacent x (x.1+1,x.2) := by
  apply Or.inl
  change |(x.1+1)-x.1|=1 ∧ x.2=x.2
  simp

theorem interior_square_to_open {n:ℕ}(hn:2≤n):
    horizontalRect 1 1 (n-2) (n-2) ⊆ relaxedHorizontal 0 0 n n := by
  rintro ω ⟨x,y,hx,hy,path⟩
  have two:((n-2:ℕ):ℤ)=(n:ℤ)-2:=by omega
  have strict {a:Site}(h:a∈axisRectangle 1 1 (n-2) (n-2)): a∈strictBox 0 0 n n:=by
    obtain ⟨⟨L,R⟩,⟨B,T⟩⟩:=h
    change 1≤a.1 at L
    change a.1≤1+((n-2:ℕ):ℤ) at R
    change 1≤a.2 at B
    change a.2≤1+((n-2:ℕ):ℤ) at T
    change 0<a.1 ∧ a.1<0+(n:ℤ) ∧ 0<a.2 ∧ a.2<0+(n:ℤ)
    omega
  have ends {a:Site}(h:a∈axisRectangle 1 1 (n-2) (n-2)):a.2∈Icc 0 (0+(n:ℤ)) :=
    ⟨(strict h).2.2.1.le,(strict h).2.2.2.le⟩
  refine ⟨(x.1-1,x.2),(y.1+1,y.2),?_,?_,ends (a:=x) path.1.2,ends (a:=y) path.target_mem.2,
     Or.inr ⟨x,y,append_left x,append_right y,?_⟩⟩
  · change x.1-1=0
    omega
  · change y.1+1=0+(n:ℤ)
    change y.1=1+((n-2:ℕ):ℤ) at hy
    omega
  · apply path.mono
    rintro a ⟨col,h⟩
    exact ⟨col,strict h⟩

/-- At every width between L and jL, the actual minority square-crossing
probability is bounded below using only Nolin's ordinary strip law up to L. -/
theorem nolin_scaled_square {ε q g η:ℝ}(P:PublishedStrips ε q g η)(p:Bias){n j:ℕ}
    (L4:4≤nolinLength ε p)(jp:0<j)(lo:nolinLength ε p≤n)(width:n≤j*nolinLength ε p):
    q^(2*(2*j)+1) ≤ (siteLaw (minority p)).real (relaxedHorizontal 0 0 n n) := by
  let L:=nolinLength ε p
  have A:StripWindow (minority p) q (L-2):=by
    refine ⟨P.positive_q,?_⟩
    intro k hk room
    have rr:k+2≤L:=by omega
    have w:embeddedWindow p (nolinLength ε) ((k+2:ℕ):ℝ):=Or.inr (Nat.cast_le.mpr rr)
    have src:q≤(siteLaw (minority p)).real (relaxedHorizontal (-1) (-1) (803*(k+2)) (k+2)) := by
      by_cases sub:(p:ℝ)<1/2
      · have HH:=P.rsw p true (k+2) (by omega) w
        change q≤(siteLaw p).real _ at HH
        simpa only [minority,ite_eq_left sub] using HH
      · have HH:=P.rsw p false (k+2) (by omega) w
        change q≤(siteLaw (unitInterval.symm p)).real _ at HH
        simpa only [minority,ite_eq_right sub] using HH
    exact src.trans (measureReal_mono (strip_trim hk))
  have L4':4≤L:=L4
  have wn:n≤j*L:=width
  have n2:2<n:=by omega
  have h2:0<n-2:=by omega
  have J1:1≤2*j:=by omega
  have aspect:n-2≤(2*j)*(n-2):=by
    simpa only [one_mul] using Nat.mul_le_mul_right (n-2) J1
  have room:n-2≤(2*j)*(L-2):=calc
    n-2≤n:=Nat.sub_le _ _
    _≤j*L:=wn
    _≤j*(2*(L-2)):=Nat.mul_le_mul_left j (by omega : L≤2*(L-2))
    _=(2*j)*(L-2):=by ring
  exact (A.horizontal (by omega) 1 1 h2 h2 aspect room).trans (measureReal_mono (interior_square_to_open n2.le))
#print axioms nolin_scaled_square
end KiwiLean.R404.Triangular.OrdinaryArms
