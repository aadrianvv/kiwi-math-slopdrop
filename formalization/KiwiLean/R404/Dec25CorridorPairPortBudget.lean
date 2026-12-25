import KiwiLean.R404.Dec25CorridorRectangleBudget

/-! Simultaneous thickening of BOTH closed port rectangles (edges and
points allowed). For a real missed sharp crossing, one of two genuine
one-sided terminal errors occurs on the same configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore KiwiLean.R398.Arm
open scoped Classical

theorem Rect.grow_near {B:Rect}(bx:B.xlo≤B.xhi)(by':B.ylo≤B.yhi)(r:ℕ)
    {z:Site}(h:z∈(B.grow r).sites):∃v∈B.sites,latticeDist z v≤r:=by
  obtain ⟨lx,hx,ly,hy⟩:=h
  dsimp only [Rect.grow] at lx hx ly hy
  let v:Site:=(max B.xlo (min B.xhi z.1),max B.ylo (min B.yhi z.2))
  refine ⟨v,⟨le_max_left ..,max_le bx (min_le_left ..),le_max_left ..,max_le by' (min_le_left ..)⟩,?_⟩
  change max (v.1-z.1).natAbs (v.2-z.2).natAbs≤r
  dsimp only [v];apply max_le <;> omega

theorem across_transpose (U P Q:Set Site):across U P Q↔across U Q P:=by
  constructor <;> rintro ⟨a,ma,b,mb,w⟩ <;> exact ⟨b,mb,a,ma,w.symm⟩

def Rect.fits (B:Rect)(N r:ℕ):Prop :=
  B.xlo≤B.xhi ∧ B.ylo≤B.yhi ∧ B.xhi < B.xlo+((N*r:ℕ):ℤ) ∧ B.yhi < B.ylo+((N*r:ℕ):ℤ)

theorem rectangle_pair_budget {β:ℝ}(bp:0<β):
    ∃ M:ℕ,1≤M ∧ ∀{ε:ℝ},0<ε→∃K n:ℕ,1≤K ∧ 1≤n ∧
    ∀{r t H N:ℕ}(D P Q:Rect), P.inside D → Q.inside D → P.fits N r → Q.fits N r →
      n≤r → K*(r+1)<t → 20≤t+2+r → M*(t+2+r)≤H →
      (∀a∈P.sites,∀z∈Q.sites,H+r<latticeDist a z) →
      (siteLaw critical).real {u | ∃b:Bool,
        ¬(across (D.sites∩{z|u z=b}) (P.grow r).sites (Q.grow r).sites ↔
          across (D.sites∩{z|u z=b}) P.sites Q.sites)}
        ≤ 8*((N:ℝ)*(ε*(r+1:ℕ)/t)+2*β):=by
  obtain ⟨M,mp,all⟩:=rectangle_terminal_budget bp
  refine ⟨M,mp,fun {ε} ep=>?_⟩
  obtain ⟨K,n,kp,np,side⟩:=all ep
  refine ⟨K,n,kp,np,fun {r t H N} D P Q pin qin pf qf nr big twenty scale sep=>?_⟩
  let bad (X:Set Site)(Y:Rect):Set Config:={u|∃b:Bool,
    ¬(across (D.sites∩{z|u z=b}) X (Y.grow r).sites ↔ across (D.sites∩{z|u z=b}) X Y.sites)}
  have first:(siteLaw critical).real (bad (P.grow r).sites Q)≤4*((N:ℝ)*(ε*(r+1:ℕ)/t)+2*β):=by
    apply side D Q (P.grow r).sites qin qf.1 qf.2.1 qf.2.2.1 qf.2.2.2 nr big twenty scale
    intro a ap z zq near
    obtain ⟨v,vp,d⟩:=P.grow_near pf.1 pf.2.1 r ap
    have low:=sep v vp z zq
    have small:latticeDist z a≤H:=near
    have triangle:=latticeDist_triangle z a v
    rw [latticeDist_comm v z] at low
    omega
  have second:(siteLaw critical).real (bad Q.sites P)≤4*((N:ℝ)*(ε*(r+1:ℕ)/t)+2*β):=by
    apply side D P Q.sites pin pf.1 pf.2.1 pf.2.2.1 pf.2.2.2 nr big twenty scale
    intro a aq z zp near
    have low:=sep z zp a aq;have small:latticeDist z a≤H:=near;omega
  have sub:{u : Config|∃b:Bool,
          ¬(across (D.sites∩{z|u z=b}) (P.grow r).sites (Q.grow r).sites ↔
            across (D.sites∩{z|u z=b}) P.sites Q.sites)}
          ⊆ bad (P.grow r).sites Q ∪ bad Q.sites P:=by
    rintro u ⟨b,miss⟩
    by_contra absent
    have h:across (D.sites∩{z|u z=b}) (P.grow r).sites (Q.grow r).sites ↔
      across (D.sites∩{z|u z=b}) (P.grow r).sites Q.sites:=by
      by_contra notIff;exact absent (.inl ⟨b,notIff⟩)
    have g:across (D.sites∩{z|u z=b}) Q.sites (P.grow r).sites ↔
      across (D.sites∩{z|u z=b}) Q.sites P.sites:=by
      by_contra notIff;exact absent (.inr ⟨b,notIff⟩)
    exact miss (h.trans ((across_transpose ..).trans (g.trans (across_transpose ..))))
  have ub:=(measureReal_mono (μ:=siteLaw critical) sub (measure_ne_top _ _)).trans (measureReal_union_le ..)
  linarith only [ub,first,second]

#print axioms Rect.grow_near
#print axioms rectangle_pair_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

