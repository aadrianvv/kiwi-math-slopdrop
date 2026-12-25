import KiwiLean.R404.Dec25CorridorRectangleOrientPrice

/-! A single increasing dilation of an arbitrary closed rectangular
terminal (including a segment or point) in a rectangular leaf. A
width of one lattice layer and a coincident domain side are permitted.
The discrepancy costs at most four flat side estimates on the very
same critical realization, no transverse conditioning. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore KiwiLean.R398.Arm
open scoped Classical BigOperators

theorem rectangle_terminal_budget {β:ℝ}(bp:0<β):
    ∃ M:ℕ,1≤M ∧ ∀{ε:ℝ},0<ε→∃K n:ℕ,1≤K ∧ 1≤n ∧
    ∀{r t H N:ℕ}(D B:Rect)(P:Set Site),
      B.inside D → B.xlo≤B.xhi → B.ylo≤B.yhi →
      B.xhi < B.xlo+((N*r:ℕ):ℤ) → B.yhi < B.ylo+((N*r:ℕ):ℤ) →
      n≤r → K*(r+1)<t → 20≤t+2+r → M*(t+2+r)≤H →
      (∀a∈P,∀z∈B.sites,a∉boxAround z H) →
      (siteLaw critical).real {u | ∃b:Bool,
        ¬(across (D.sites∩{z|u z=b}) P (B.grow r).sites ↔ across (D.sites∩{z|u z=b}) P B.sites)}
        ≤ 4*((N:ℝ)*(ε*(r+1:ℕ)/t)+2*β):=by
  obtain ⟨M,mp,all⟩:=oriented_rectangle_budget bp
  refine ⟨M,mp,fun {ε} ep=>?_⟩
  obtain ⟨K,n,kp,np,side⟩:=all ep
  refine ⟨K,n,kp,np,fun {r t H N} D B P inside bx by' wide high nr big twenty scale sep=>?_⟩
  let E:=fun j:Bool×Bool=>{u:Config|∃b:Bool,
     ¬(across (D.sites∩{z|u z=b}) P (B.sideApron j.1 j.2 r) ↔
       across (D.sites∩{z|u z=b}) P (B.sideRead j.1 j.2))}
  have one(j:Bool×Bool):(siteLaw critical).real (E j)≤(N:ℝ)*(ε*(r+1:ℕ)/t)+2*β:=by
    apply side D B P j.1 j.2 inside bx by' _ nr big twenty scale sep
    obtain ⟨s,v⟩:=j
    cases s <;> cases v <;> simp only [Rect.axes,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have sub:{u : Config| ∃b:Bool,¬(across (D.sites∩{z|u z=b}) P (B.grow r).sites ↔
      across (D.sites∩{z|u z=b}) P B.sites)} ⊆ ⋃j,E j:=by
    rintro u ⟨b,miss⟩
    have back:across (D.sites∩{z|u z=b}) P B.sites → across (D.sites∩{z|u z=b}) P (B.grow r).sites:=by
      rintro ⟨x,px,y,byy,w⟩;exact ⟨x,px,y,B.self_grow r byy,w⟩
    have bad:across (D.sites∩{z|u z=b}) P (B.grow r).sites ∧ ¬across (D.sites∩{z|u z=b}) P B.sites:=by tauto
    rcases B.across_or_apron r bad.1 with h|⟨s,v,read⟩
    · exact (bad.2 h).elim
    apply mem_iUnion.mpr;refine ⟨(s,v),b,fun h=>?_⟩
    obtain ⟨x,px,y,byy,w⟩:=h.mp read
    exact bad.2 ⟨_,px,_,B.side_subset by' bx s v byy,w⟩
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le _).trans
  calc ∑j, (siteLaw critical).real (E j) ≤ ∑ _j:Bool×Bool, ((N:ℝ)*(ε*(r+1:ℕ)/t)+2*β) :=
        Finset.sum_le_sum (fun j _=>one j)
    _ = _ :=by simp [Fintype.card_prod];ring

#print axioms rectangle_terminal_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
