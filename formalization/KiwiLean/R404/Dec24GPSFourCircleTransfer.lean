import KiwiLean.R404.Dec24GPSFourBoxWords
import KiwiLean.R404.Dec24DiskBoundaryCoasts
import KiwiLean.R404.Dec23EuclideanMaxRadius
/-! Colored four-arm events at two actual discrete circles in the sense of
Du–Gao–Li–Zhuang, arXiv:2205.15901, §2.2 and equation (1.6). No alternation
is imposed. Only the sites inside the annulus are assigned colors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter Function MeasureTheory Clock Pivotal
open scoped ENNReal Topology
def mixedFourAnnulus (I O:Set Site) : Set Config :=
 {ω| ∃ (colors:Fin 4→Bool)(V:Fin 4→Set Site), fourPoly colors ∧ Pairwise (Disjoint on V) ∧
   (∀ i z,z∈V i→ω z=colors i) ∧ ∀ i, ∃ a b,(∃u∈I,adjacent a u) ∧
      b∈innerCoast O ∧ Walk (V i∩(O\I)) a b}

theorem walk_inside_annulus {I O V:Set Site}{x y:Site}
    (xi:x∈I)(xo:x∈O)(near:∀ u∈I,∀v,adjacent u v→v∈O)(out:y∉O)(p:Walk V x y) :
    ∃a b,(∃u∈I,adjacent a u) ∧ b∈innerCoast O ∧ Walk (V∩(O\I)) a b := by
  obtain ⟨b,bc,tr⟩:=firstCoast xo p (Or.inl out)
  have bn:b∉I:=by
    obtain ⟨_,v,bv,vo⟩:=bc
    exact fun bi=>vo (near b bi v bv)
  rcases tr.symm.stay_or_first_exit (D:=Iᶜ) bn with path|⟨a,u,path,au,_,ui⟩
  · exact False.elim (path.target_mem.2 xi)
  · refine ⟨a,b,⟨u,by simpa only [mem_compl_iff,not_not] using ui,au⟩,bc,path.symm.mono ?_⟩
    exact fun _ h=>⟨h.1.1,h.1.2,h.2⟩

theorem four_word_to_actual_annulus {C a:ℝ}{I O:Set Site}{k:ℕ}
    (inner:BoundaryCircle I a C)(outer:BoundaryCircle O ((k:ℝ)/4) C)
    (low:4<a-(C+1))(gap:a+(C+1)+1 < (k:ℝ)/4-(C+1))
    (endGap:(k:ℝ)/4+(C+1)<((k:ℝ)-1)/2)(free:Bool)(s:FourWords) :
    fourCyclic free k s.val ⊆ mixedFourAnnulus I O := by
  rintro ω ⟨V,P,dis,_,_,h,color⟩
  let c:=fun i=>s.val (i+h)
  have both:fourPoly c:=by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=s.2
    exact ⟨⟨i-h,by simpa [c] using hi⟩,⟨j-h,by simpa [c] using hj⟩⟩
  refine ⟨c,fun i=>V i∩axialInterior 0 1 k,both,dis,color,?_⟩
  intro i
  have n1:latticeDist 0 (P i).first≤2:=by
    simpa only [(P i).entryLevel] using lattice_step 0 (P i).entryStep
  have a1:euclideanRadius (P i).first≤4:=by
    have H:=euclideanRadius_le_two_siteRadius (P i).first
    have a1':(latticeDist 0 (P i).first:ℝ)≤2:=by exact_mod_cast n1
    simp only [latticeDist,sub_zero] at a1'
    linarith only [H,a1']
  have ni : k≤latticeDist 0 (P i).last+1:=by
    simpa only [(P i).exitLevel] using lattice_step 0 (P i).exitStep
  have za:(siteRadius (P i).last:ℝ)≤2*euclideanRadius (P i).last :=
    latticeRadius_le_twice_euclidean _
  have z1:(k:ℝ)≤(latticeDist 0 (P i).last:ℝ)+1:=by exact_mod_cast ni
  simp only [latticeDist,sub_zero] at z1
  have out:(P i).last∉O:=by
    intro mem;linarith only [outer.outer mem,za,z1,endGap]
  have near:∀z∈I,∀u,adjacent z u→u∈O:=by
    intro z zi u zu
    exact outer.inner (by linarith only [inner.outer zi,adjacent_euclideanRadius_le zu,gap])
  have fi:=inner.inner (a1.trans_lt low)
  exact walk_inside_annulus fi (outer.inner (by linarith only [inner.outer fi,gap]))
    near out (P i).traverse

/-- Only the upper half of the two-sided bound (1.6) at fixed positive
inner radius, not a sharp prefactor for a nonalternating word. -/
def DGLZMixedFour (D:ℝ→Set Site):Prop :=
 ∀a:ℝ,1≤a→ ∃ A:ℝ,0≤A ∧ ∀ᶠ R:ℝ in atTop,
   (siteLaw KiwiLean.R398.Arm.critical).real (mixedFourAnnulus (D a) (D R)) ≤ A*R^(-(5/4:ℝ))

theorem four_word_power {D:ℝ→Set Site}{C:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,BoundaryCircle (D R) R C)(source:DGLZMixedFour D):
    ∃A:ℝ,0≤A ∧ ∀ᶠ k:ℕ in atTop,∀free (s:FourWords),
      (siteLaw KiwiLean.R398.Arm.critical).real (fourCyclic free k s.val) ≤ A*(k:ℝ)^(-(5/4:ℝ)) := by
  obtain ⟨a,inner,ap,low⟩ := (circles.and ((eventually_ge_atTop (1:ℝ)).and (eventually_gt_atTop (4+(C+1))))).exists
  obtain ⟨A,ap0,src⟩:=source a ap
  let e:=-(5/4:ℝ)
  let Z:=A/(4:ℝ)^e
  have lim:Tendsto (fun n:ℕ=>(n:ℝ)/4) atTop atTop:=by
    simpa [div_eq_mul_inv,mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<(4:ℝ)⁻¹ by norm_num)
  refine ⟨Z,div_nonneg ap0 (Real.rpow_nonneg (by norm_num) _),?_⟩
  filter_upwards [lim.eventually circles,lim.eventually src,lim.eventually_gt_atTop (a+2*(C+1)+1),
      lim.eventually_gt_atTop ((C+1)+1)] with k outer bound large bnd free s
  have sub:=four_word_to_actual_annulus inner outer (by linarith only [low])
    (by linarith only [large]) (by linarith only [bnd]) free s
  calc _ ≤ _ := measureReal_mono sub
       _ ≤ _ := bound
       _ = _ := by dsimp only [Z,e]; rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)];ring
#print axioms four_word_power
end KiwiLean.R404.Triangular.OrdinaryArms
end
