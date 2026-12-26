import KiwiLean.R404.Dec26AtlasRoads
import KiwiLean.R404.Dec26TwoOrientationBank
import KiwiLean.R404.Dec26PositivePanelLimit

/-! The integer winding programme is scale-independent even though its
actual white paths and contact points need not agree across any pair of
meshes. No dilation of a unit lattice EDGE is assumed. The finite
conjunction prices are ordinary same-field input prices. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def magnify (n:ℕ)(v:Site):Site:=(v.1*n,v.2*n)
theorem site_scaled (A:Rect){n:ℕ}(p:0<n)(v:Site):
    magnify n v∈(Frame.scaleRect A n).sites ↔ v∈A.sites:=by
  have pos:0<(n:ℤ):=by exact_mod_cast p
  change (_*_≤_*_ ∧ _*_≤_*_ ∧ _*_≤_*_ ∧ _*_≤_*_) ↔ _
  simp only [mul_le_mul_iff_left₀ pos]
  rfl
theorem overlap_scaled (A B:Rect){n:ℕ}(p:0<n):
    ((Frame.scaleRect A n).sites∩(Frame.scaleRect B n).sites).Nonempty↔(A.sites∩B.sites).Nonempty:=by
  have pos:0<(n:ℤ):=by exact_mod_cast p
  constructor
  · rintro ⟨z,al,bl⟩
    change A.xlo*n≤z.1 ∧ z.1≤A.xhi*n ∧ A.ylo*n≤z.2 ∧ z.2≤A.yhi*n at al
    change B.xlo*n≤z.1 ∧ z.1≤B.xhi*n ∧ B.ylo*n≤z.2 ∧ z.2≤B.yhi*n at bl
    refine ⟨(max A.xlo B.xlo,max A.ylo B.ylo),?_,?_⟩
    · exact ⟨le_max_left ..,max_le ((mul_le_mul_iff_left₀ pos).mp (al.1.trans al.2.1))
        ((mul_le_mul_iff_left₀ pos).mp (bl.1.trans al.2.1)),le_max_left ..,
        max_le ((mul_le_mul_iff_left₀ pos).mp (al.2.2.1.trans al.2.2.2))
          ((mul_le_mul_iff_left₀ pos).mp (bl.2.2.1.trans al.2.2.2))⟩
    exact ⟨le_max_right ..,max_le ((mul_le_mul_iff_left₀ pos).mp (al.1.trans bl.2.1))
      ((mul_le_mul_iff_left₀ pos).mp (bl.1.trans bl.2.1)),le_max_right ..,
      max_le ((mul_le_mul_iff_left₀ pos).mp (al.2.2.1.trans bl.2.2.2))
        ((mul_le_mul_iff_left₀ pos).mp (bl.2.2.1.trans bl.2.2.2))⟩
  rintro ⟨u,ua,ub⟩
  exact ⟨_,(site_scaled A p u).mpr ua,(site_scaled B p u).mpr ub⟩

theorem phase_scaled (D:Rect){n:ℕ}(p:0<n)(x y u:Site):
    twoPhase (Frame.scaleRect D n) (magnify n x) (magnify n y) (magnify n u)=twoPhase D x y u:=by
  have pos:0<(n:ℤ):=by exact_mod_cast p
  simp only [twoPhase,roomPhase,Frame.scaleRect,magnify,mul_le_mul_iff_left₀ pos,mul_lt_mul_iff_left₀ pos]

theorem offset_scaled (A B:Rect){n:ℕ}(pos:0<n)(x y:Site)
    (ax:x∉A.sites)(ay:y∉A.sites)(bx:x∉B.sites)(by':y∉B.sites):
    offset (Frame.scaleRect A n) (Frame.scaleRect B n) (magnify n x) (magnify n y)=offset A B x y:=by
  by_cases some:(A.sites∩B.sites).Nonempty
  · obtain ⟨z,za,zb⟩:=some
    rw [offset_at A B x y ax ay bx by' (show z∈A.sites∩B.sites from ⟨za,zb⟩)]
    rw [offset_at _ _ _ _ (fun h=>ax ((site_scaled A pos x).mp h)) (fun h=>ay ((site_scaled A pos y).mp h))
      (fun h=>bx ((site_scaled B pos x).mp h)) (fun h=>by' ((site_scaled B pos y).mp h))
      (show magnify n z∈(Frame.scaleRect A n).sites∩(Frame.scaleRect B n).sites from
        ⟨(site_scaled A pos z).mpr za,(site_scaled B pos z).mpr zb⟩),phase_scaled A pos,phase_scaled B pos]
  have none:=fun z=>some ((overlap_scaled A B pos).mp z)
  simp only [offset,dite_eq_right none,dite_eq_right some]

/-- Joint finite all-YES road cylinder prices determine the graph's
signed-winding read at all magnifications. The formula is one fixed
finite Boolean function, not a random table changing with n. -/
theorem signed_program_limit {Ω ι κ:Type*}[MeasurableSpace Ω][Fintype κ]
    (μ:ℕ→Measure Ω)[∀n,IsFiniteMeasure (μ n)] (E:ℕ→κ→Set Ω)
    (me:∀n e,MeasurableSet (E n e))
    (all:∀G:Finset κ,∃p:ℝ,Tendsto (fun n=>(μ n).real (cylinder (E n) G ∅)) atTop (𝓝 p))
    (src dst:κ→ι)(A:κ→Rect)(B:ι→Rect)(x y:Site)
    (ax:∀e,x∉(A e).sites)(ay:∀e,y∉(A e).sites)(bx:∀i,x∉(B i).sites)(by':∀i,y∉(B i).sites):
    let w:=fun n e=>offset (Frame.scaleRect (A e) (n+1)) (Frame.scaleRect (B (dst e)) (n+1))
        (magnify (n+1) x) (magnify (n+1) y)-
      offset (Frame.scaleRect (A e) (n+1)) (Frame.scaleRect (B (src e)) (n+1))
        (magnify (n+1) x) (magnify (n+1) y)
    ∃p:ℝ,Tendsto (fun n=>(μ n).real {ω|loopVote src dst (w n) (fun e=>ω∈E n e)}) atTop (𝓝 p):=by
  let weight:=fun e=>offset (A e) (B (dst e)) x y-offset (A e) (B (src e)) x y
  let programme:=fun bits:κ→Bool=>loopVote src dst weight (fun e=>bits e=true)
  obtain ⟨v,hv⟩:=finite_formula_from_positive μ E me all programme
  refine ⟨v,hv.congr ?_⟩
  intro n
  apply congrArg (μ n).real
  ext ω
  simp only [programme,wireBits,mem_ofPred_eq,decide_eq_true_eq]
  have w (e:κ)(i:ι):offset (Frame.scaleRect (A e) (n+1)) (Frame.scaleRect (B i) (n+1))
      (magnify (n+1) x) (magnify (n+1) y)=offset (A e) (B i) x y:=
    offset_scaled (A e) (B i) (Nat.succ_pos n) x y (ax e) (ay e) (bx i) (by' i)
  simp only [w,weight]

#print axioms offset_scaled
#print axioms signed_program_limit
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
