import KiwiLean.R404.Dec26ProgramCoefficients
/-! One SINGLE fixed Boolean function and ONE finite list of physical
white segment queries work across arbitrarily fine integer meshes.
All joint all-yes cylinder prices on the original iid sample suffice.
No independence of observations or dilation of discrete paths is used. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def atomEvent {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r n:ℕ)(v:Atom ρ N):Set Config:=
 {ω|SingleMove.linkRead (Frame.scaleRect (atomBoard D cent d v) n)
    (Frame.scaleRect (atomPorts D cent d r v).1 n) (Frame.scaleRect (atomPorts D cent d r v).2 n) true ω}

theorem atom_observed {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r n:ℕ)(v:Atom ρ N)(ω:Config):
    observed (Frame.scaleRect D n) (fun j=>magnify n (cent j)) (n*d) (n*r) ω v ↔ω∈atomEvent D cent d r n v:=by
  simp only [observed,atom_board_scaled,atom_ports_scaled,atomEvent,mem_ofPred_eq]

theorem atomEvent_measurable {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r n:ℕ)(v:Atom ρ N):
    MeasurableSet (atomEvent D cent d r n v):=by
  let V:=Frame.scaleRect (atomBoard D cent d v) n
  let a:=Frame.scaleRect (atomPorts D cent d r v).1 n
  let b:=Frame.scaleRect (atomPorts D cent d r v).2 n
  let W:Config→Set Site:=fun ω=>V.sites∩{z|ω z=true}
  change MeasurableSet {ω|across (W ω) a.sites b.sites}
  have eq:{ω|across (W ω) a.sites b.sites}=⋃i:a.sites×b.sites,{ω|Walk (W ω) i.1.val i.2.val}:=by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩=>⟨(⟨x,hx⟩,⟨y,hy⟩),w⟩,fun ⟨i,w⟩=>⟨_,i.1.2,_,i.2.2,w⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro i
  apply measurableSet_walk
  intro z
  by_cases hit:z∈V.sites
  · have same:{ω|z∈W ω}=(fun ω:Config=>ω z) ⁻¹' ({true}:Set Bool):=by
      ext w;simp only [W,mem_ofPred_eq,mem_inter_iff,hit,true_and,mem_preimage,mem_singleton_iff]
    exact same ▸ (measurableSet_singleton true).preimage (measurable_pi_apply z)
  simp [W,hit]

theorem weight_dilated {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r H:ℕ)(x y:Site)
    {n:ℕ}(np:0<n)(hp:0<H)
    (rooms:∀j,x∉(Rect.box (cent j) (2*d)).sites ∧ y∉(Rect.box (cent j) (2*d)).sites)
    (gates:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) H).sites ∧ y∉(Rect.box (vertexCenter cent d r i) H).sites):
    (wallAtlas (Frame.scaleRect D n) (fun j=>magnify n (cent j)) N (n*d) (n*r) (n*H-1)).legWeight (magnify n x) (magnify n y)=
      (wallAtlas D cent N d r (H-1)).legWeight x y:=by
  funext e
  have nh:n*H-1+1=n*H:=by have z:=Nat.mul_pos np hp;omega
  have hh:H-1+1=H:=by omega
  change offset (Rect.box _ _) (Rect.box _ _) _ _-offset (Rect.box _ _) (Rect.box _ _) _ _=_
  unfold Atlas.legWeight
  dsimp only [wallAtlas,Atlas.restrictPatch,finiteAtlas]
  rw [nh,hh,room_box_scaled,vertex_scaled,vertex_scaled,box_scaled,box_scaled]
  rw [offset_scaled _ _ np x y (rooms e.1).1 (rooms e.1).2 (gates e.2.2).1 (gates e.2.2).2,
    offset_scaled _ _ np x y (rooms e.1).1 (rooms e.1).2 (gates e.2.1).1 (gates e.2.1).2]

theorem fixed_read_program {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r H k:ℕ)(x y:Site)
    {n:ℕ}(np:0<n)(hp:0<H)
    (rooms:∀j,x∉(Rect.box (cent j) (2*d)).sites ∧ y∉(Rect.box (cent j) (2*d)).sites)
    (gates:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) H).sites ∧ y∉(Rect.box (vertexCenter cent d r i) H).sites)
    (T:Atom ρ N→Prop):
    readProgram (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
      (fun j=>magnify n (cent j)) (n*d) (n*r) (n*H-1) (n*k) (magnify n x) (magnify n y) T ↔
      readProgram D P Q cent d r (H-1) k x y T:=by
  unfold readProgram
  dsimp only
  rw [weight_dilated D cent d r H x y np hp rooms gates]
  have preds: (fun e:ChartLeg ρ N=>(wallAtlas (Frame.scaleRect D n) (fun j=>magnify n (cent j)) N (n*d) (n*r) (n*H-1)).feasible e ∧
      atomLeg (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
        (fun j=>magnify n (cent j)) (n*d) (n*r) (n*H-1) (n*k) T e)=
      (fun e:ChartLeg ρ N=>(wallAtlas D cent N d r (H-1)).feasible e ∧atomLeg D P Q cent d r (H-1) k T e):=by
    funext e
    apply propext
    exact and_congr_right (fun _=>atom_leg_scaled D P Q cent d r H k T e np hp)
  rw [preds]

theorem actual_positive_program_price {ρ:Type*}[Fintype ρ]{N:ℕ}(D P Q:Rect)(cent:ρ→Site)
    (d r H k:ℕ)(x y:Site)(hp:0<H)
    (rooms:∀j,x∉(Rect.box (cent j) (2*d)).sites ∧ y∉(Rect.box (cent j) (2*d)).sites)
    (gates:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) H).sites ∧ y∉(Rect.box (vertexCenter cent d r i) H).sites)
    (μ:ℕ→Measure Config)[∀n,IsFiniteMeasure (μ n)]
    (positive:∀G:Finset (Atom ρ N),∃z:ℝ,Tendsto
      (fun n=>(μ n).real (cylinder (atomEvent D cent d r (n+1)) G ∅)) atTop (𝓝 z)):
    ∃z:ℝ,Tendsto (fun n=>(μ n).real {ω|readProgram (N:=N) (Frame.scaleRect D (n+1)) (Frame.scaleRect P (n+1))
      (Frame.scaleRect Q (n+1)) (fun j=>magnify (n+1) (cent j)) ((n+1)*d) ((n+1)*r) ((n+1)*H-1) ((n+1)*k)
      (magnify (n+1) x) (magnify (n+1) y)
      (observed (Frame.scaleRect D (n+1)) (fun j=>magnify (n+1) (cent j)) ((n+1)*d) ((n+1)*r) ω)}) atTop (𝓝 z):=by
  let prog:=fun bits:Atom ρ N→Bool=>readProgram D P Q cent d r (H-1) k x y (fun e=>bits e=true)
  obtain ⟨z,close⟩:=finite_formula_from_positive μ (fun n=>atomEvent D cent d r (n+1))
    (fun n e=>atomEvent_measurable D cent d r (n+1) e) positive prog
  refine ⟨z,close.congr ?_⟩
  intro n
  apply congrArg (μ n).real
  ext ω
  simp only [mem_ofPred_eq,prog]
  rw [fixed_read_program D P Q cent d r H k x y (Nat.succ_pos n) hp rooms gates]
  have facts:(fun e:Atom ρ N=>wireBits (atomEvent D cent d r (n+1)) ω e=true)=
      observed (Frame.scaleRect D (n+1)) (fun j=>magnify (n+1) (cent j)) ((n+1)*d) ((n+1)*r) ω:=by
    funext e
    simpa only [wireBits,decide_eq_true_eq] using propext (atom_observed D cent d r (n+1) e ω).symm
  rw [facts]

#print axioms fixed_read_program
#print axioms actual_positive_program_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
