import KiwiLean.R404.Dec23SealedEntranceGeometry
import KiwiLean.R404.TriangularDyadicDecomposition
/-! Genuine finite-volume mass at some size in a quadratic band using
one real rectangle trial and one independently sealed exterior circuit.
No one-arm exponent or cluster-volume prior enters. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.CoarseEntropy
open KiwiLean.R398.Arm

private def band (r:ℕ) : Set Site :=
  {z|r/2 ≤ latticeDist 0 z} ∩ boxAround 0 r

private theorem seal_reads (r:ℕ) : ReadsColors (band r) (closedSeal r) := by
  intro ω ν eq
  have move {ω ν:Config} (eq:Set.EqOn ω ν (band r)) : ω∈closedSeal r→ν∈closedSeal r := by
    rintro ⟨C,c⟩
    exact ⟨C,fun x hx=>(eq (show x∈band r from ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩)).symm.trans (c x hx)⟩
  exact ⟨move eq,move eq.symm⟩

private theorem arm_reads (r:ℕ):ReadsColors (boxAround 0 r) (fullPlaneArm 0 r) := by
  intro ω ν same
  rw [fullPlaneArm_iff_localized,fullPlaneArm_iff_localized]
  have E:openSites ω∩boxAround 0 r=openSites ν∩boxAround 0 r := by
    ext x;constructor
    · rintro ⟨red,h⟩;exact ⟨(same h).symm.trans red,h⟩
    · rintro ⟨red,h⟩;exact ⟨(same h).trans red,h⟩
  rw [E]

private theorem separated (p:Icc (0:ℝ) 1) {S T:Set Site} (s:S.Finite) (t:T.Finite)
    (dis:Disjoint S T) {E F:Set Config} (e:ReadsColors S E) (f:ReadsColors T F) :
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F := by
  let U:Bool→Set Site:=fun i=>if i then T else S
  let V:Bool→Set Config:=fun i=>if i then F else E
  have fin(i:Bool):(U i).Finite:=by cases i;exacts [s,t]
  have read(i:Bool):ReadsColors (U i) (V i):=by cases i;exacts [e,f]
  have d:Pairwise (Disjoint on U):=by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  have h:=siteLaw_iInter_eq_prod_of_disjoint_support p U d fin V read
  have eq:(⋂i,V i)=E∩F:=by ext ω;simp [V,Bool.forall_bool]
  rw [eq] at h
  simpa [V,mul_comm] using h

theorem finite_quadratic_atom (p:Icc (0:ℝ) 1) {L W:ℕ} (lp:0<L) (lw:L ≤ W)
    {s q:ℝ} (_s0:0 ≤ s) (q0:0 ≤ q)
    (strip:s ≤ (siteLaw p).real (horizontalRect 0 0 W L))
    (closed:q ≤ (siteLaw p).real (closedSeal (4*L))) :
    ∃a:ℕ,L ≤ a ∧ a ≤ 81*L^2 ∧ s*q ≤ (164*(L:ℝ)^3)*fullVolumeMass p a := by
  let E:=fullPlaneArm 0 L ∩ closedSeal (4*L)
  have f:(band (4*L)).Finite:=(finite_boxAround 0 _).subset inter_subset_right
  have dis:Disjoint (boxAround 0 L) (band (4*L)):=by
    apply Set.disjoint_left.mpr
    intro x h b
    change latticeDist 0 x ≤ L at h
    have H:(4*L)/2 ≤ latticeDist 0 x:=b.1
    omega
  have independent := separated p (finite_boxAround 0 L) f dis (arm_reads L) (seal_reads _)
  have lower:s*q ≤ ((L:ℝ)+1)*(siteLaw p).real E := by
    rw [show (siteLaw p).real E=_ from independent,←mul_assoc]
    exact mul_le_mul (strip.trans (crossing_le_entrance_arms p lw)) closed q0 (by positivity)
  let B:=(2*(4*L)+1)^2
  have lb : L ≤ B := by dsimp only [B];nlinarith only [Nat.zero_le (L*L)]
  let I:=Finset.Icc L B
  obtain ⟨a,ha,top⟩:=Finset.exists_max_image I (fullVolumeMass p) ⟨L,Finset.mem_Icc.mpr ⟨le_rfl,lb⟩⟩
  have cap: E⊆⋃j:I,{ω:Config|clusterVolume ω=((j.val:ℕ):ℕ∞)} := by
    intro ω h
    obtain ⟨a,la,ab,sz⟩:=sealed_arm_cardinality h.1 h.2
    exact Set.mem_iUnion.mpr ⟨⟨a,Finset.mem_Icc.mpr ⟨la,ab⟩⟩,sz⟩
  have counts: Fintype.card I ≤ B+1 := by rw [Fintype.card_coe,Nat.card_Icc];omega
  have upper:(siteLaw p).real E  ≤  ((B:ℝ)+1)*fullVolumeMass p a := by
    calc _  ≤  (siteLaw p).real (⋃j:I,{ω:Config|clusterVolume ω=((j.val:ℕ):ℕ∞)}) := measureReal_mono cap (measure_ne_top _ _)
         _  ≤  ∑j:I,fullVolumeMass p j.val := measureReal_iUnion_fintype_le _
         _  ≤  ∑_j:I,fullVolumeMass p a := Finset.sum_le_sum (fun j _=>top j.val j.property)
         _ = (Fintype.card I:ℝ)*fullVolumeMass p a := by simp
         _  ≤  _ := mul_le_mul_of_nonneg_right (by exact_mod_cast counts) measureReal_nonneg
  have Bcap:B ≤ 81*L^2 := by
    dsimp only [B]
    have z:2*(4*L)+1 ≤ 9*L:=by omega
    exact (Nat.pow_le_pow_left z 2).trans_eq (by ring)
  refine ⟨a,(Finset.mem_Icc.mp ha).1,((Finset.mem_Icc.mp ha).2).trans Bcap,?_⟩
  have lx:1 ≤ (L:ℝ):=by exact_mod_cast lp
  have Bbound:(B:ℝ)+1 ≤ 82*(L:ℝ)^2:=by
    have b:(B:ℝ) ≤ 81*(L:ℝ)^2:=by exact_mod_cast Bcap
    nlinarith only [b,lx,sq_nonneg ((L:ℝ)-1)]
  have lbound:(L:ℝ)+1 ≤ 2*(L:ℝ):=by linarith
  calc s*q  ≤  ((L:ℝ)+1)*((B+1)*fullVolumeMass p a) := lower.trans (mul_le_mul_of_nonneg_left upper (by positivity))
       _ = (((L:ℝ)+1)*((B:ℝ)+1))*fullVolumeMass p a := by ring
       _  ≤  (2*(L:ℝ)*(82*(L:ℝ)^2))*fullVolumeMass p a :=
         mul_le_mul_of_nonneg_right (mul_le_mul lbound Bbound (by positivity) (by positivity)) measureReal_nonneg
       _ = _ := by ring

#print axioms finite_quadratic_atom
end KiwiLean.R404.Triangular.CoarseEntropy
