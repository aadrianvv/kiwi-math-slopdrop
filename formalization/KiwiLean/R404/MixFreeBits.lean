import KiwiLean.R404.MixDiskLimit

/-! # Independent cylinders in a likelihood comparison

For each assignment outside the observed annulus, apply the
one-disk estimate to the induced test inside. This preserves the
full probability of an additional independent event as a factor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {E F : Set Config} {S V : Set Site} {R ε : ℝ} {s r : ℕ}

def probe (A E : Set Config) := mass (A ∩ E) / mass A

def bitFix (x : V → Bool) (w : Config) : Config :=
  fun i => if h : i ∈ V then x ⟨i,h⟩ else w i

def atom (x : V → Bool) := {w : Config | readColors V w = x}

theorem atom_reads (x : V → Bool) : ReadsColors V (atom x) := by
  intro w v eq
  have he : readColors V w = readColors _ v := funext fun i => eq i.property
  exact iff_of_eq (congrArg (· = x) he)

theorem split_atoms [Fintype V] (em : MeasurableSet E) :
    mass E = ∑ x : V → Bool, mass (atom x ∩ E) := by
  have sep : Pairwise (Function.onFun Disjoint (fun x : V → Bool => atom x ∩ E)) :=
    fun _ _ ne => disjoint_left.mpr fun _ u v => ne (u.1.symm.trans v.1)
  have cover : (⋃ x : V → Bool, atom x ∩ E) = E := by
    ext w
    exact ⟨fun h => by obtain ⟨_,_,mem⟩ := mem_iUnion.mp h;exact mem,
      fun h => mem_iUnion.mpr ⟨_,rfl,h⟩⟩
  exact (congrArg mass cover.symm).trans
    (measureReal_iUnion_fintype sep (fun x => ((atom_reads x).measurableSet (toFinite _)).inter em))

theorem bitFix_reads (x : V → Bool) (e : ReadsColors S E) :
    ReadsColors (S \ V) (bitFix x ⁻¹' E) := by
  intro w v eq
  apply e
  intro z hz
  unfold bitFix
  by_cases h : z ∈ V
  · rw [dite_eq_left h,dite_eq_left h]
  rw [dite_eq_right h,dite_eq_right h]
  exact eq ⟨hz,h⟩

theorem atom_probe [Fintype V] {A : Set Config} {U : Set Site}
    (uf : U.Finite) (sf : S.Finite) (a : ReadsColors U A)
    (e : ReadsColors S E) (f : ReadsColors V F) (dis : Disjoint U V) :
    probe A (E ∩ F) = ∑ x : V → Bool, mass (atom x ∩ F) * probe A (bitFix x ⁻¹' E) := by
  have vf : V.Finite := toFinite _
  have ms := (a.measurableSet uf).inter ((e.measurableSet sf).inter (f.measurableSet vf))
  rw [probe,split_atoms (V:=V) ms,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq : atom x ∩ (A ∩ (E ∩ F)) = (atom x ∩ F) ∩ (A ∩ (bitFix x ⁻¹' E)) := by
    ext w
    by_cases h : w ∈ atom x
    · have yes : bitFix x w = w := by
        rw [← (show readColors V w = x from h)]
        ext z;unfold bitFix;split <;> rfl
      rw [mem_inter_iff,mem_inter_iff,mem_inter_iff,mem_inter_iff,mem_inter_iff,mem_inter_iff,
        mem_preimage,yes]
      tauto
    simp [h]
  have read : ReadsColors (U ∪ (S \ V)) (A ∩ (bitFix x ⁻¹' E)) := fun {_ _} he =>
    and_congr (a (he.mono subset_union_left)) (bitFix_reads x e (he.mono subset_union_right))
  have off : Disjoint V (U ∪ (S \ V)) :=
    disjoint_union_right.mpr ⟨dis.symm,disjoint_left.mpr fun _ h h' => h'.2 h⟩
  rw [eq,independent (E:=atom x ∩ F) vf (uf.union (sf.subset sdiff_subset)) off
    (fun {_ _} he => and_congr (atom_reads _ he) (f he)) read,probe,mul_div_assoc]

theorem weighted {z : Site} {A B : Set Config} {U : Set Site}
    (uf : U.Finite) (vf : V.Finite) (sf : S.Finite) (a : ReadsColors U A) (b : ReadsColors U B)
    (e : ReadsColors S E) (f : ReadsColors V F) (dis : Disjoint U V)
    (outside : ∀ i ∈ S \ V, r < latticeDist z i)
    (cmp : ∀ {G : Set Config}, (∃ T : Set Site, T.Finite ∧ ReadsColors T G ∧
      ∀ i ∈ T, r < latticeDist z i) → |probe A G - probe B G| < ε) :
    |probe A (E ∩ F) - probe B (E ∩ F)| ≤ mass F * ε := by
  let : Fintype V := vf.fintype
  rw [atom_probe uf sf a e f dis,atom_probe uf sf b e f dis,
    split_atoms (V:=V) (f.measurableSet vf),← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (mass_nn _)]
  exact mul_le_mul_of_nonneg_left (cmp ⟨_,sf.subset sdiff_subset,bitFix_reads x e,outside⟩).le
    (mass_nn _)

#print axioms weighted
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
