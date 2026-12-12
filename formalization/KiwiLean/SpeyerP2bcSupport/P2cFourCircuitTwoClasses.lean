module

public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitTriple

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

def FourPairType.same {M : Matroid E} {C D F : Set E}
    (t : FourPairType M C D) (s : FourPairType M C F) : Prop :=
  s.left=t.left ∨ s.left=t.right

omit [Fintype E] in
theorem same_four_type_common_circuits {M : Matroid E} {C D F : Set E} {t : FourPairType M C D}
    {s : FourPairType M C F} (h : t.same s) :
    M.IsCircuit (t.left∪F) ∧ M.IsCircuit (t.right∪F) := by
  have B (A Z : Set E) (hd : Disjoint A Z) (hU : A∪Z=C) : C\A=Z := by
    rw [←hU,union_sdiff_cancel_left hd.inter_eq.subset]
  have Bs := B s.left s.right s.split s.cover
  rcases h with q|q
  · have H : s.right=t.right := Bs.symm.trans (q ▸ B t.left t.right t.split t.cover)
    exact ⟨by rw [union_comm,←q]; exact s.lCircuit,by rw [union_comm,←H]; exact s.rCircuit⟩
  · have H : s.right=t.left := Bs.symm.trans (q ▸ B t.right t.left t.split.symm
      ((union_comm _ _).trans t.cover))
    exact ⟨by rw [union_comm,←H]; exact s.rCircuit,by rw [union_comm,←q]; exact s.lCircuit⟩

set_option maxHeartbeats 1500000 in
/-- Two different contracted parallel classes cannot both supply these pairs
when a longest circuit has four elements. -/
theorem four_circuit_two_classes_contradiction (M : Matroid E) {C D : Set E}
    (t : FourPairType M C D) (hC : M.IsCircuit C) (hc4 : C.ncard=4)
    (hd2 : D.ncard=2) (hdC : Disjoint C D) (hDI : M.Indep D)
    (hMax : ∀ J,M.IsCircuit J→J.ncard≤ C.ncard)
    (hShort : ∀ J,(M ／ C).IsCircuit J→J.ncard≤2)
    (nlD : ∀ x∈D,(M ／ C).IsNonloop x)
    {a b c : E} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hu : M.Indep {a,b,c}) (huC : Disjoint C ({a,b,c}:Set E)) (hdU : Disjoint D ({a,b,c}:Set E))
    (nlU : ∀ x∈({a,b,c}:Set E),(M ／ C).IsNonloop x)
    (hucl : ({a,b,c}:Set E)⊆(M ／ C).closure {a})
    (hxcl : ∀ x∈D,x∉(M ／ C).closure {a})
    (types : ∀ x∈({a,b,c}:Set E),∀ y∈({a,b,c}:Set E),x≠y→Nonempty (FourPairType M C ({x,y}:Set E))) :
    False := by
  let U : Set E := {a,b,c}
  change M.Indep U at hu
  change Disjoint C U at huC
  change Disjoint D U at hdU
  have rankNo (x y z : E) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
      (hU : ({x,y,z}:Set E)=U)
      (s₁ : FourPairType M C ({x,y}:Set E)) (s₂ : FourPairType M C ({x,z}:Set E)) :
      ¬((t.same s₁ ∧ t.same s₂) ∨ (¬t.same s₁ ∧ ¬t.same s₂)) := by
    rintro (⟨hs₁,hs₂⟩|⟨hs₁,hs₂⟩)
    · have h₁ := same_four_type_common_circuits hs₁
      have h₂ := same_four_type_common_circuits hs₂
      have hiL : M.Indep t.left := hC.ssubset_indep ((fourPairType_left_subset t).ssubset_of_ne (by
        intro q
        have h := t.lcard
        rw [q,hc4] at h; contradiction))
      have hiR : M.Indep t.right := hC.ssubset_indep ((fourPairType_right_subset t).ssubset_of_ne (by
        intro q
        have h := t.rcard
        rw [q,hc4] at h; contradiction))
      have hhL := two_circuits_over_pair_force_span M hiL t.lcard hxy hxz hyz (hU.symm ▸ hu)
        ((hU.symm ▸ huC).mono_left (fourPairType_left_subset t)) h₁.1 h₂.1
      have hhR := two_circuits_over_pair_force_span M hiR t.rcard hxy hxz hyz (hU.symm ▸ hu)
        ((hU.symm ▸ huC).mono_left (fourPairType_right_subset t)) h₁.2 h₂.2
      have hCU : C⊆M.closure U := by
        have h' := union_subset hhL hhR
        rw [hU] at h'
        exact Eq.mp (congrArg (fun V : Set E=> V⊆M.closure U) t.cover) h'
      have HR := zRank_mono M hCU
      have rC := circuit_zRank_add_one hC
      rw [zCard_ncard,hc4] at rC
      have rU : zRank M U=3 := by
        rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank hu,zCard_ncard]
        rw [show U=insert a ({b,c}:Set E) from rfl,ncard_insert_of_notMem (by simp [hab,hac]),ncard_pair hbc]
        rfl
      have hR : zRank M (C∪U)=3 := by
        have K := zRank_mono M (union_subset hCU (M.subset_closure U hu.subset_ground))
        have L := zRank_mono M (subset_union_right : U⊆C∪U)
        have rcl : zRank M (M.closure U)=3 := by simpa [zRank] using rU
        omega
      have GU : U⊆M.E\C := subset_sdiff.mpr ⟨hu.subset_ground,huC.symm⟩
      have HV := zRank_contract_add M hC.subset_ground GU
      rw [union_comm,hR] at HV
      have Ha : zRank (M ／ C) ({a}:Set E)=1 := by simp [zRank,(nlU a (by simp)).eRk_eq]
      have hle := zRank_mono (M ／ C) (singleton_subset_iff.mpr (show a∈U by simp [U]))
      omega
    · have nl (x : E) (hx : x∈U) : (M ／ C).IsNonloop x := nlU x hx
      have cross (x : E) (hx : x∈D) (y : E) (hy : y∈U) : ¬(M ／ C).IsCircuit {x,y} := by
        intro H
        have hxy : x≠y := fun e=> disjoint_left.mp hdU hx (e.symm ▸ hy)
        have e₁ := ((nlD x hx).closure_eq_closure_iff_isCircuit_of_ne hxy).mpr H
        have e₂ := (nlU y hy).closure_eq_of_mem_closure (hucl hy)
        exact hxcl x hx ((e₁.trans e₂) ▸ (M ／ C).mem_closure_self x (nlD x hx).mem_ground)
      have get {i j : E} (hij : i≠j) (hi : i∈U) (hj : j∈U)
          (s : FourPairType M C ({i,j}:Set E)) (hs : ¬t.same s) : M.IsCircuit (D∪{i,j}) := by
        have J : ({i,j}:Set E)⊆U := pair_subset hi hj
        exact crossing_distinct_four_types M t s hc4 hd2 (ncard_pair hij) hdC (huC.mono_right J)
          (hdU.mono_right J) hMax hShort nlD (fun x hx=> nl x (J hx)) (fun x hx y hy=> cross x hx y (J hy))
          (fun q=> hs (Or.inl q)) (fun q=> hs (Or.inr q))
      have hhx : x∈U := hU ▸ (show x∈({x,y,z}:Set E) by simp)
      have hhy : y∈U := hU ▸ (show y∈({x,y,z}:Set E) by simp)
      have hhz : z∈U := hU ▸ (show z∈({x,y,z}:Set E) by simp)
      have hcl := two_circuits_over_pair_force_span M hDI hd2 hxy hxz hyz (hU.symm ▸ hu)
        (hU.symm ▸ hdU) (get hxy hhx hhy s₁ hs₁) (get hxz hhx hhz s₂ hs₂)
      obtain ⟨v,hv⟩ := (ncard_pos (s:=D)).mp (by omega)
      have hV : v∈(M ／ C).closure U := by
        rw [contract_closure_eq]
        exact ⟨M.closure_subset_closure (hU ▸ subset_union_left) (hcl hv),fun h=> disjoint_left.mp hdC h hv⟩
      have H' := (M ／ C).closure_subset_closure hucl hV
      rw [Matroid.closure_closure] at H'
      exact hxcl v hv H'

  obtain ⟨p⟩ := types a (by simp) b (by simp) hab
  obtain ⟨q⟩ := types a (by simp) c (by simp) hac
  obtain ⟨r⟩ := types b (by simp) c (by simp) hbc
  have hpq := rankNo a b c hab hac hbc rfl p q
  let p' : FourPairType M C ({b,a}:Set E) := pair_comm a b ▸ p
  let q' : FourPairType M C ({c,a}:Set E) := pair_comm a c ▸ q
  let r' : FourPairType M C ({c,b}:Set E) := pair_comm b c ▸ r
  have flip {i j : E} (s : FourPairType M C ({i,j}:Set E)) :
      t.same (pair_comm i j ▸ s) ↔ t.same s := by
    have H {D₁ D₂ : Set E} (e : D₁=D₂) (s₀ : FourPairType M C D₁) : t.same (e ▸ s₀) ↔ t.same s₀ := by cases e; rfl
    exact H (pair_comm i j) s
  have hpr := rankNo b a c hab.symm hbc hac (by ext i; simp [U]; tauto) p' r
  have hqr := rankNo c a b hac.symm hbc.symm hab (by ext i; simp [U]; tauto) q' r'
  have Hp : t.same p' ↔ t.same p := flip p
  have Hq : t.same q' ↔ t.same q := flip q
  have Hr : t.same r' ↔ t.same r := flip r
  tauto

#print axioms four_circuit_two_classes_contradiction
end KiwiLean.Speyer.Structure.Cells
