import AffineCellsToRays
import ValuationResidueSparsity
import SameDirectionDisjointRays

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem affineCells_disjoint_lattice_rays {σ : Type*} [Fintype σ] (e : (σ→ℕ)→ℤ) (M : ℝ)
    (hM : ∀ x, |(e x:ℝ)|≤M) (hs : SubquadraticSupport e)
    (f : (σ→ℤ)→ℚ) (hf : IsAffineCellFn f) (he : ∀ x : σ→ℕ,f (fun i => (x i:ℤ))=(e x:ℚ)) :
    ∃ (R : Finset ((σ→ℕ) × (σ→ℕ))), (∀ x, e x≠0 ↔
      ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
      (∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1) ∧
      (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) := by
  classical
  obtain ⟨L,hL⟩ := hf
  let I := Finset.univ (α := Fin L.length)
  let F : Fin L.length→AffinePolyPiece σ := L.get
  let G := I.biUnion (fun i => (F i).guards)
  have hG : ∀ i∈I,(F i).guards⊆G := fun i hi _ hg => Finset.mem_biUnion.mpr ⟨i,hi,hg⟩
  let masks := G.powerset
  have H (B : Finset (IntAffine σ)) (hB : B∈masks) :
      ∃ (R : Finset ((σ→ℕ) × (σ→ℕ))), (∀ x, ((∀ g∈affineMaskGuards G B,
        0≤g.eval (fun i => (x i:ℤ))) ∧ e x≠0) ↔
        ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
        (∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1) ∧
        (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) := by
    let J := {g // g∈affineMaskGuards G B}
    let _ : Fintype J := inferInstanceAs (Fintype {g // g∈affineMaskGuards G B})
    let A : J→σ→ℤ := fun i => i.1.slope
    let b : J→ℤ := fun i => -i.1.intercept
    let Q := ∑ i∈I.filter (fun i => (F i).guards⊆B),(F i).value
    let P := MvPolynomial.map (algebraMap ℚ ℝ) Q
    have hc (x : σ→ℕ) : (∀ i,b i≤latticeForm (A i) x) ↔
        (∀ g∈affineMaskGuards G B,0≤g.eval (fun i => (x i:ℤ))) := by
      constructor
      · intro h g hg
        have h' := h ⟨g,hg⟩
        dsimp only [A,b,latticeForm,IntAffine.eval] at h' ⊢
        omega
      · intro h i
        have h' := h i.1 i.2
        dsimp only [A,b,latticeForm,IntAffine.eval] at h' ⊢
        omega
    have hp (x : σ→ℕ) (hx : ∀ i,b i≤latticeForm (A i) x) :
        (e x:ℝ)=MvPolynomial.eval (fun j => (x j:ℝ)) P := by
      have h := affine_poly_sum_on_mask I F G hG B (Finset.mem_powerset.mp hB)
        (fun i => (x i:ℤ)) ((hc x).mp hx)
      have hr : f (fun i => (x i:ℤ))=∑ i∈I,(F i).eval (fun i => (x i:ℤ)) := by
        rw [hL]
        have hh := List.sum_ofFn (f:=fun i : Fin L.length => (L.get i).eval (fun i => (x i:ℤ)))
        calc
          (L.map (fun p => p.eval (fun i => (x i:ℤ)))).sum =
              (List.ofFn (fun j : Fin L.length => (L.get j).eval (fun i => (x i:ℤ)))).sum := by
            change (L.map (fun p => p.eval (fun i => (x i:ℤ)))).sum =
              (List.ofFn ((fun p : AffinePolyPiece σ => p.eval (fun i => (x i:ℤ))) ∘ L.get)).sum
            rw [←List.map_ofFn,List.ofFn_get]
          _ = _ := hh
      rw [←hr,he x] at h
      have hh := congrArg (algebraMap ℚ ℝ) h
      dsimp only [P]
      rw [MvPolynomial.eval_map]
      change (algebraMap ℚ ℝ) (e x:ℚ) = (algebraMap ℚ ℝ)
        (MvPolynomial.eval₂ (RingHom.id ℚ) (fun j => (x j:ℚ)) Q) at hh
      rw [MvPolynomial.hom_eval₂] at hh
      simpa using hh
    obtain ⟨C,v,hC⟩ := affine_cell_nonzero_support_periodic_rays A b P e M hM hp hs
    let C' := minimalRayAnchors C v
    have hsub : C' ⊆ C := by
      intro w hw
      exact ((mem_minimalRayAnchors C v w).mp hw).1
    have hC' (x : σ→ℕ) : ((∀ i,b i≤latticeForm (A i) x) ∧ e x≠0) ↔
        ∃ w∈C',∃ k : ℕ,x=w+k • v :=
      (hC x).trans (minimalRayAnchors_cover C v x)
    let R := C'.image (fun w => (w,v))
    have hr (x : σ→ℕ) : ((∀ i,b i≤latticeForm (A i) x) ∧ e x≠0) ↔
        ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2 := by
      rw [hC']
      constructor
      · rintro ⟨w,hw,k,Hw⟩
        exact ⟨(w,v),Finset.mem_image_of_mem _ hw,k,Hw⟩
      · rintro ⟨ray,hr,k,Hr⟩
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
        exact ⟨w,hw,k,Hr⟩
    refine ⟨R,fun x => by rw [←hc x,hr],?_,?_⟩
    swap
    · intro p hp q hq x hpx hqx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
      exact Prod.ext (minimalRayAnchors_disjoint C v x a c ha hc hpx hqx) rfl
    intro ray hR k
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hR
    have hw := hsub hw
    have hwC := ((hC w).mpr ⟨w,hw,0,by simp⟩).1
    have hwk := ((hC (w+k • v)).mpr ⟨w,hw,k,rfl⟩).1
    have hd (j : J) : 0≤latticeForm (A j) v := by
      by_contra! h
      let n := (latticeForm (A j) w-b j).toNat+1
      have hh := ((hC (w+n • v)).mpr ⟨w,hw,n,rfl⟩).1 j
      rw [latticeForm_add,latticeForm_nsmul] at hh
      have hn : (0:ℤ)≤latticeForm (A j) w-b j := by linarith only [hwC j]
      have hnp : (n:ℤ)=latticeForm (A j) w-b j+1 := by simp [n,Int.toNat_of_nonneg hn]
      have hnk : (n:ℤ)*latticeForm (A j) v ≤ -(n:ℤ) := by
        have hm := mul_le_mul_of_nonneg_left (show latticeForm (A j) v≤(-1:ℤ) by omega)
          (Int.natCast_nonneg n)
        simpa using hm
      linarith only [hh,hnp,hnk]
    have hb := bounded_polynomial_on_affine_cell_translate_constant A b P M
      (fun x hx => by rw [←hp x hx]; exact hM x) w (k • v) hwC
      (fun j => by rw [latticeForm_nsmul]; exact mul_nonneg (Int.natCast_nonneg _) (hd j))
    rw [←hp _ hwk,←hp w hwC] at hb
    exact_mod_cast hb
  choose R hR hconst hunique using fun B : masks => H B.1 B.2
  refine ⟨Finset.univ.biUnion R,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      let B := affineTrueMask G (fun i => (x i:ℤ))
      have hB : B⊆G := Finset.filter_subset _ _
      let C : masks := ⟨B,Finset.mem_powerset.mpr hB⟩
      have hb := (affine_mask_guards_iff G B hB (fun i => (x i:ℤ))).mpr rfl
      obtain ⟨ray,hr,k,hk⟩ := (hR C x).mp ⟨hb,hx⟩
      exact ⟨ray,Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,hr⟩,k,hk⟩
    · rintro ⟨ray,hr,k,hk⟩
      obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hr
      exact ((hR B x).mpr ⟨ray,hB,k,hk⟩).2
  · intro ray hr k
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hr
    exact hconst B ray hB k
  · intro p hp q hq x hpx hqx
    obtain ⟨A,_,hA⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hq
    have ha := ((hR A x).mpr ⟨p,hA,hpx⟩).1
    have hb := ((hR B x).mpr ⟨q,hB,hqx⟩).1
    have Aeq := (affine_mask_guards_iff G A.1 (Finset.mem_powerset.mp A.2) _).mp ha
    have Beq := (affine_mask_guards_iff G B.1 (Finset.mem_powerset.mp B.2) _).mp hb
    have hab : A=B := Subtype.ext (Aeq.trans Beq.symm)
    subst B
    exact hunique A p hA q hB x hpx hqx

#print axioms affineCells_disjoint_lattice_rays
end KiwiLean.P3a
