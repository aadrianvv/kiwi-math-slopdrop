module

public import KiwiLean.Wave16_2Jones
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! The projective fixed-point bound for the linear case, via eigenspaces. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Finset
open scoped LinearAlgebra.Projectivization DirectSum

private def geometric (q d : ℕ) : ℕ := ∑ i ∈ range d, q^i

private theorem geometric_add (q a b : ℕ) :
    geometric q (a+b) = geometric q a + q^a * geometric q b := by
  induction b with
  | zero => simp [geometric]
  | succ b ih =>
    change geometric q (a+b+1) = geometric q a+q^a*geometric q (b+1)
    simp only [geometric, geom_sum_succ', pow_add] at ih ⊢
    rw [ih]
    ring

private theorem geometric_mono (q : ℕ) : Monotone (geometric q) := by
  intro a b h
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem sum_geometric_le {α : Type*} (q : ℕ) (hq : 1 ≤ q)
    (s : Finset α) (w : α → ℕ) :
    (∑ i ∈ s, geometric q (w i)) ≤ geometric q (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, geometric_add]
    have hpow : 1 ≤ q^(w i) := Nat.one_le_pow _ _ (by omega)
    have hm := Nat.mul_le_mul_right (geometric q (∑ j ∈ s, w j)) hpow
    rw [one_mul] at hm
    exact Nat.add_le_add (le_refl _) (ih.trans hm)

private theorem geometric_pair_le (q : ℕ) (hq : 1 ≤ q) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    geometric q a + geometric q b ≤ geometric q (a+b-1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hpow : q ≤ q^a := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ a))
  have hm := Nat.mul_le_mul_right (geometric q j) hpow
  rw [show a+(j+1)-1 = a+j by omega, geometric_add]
  have hb' : geometric q (j+1) = q*geometric q j+1 := geom_sum_succ
  rw [hb']
  omega

private theorem sum_geometric_partition_le {α : Type*} (q d : ℕ) (hq : 1 ≤ q)
    (s : Finset α) (w : α → ℕ) (hs : (∑ i ∈ s, w i) ≤ d)
    (hsmall : ∀ i ∈ s, w i < d) :
    (∑ i ∈ s, geometric q (w i)) ≤ geometric q (d-1)+1 := by
  classical
  by_cases h : ∃ i ∈ s, 0 < w i
  · obtain ⟨i, hi, hpos⟩ := h
    have hrest : (∑ j ∈ s.erase i, w j) ≤ d-w i := by
      have he := Finset.sum_erase_add (s := s) (f := w) hi
      omega
    have hrem : 0 < d-w i := by have := hsmall i hi; omega
    calc
      _ = (∑ j ∈ s.erase i, geometric q (w j)) + geometric q (w i) :=
        (Finset.sum_erase_add (s := s) (f := fun j => geometric q (w j)) hi).symm
      _ ≤ geometric q (d-w i) + geometric q (w i) :=
        Nat.add_le_add ((sum_geometric_le q hq (s.erase i) w).trans (geometric_mono q hrest)) (le_refl _)
      _ = geometric q (w i) + geometric q (d-w i) := Nat.add_comm ..
      _ ≤ _ := by
        have hpair := geometric_pair_le q hq hpos hrem
        rwa [show w i+(d-w i)-1 = d-1 by omega] at hpair
  · have he (i) (hi : i ∈ s) : w i = 0 := by
      by_contra hi'
      exact h ⟨i,hi,by omega⟩
    have hzero : ∑ i ∈ s, geometric q (w i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [he i hi, geometric]
    rw [hzero]
    exact Nat.zero_le _

private theorem eigenspace_sum_finrank_le {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (f : Module.End K V) :
    (∑ c : K, Module.finrank K (f.eigenspace c)) ≤ Module.finrank K V := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective f.eigenspaces_iSupIndep.dfinsupp_lsum_injective
  rw [← Module.finrank_directSum K (fun c : K => ↥(f.eigenspace c))]
  exact h

private theorem eigenspace_ne_top_of_projective_ne_id {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V} (hf : Function.Injective f)
    (hne : Projectivization.map f hf ≠ id) (c : K) : f.eigenspace c ≠ ⊤ := by
  intro htop
  apply hne
  funext p
  induction p using Projectivization.ind with
  | h v hv =>
    have hmem : v ∈ f.eigenspace c := htop ▸ Submodule.mem_top
    have hf' := Module.End.mem_eigenspace_iff.mp hmem
    rw [id_eq, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨c,hf'.symm⟩

private theorem fixedCount_le_eigenspace_points {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] (f : Module.End K V) (hf : Function.Injective f) :
    fixedCount (Projectivization.map f hf) ≤ ∑ c : K, Nat.card (ℙ K (f.eigenspace c)) := by
  classical
  let F := {p : ℙ K V // Projectivization.map f hf p = p}
  have heigen (p : F) : ∃ c : K, f p.val.rep = c • p.val.rep := by
    have h : Projectivization.map f hf (Projectivization.mk K p.val.rep p.val.rep_nonzero) =
        Projectivization.mk K p.val.rep p.val.rep_nonzero := by
      simpa only [Projectivization.mk_rep] using p.prop
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hc.symm⟩
  let eig (p : F) : K := Classical.choose (heigen p)
  let v (p : F) : f.eigenspace (eig p) :=
    ⟨p.val.rep, Module.End.mem_eigenspace_iff.mpr (Classical.choose_spec (heigen p))⟩
  have hv (p : F) : v p ≠ 0 := fun h =>
    p.val.rep_nonzero (congrArg (fun z : f.eigenspace (eig p) => (z : V)) h)
  let lift (p : F) : Σ c : K, ℙ K (f.eigenspace c) :=
    ⟨eig p, Projectivization.mk K (v p) (hv p)⟩
  let forget (z : Σ c : K, ℙ K (f.eigenspace c)) : ℙ K V :=
    Projectivization.map (f.eigenspace z.1).subtype Subtype.val_injective z.2
  have hforget (p : F) : forget (lift p) = p.val := by
    change Projectivization.mk K p.val.rep p.val.rep_nonzero = p.val
    exact p.val.mk_rep
  have hinj : Function.Injective lift := by
    intro x y hxy
    apply Subtype.ext
    simpa only [hforget] using congrArg forget hxy
  have h := Nat.card_le_card_of_injective lift hinj
  rwa [Nat.card_sigma] at h

/-- A nonidentity linear projective transformation over a finite field fixes
at most half of the projective points, rounded up. -/
theorem projective_linear_fixed_bound {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] (f : Module.End K V) (hf : Function.Injective f)
    (hne : Projectivization.map f hf ≠ id) :
    2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K V)+1 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let d := Module.finrank K V
  let q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hr := eigenspace_sum_finrank_le f
  have hproper (c : K) : Module.finrank K (f.eigenspace c) < d :=
    Submodule.finrank_lt (eigenspace_ne_top_of_projective_ne_id hf hne c)
  have hd : 0 < d := Nat.zero_lt_of_lt (hproper 0)
  have hcard := fixedCount_le_eigenspace_points f hf
  have hgeom (c : K) : Nat.card (ℙ K (f.eigenspace c)) =
      geometric q (Module.finrank K (f.eigenspace c)) :=
    Projectivization.card_of_finrank K _ rfl
  simp_rw [hgeom] at hcard
  have hsum := sum_geometric_partition_le q d (by omega) (univ : Finset K)
    (fun c => Module.finrank K (f.eigenspace c)) hr (fun c _ => hproper c)
  have hfix : fixedCount (Projectivization.map f hf) ≤ geometric q (d-1)+1 := hcard.trans hsum
  have htot : Nat.card (ℙ K V) = q * geometric q (d-1)+1 := by
    rw [Projectivization.card_of_finrank K V (show Module.finrank K V = (d-1)+1 by omega)]
    exact geom_sum_succ
  have hm := Nat.mul_le_mul_right (geometric q (d-1)) hq
  omega

/-- The linear bound in the semilinear interface when the field automorphism is trivial. -/
theorem projective_semilinear_fixed_bound_of_refl {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] (σ : K ≃+* K) (hσ : σ = RingEquiv.refl K)
    (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Injective f)
    (hne : Projectivization.map f hf ≠ id) :
    2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K V)+1 := by
  subst σ
  exact projective_linear_fixed_bound f hf hne

#print axioms projective_linear_fixed_bound
#print axioms projective_semilinear_fixed_bound_of_refl

end KiwiLean.Wave16_2
