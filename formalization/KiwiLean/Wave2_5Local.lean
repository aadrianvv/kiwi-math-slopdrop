import KiwiLean.Wave2_5CubeGraph
import KiwiLean.Wave2_5Gamma
import KiwiLean.Wave2_5Blocks

namespace KiwiLean.Wave2_5Local

open SimpleGraph Finset
open KiwiLean.Wave2_5CubeGraph KiwiLean.Wave2_5Gamma

variable {k m : ℕ}

noncomputable def fibreSum (p : Vertex k m) (f : Vertex k m → ℝ) (i : Fin k) : ℝ :=
  ∑ j : Fin m, f (flip p.1 i,j)

/-- Rewrite the contribution of any one distance-two endpoint into just
two outer fiber sums. The square bound covers every possible endpoint value. -/
theorem eliminate_distance_two (p q : Vertex k m) (f : Vertex k m → ℝ)
    (h : hammingDist p.1 q.1 = 2) :
    -(∑ i ∈ differences p.1 q.1, fibreSum p f i)^2 / (2 * m : ℝ) ≤
      targetEnergy (graph k m) f p q := by
  classical
  let S := differences p.1 q.1
  let F : Fin k × Fin m → Vertex k m := fun a => (flip p.1 a.1,a.2)
  have hinj : Function.Injective F := by
    intro a b eq
    refine Prod.ext ?_ (congrArg (fun z : Vertex k m => z.2) eq)
    exact flip_injective _ (congrArg Prod.fst eq)
  have e : mids (graph k m) p q = (S ×ˢ (univ : Finset (Fin m))).image F := by
    ext y
    simp only [mids, mem_filter, mem_neighborFinset,mem_image,mem_product,mem_univ,and_true]
    rw [common_distance_two p q y h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨(i,y.2),hi,Prod.ext he.symm rfl⟩
    · rintro ⟨a,ha,he⟩
      exact ⟨a.1,ha,(congrArg Prod.fst he).symm⟩
  have hc : (mids (graph k m) p q).card = 2*m := by
    rw [e,card_image_of_injective _ hinj,card_product,card_univ,Fintype.card_fin]
    rw [show S.card = 2 from h]
  have hs : (∑ y ∈ mids (graph k m) p q, f y) = ∑ i ∈ S, fibreSum p f i := by
    rw [e,sum_image hinj.injOn,sum_product]
    rfl
  have hg := targetEnergy_ge (graph k m) f p q
  unfold eliminated at hg
  rw [hc,hs] at hg
  exact_mod_cast hg

#print axioms eliminate_distance_two

/-- Pair summation in ordered coordinates, before dividing by the two
orders of each unordered pair. -/
theorem sum_all_pairs_sq (b : Fin k → ℝ) :
    (∑ i, ∑ j : Fin k, (b i + b j)^2) =
      2 * k * (∑ i, (b i)^2) + 2*(∑ i, b i)^2 := by
  classical
  calc
    _ = ∑ i, ∑ j : Fin k, ((b i)^2 + (b j)^2 + 2*b i*b j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
        nsmul_eq_mul,card_univ,Fintype.card_fin]
      ring

theorem sum_offdiag_pairs_sq (b : Fin k → ℝ) :
    (∑ i, ∑ j ∈ (univ : Finset (Fin k)).erase i, (b i + b j)^2) =
      2 * ((k:ℝ)-2) * (∑ i, (b i)^2) + 2*(∑ i, b i)^2 := by
  classical
  have E : (∑ i, ∑ j ∈ (univ : Finset (Fin k)).erase i, (b i + b j)^2) +
      (∑ i, (b i+b i)^2) = ∑ i, ∑ j : Fin k, (b i+b j)^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_erase_add _ _ (mem_univ i)
  have D : (∑ i, (b i+b i)^2) = 4*(∑ i, (b i)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [D,sum_all_pairs_sq] at E
  linarith

#print axioms sum_offdiag_pairs_sq

theorem central_energy (a : Fin k → Bool) (x z : Fin m) (hz : z ≠ x)
    (f : Vertex k m → ℝ) :
    targetEnergy (graph k m) f (a,x) (a,z) =
      ((((k+1)*m-1 : ℕ) : ℝ)-1) * (f (a,z))^2 / 4 -
      ((∑ y ∈ (graph k m).neighborFinset (a,x), f y) - f (a,z))*f (a,z) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt x.isLt
  have hn : (a,z) ∈ (graph k m).neighborFinset (a,x) :=
    by
      rw [mem_neighborFinset]
      exact Or.inl ⟨rfl,hz.symm⟩
  have he : mids (graph k m) (a,x) (a,z) =
      ((graph k m).neighborFinset (a,x)).erase (a,z) := by
    ext y
    simp only [mids, mem_filter,mem_erase,mem_neighborFinset]
    rw [common_central]
    exact and_comm
  have hc : ((mids (graph k m) (a,x) (a,z)).card : ℝ) =
      ((((k+1)*m-1 : ℕ) : ℝ)-1) := by
    rw [he,card_erase_of_mem hn]
    have hr : ((graph k m).neighborFinset (a,x)).card = ((k+1)*m-1) := regular hm _
    have hp : 1 ≤ ((graph k m).neighborFinset (a,x)).card :=
      card_pos.mpr ⟨_,hn⟩
    rw [Nat.cast_sub hp,hr]
    norm_num
  have hs : (∑ y ∈ mids (graph k m) (a,x) (a,z), f y) =
      (∑ y ∈ (graph k m).neighborFinset (a,x), f y) - f (a,z) := by
    rw [he]
    exact eq_sub_of_add_eq (sum_erase_add _ _ hn)
  unfold targetEnergy
  rw [hc,hs]

#print axioms central_energy

noncomputable def centralSum (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) : ℝ :=
  ∑ j ∈ (univ : Finset (Fin m)).erase x, f (a,j)

theorem outer_energy (a : Fin k → Bool) (i : Fin k) (x z : Fin m)
    (f : Vertex k m → ℝ) :
    targetEnergy (graph k m) f (a,x) (flip a i,z) =
      (2*((m:ℝ)-1)) * (f (flip a i,z))^2 / 4 -
      (centralSum a x f + fibreSum (a,x) f i - f (flip a i,z)) * f (flip a i,z) := by
  classical
  let U : Finset (Fin m) := univ.erase x
  let W : Finset (Fin m) := univ.erase z
  let A (t : Fin m) : Vertex k m := (a,t)
  let B (t : Fin m) : Vertex k m := (flip a i,t)
  have ainj : Function.Injective A := fun _ _ e => congrArg (fun v : Vertex k m => v.2) e
  have binj : Function.Injective B := fun _ _ e => congrArg (fun v : Vertex k m => v.2) e
  have neq : a ≠ flip a i := by
    intro e
    have := central_outer_adj a i x x
    rw [← e] at this
    exact (graph k m).loopless.irrefl _ this
  have dis : Disjoint (U.image A) (W.image B) := by
    apply Finset.disjoint_left.mpr
    intro y h hy
    obtain ⟨ta,_,rfl⟩ := mem_image.mp h
    obtain ⟨tb,_,h⟩ := mem_image.mp hy
    exact neq ((congrArg (fun v : Vertex k m => v.1) h).symm)
  have e : mids (graph k m) (a,x) (flip a i,z) = U.image A ∪ W.image B := by
    ext y
    simp only [mids, mem_filter,mem_neighborFinset,mem_union,mem_image]
    rw [common_outer]
    constructor
    · rintro (⟨he,hz⟩ | ⟨he,hz⟩)
      · exact Or.inl ⟨y.2,by simp [U,hz],Prod.ext he.symm rfl⟩
      · exact Or.inr ⟨y.2,by simp [W,hz],Prod.ext he.symm rfl⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · exact Or.inl ⟨rfl,ne_of_mem_erase ht⟩
      · exact Or.inr ⟨rfl,ne_of_mem_erase ht⟩
  have cU : U.card = m-1 := by simp [U]
  have cW : W.card = m-1 := by simp [W]
  have hm : 1 ≤ m := Nat.zero_lt_of_lt x.isLt
  have hc : ((mids (graph k m) (a,x) (flip a i,z)).card : ℝ) = 2*((m:ℝ)-1) := by
    rw [e,card_union_of_disjoint dis,card_image_of_injective _ ainj,
      card_image_of_injective _ binj,cU,cW,Nat.cast_add,Nat.cast_sub hm]
    norm_num
    ring
  have hs : (∑ y ∈ mids (graph k m) (a,x) (flip a i,z), f y) =
      centralSum a x f + fibreSum (a,x) f i - f (flip a i,z) := by
    rw [e,sum_union dis,sum_image ainj.injOn,sum_image binj.injOn]
    change centralSum a x f + (∑ y ∈ W, f (flip a i,y)) = _
    have H := sum_erase_add univ (fun j => f (flip a i,j)) (mem_univ z)
    change (∑ y ∈ W, f (flip a i,y)) + f (flip a i,z) = fibreSum (a,x) f i at H
    linarith
  unfold targetEnergy
  rw [hc,hs]

#print axioms outer_energy

theorem neighbor_sum_split (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :
    (∑ y ∈ (graph k m).neighborFinset (a,x), f y) =
      centralSum a x f + ∑ i, fibreSum (a,x) f i := by
  classical
  let U : Finset (Fin m) := univ.erase x
  let A (t : Fin m) : Vertex k m := (a,t)
  let B (r : Fin k × Fin m) : Vertex k m := (flip a r.1,r.2)
  let P : Finset (Fin k × Fin m) := (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin m))
  have ainj : Function.Injective A := fun _ _ e => congrArg (fun v : Vertex k m => v.2) e
  have binj : Function.Injective B := by
    intro i j e
    exact Prod.ext (flip_injective _ (congrArg Prod.fst e))
      (congrArg (fun v : Vertex k m => v.2) e)
  have dis : Disjoint (U.image A) (P.image B) := by
    apply Finset.disjoint_left.mpr
    intro y h hy
    obtain ⟨ta,_,rfl⟩ := mem_image.mp h
    obtain ⟨tb,_,h⟩ := mem_image.mp hy
    have e : flip a tb.1 = a := congrArg Prod.fst h
    have aa := central_outer_adj a tb.1 x x
    rw [e] at aa
    exact (graph k m).loopless.irrefl _ aa
  have e : (graph k m).neighborFinset (a,x) = U.image A ∪ P.image B := by
    ext y
    simp only [mem_neighborFinset,mem_union,mem_image]
    rw [adj_iff_fibers]
    constructor
    · rintro (⟨he,hz⟩ | ⟨i,he⟩)
      · exact Or.inl ⟨y.2,by simp [U,hz.symm],Prod.ext he rfl⟩
      · exact Or.inr ⟨(i,y.2),by simp [P],Prod.ext he.symm rfl⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,_,rfl⟩)
      · exact Or.inl ⟨rfl,(ne_of_mem_erase ht).symm⟩
      · exact Or.inr ⟨t.1,rfl⟩
  rw [e,sum_union dis,sum_image ainj.injOn,sum_image binj.injOn]
  dsimp only [P]
  rw [sum_product]
  rfl

#print axioms neighbor_sum_split

noncomputable def centralSquares (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :=
  centralSum a x (fun y => (f y)^2)

noncomputable def outerSquares (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :=
  ∑ i, fibreSum (a,x) (fun y => (f y)^2) i

theorem central_energy_total (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :
    (∑ z ∈ (univ : Finset (Fin m)).erase x, targetEnergy (graph k m) f (a,x) (a,z)) =
      (((((k+1)*m-1 : ℕ) : ℝ)-1)/4+1)*centralSquares a x f -
        (centralSum a x f + ∑ i, fibreSum (a,x) f i)*centralSum a x f := by
  classical
  calc
    _ = ∑ z ∈ (univ : Finset (Fin m)).erase x,
        ((((((k+1)*m-1 : ℕ) : ℝ)-1)/4+1)*(f (a,z))^2 -
          (centralSum a x f + ∑ i, fibreSum (a,x) f i)*f (a,z)) := by
      apply sum_congr rfl
      intro z hz
      rw [central_energy a x z (ne_of_mem_erase hz) f, neighbor_sum_split]
      ring
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum, centralSquares, centralSum]

theorem outer_energy_total (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :
    (∑ i, ∑ z : Fin m, targetEnergy (graph k m) f (a,x) (flip a i,z)) =
      (((m:ℝ)-1)/2+1)*outerSquares a x f -
        centralSum a x f * (∑ i, fibreSum (a,x) f i) -
        (∑ i, (fibreSum (a,x) f i)^2) := by
  classical
  calc
    _ = ∑ i, ((((m:ℝ)-1)/2+1)*fibreSum (a,x) (fun y => (f y)^2) i -
        centralSum a x f * fibreSum (a,x) f i - (fibreSum (a,x) f i)^2) := by
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ z : Fin m, ((((m:ℝ)-1)/2+1)*(f (flip a i,z))^2 -
            centralSum a x f * f (flip a i,z) -
            fibreSum (a,x) f i * f (flip a i,z)) := by
          apply sum_congr rfl
          intro z _
          rw [outer_energy]
          ring
        _ = _ := by
          simp only [sum_sub_distrib,← mul_sum]
          change _ - _ - (fibreSum (a,x) f i)*fibreSum (a,x) f i = _
          simp only [fibreSum]
          ring
    _ = _ := by simp only [sum_sub_distrib, ← mul_sum, outerSquares]

#print axioms central_energy_total
#print axioms outer_energy_total

theorem sum_unordered_pairs_sq (b : Fin k → ℝ) :
    (∑ S ∈ (univ : Finset (Finset (Fin k))).filter (fun S => S.card = 2),
      (∑ i ∈ S, b i)^2) = ((k:ℝ)-2)*(∑ i, (b i)^2) + (∑ i, b i)^2 := by
  classical
  let T := (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)
  let U := (univ : Finset (Finset (Fin k))).filter (fun S => S.card = 2)
  let g (p : Fin k × Fin k) : Finset (Fin k) := {p.1,p.2}
  let w (p : Fin k × Fin k) := (b p.1 + b p.2)^2
  have maps : ∀ p ∈ T, g p ∈ U := by
    intro p hp
    have ne : p.1 ≠ p.2 := by simpa [T] using hp
    simp [U,g,ne]
  have hw (S : Finset (Fin k)) (h : S ∈ U) :
      (∑ p ∈ T.filter (fun p => g p = S), w p) = 2*(∑ i ∈ S, b i)^2 := by
    have hc : S.card = 2 := by simpa [U] using h
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    have E : T.filter (fun p => g p = {i,j}) = {(i,j),(j,i)} := by
      ext p
      simp only [T, mem_filter,mem_univ,true_and,g,mem_insert,mem_singleton]
      constructor
      · intro ⟨hne,e⟩
        have h1 : p.1 ∈ ({i,j}:Finset (Fin k)) := by rw [← e]; simp
        have h2 : p.2 ∈ ({i,j}:Finset (Fin k)) := by rw [← e]; simp
        simp only [mem_insert,mem_singleton] at h1 h2
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2
        · exact (hne (h1.trans h2.symm)).elim
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
        · exact (hne (h1.trans h2.symm)).elim
      · rintro (rfl|rfl)
        · exact ⟨hij,rfl⟩
        · exact ⟨hij.symm,pair_comm _ _⟩
    rw [E]
    have hn : (i,j) ≠ (j,i) := fun e => hij (congrArg Prod.fst e)
    simp [hn,hij,w,add_comm]
    ring
  have hsum : (∑ p ∈ T, w p) = ∑ i, ∑ j ∈ (univ : Finset (Fin k)).erase i, (b i + b j)^2 := by
    rw [show T = ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k))).filter
      (fun p => p.1 ≠ p.2) by ext p; simp [T]]
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    apply sum_congr (by ext j; simp [ne_comm]) (fun _ _ => rfl)
  have E := sum_fiberwise_of_maps_to maps w
  rw [hsum,sum_offdiag_pairs_sq] at E
  have eL : (∑ S ∈ U, ∑ p ∈ T.filter (fun p => g p = S), w p) =
      2*(∑ S ∈ U, (∑ i ∈ S, b i)^2) := by
    rw [mul_sum]
    exact sum_congr rfl hw
  change (∑ S ∈ U, ∑ p ∈ T.filter (fun p => g p = S), w p) = _ at E
  rw [eL] at E
  change (∑ S ∈ U, (∑ i ∈ S, b i)^2) = _
  linarith

#print axioms sum_unordered_pairs_sq

theorem second_energy_total (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :
    -(1/2:ℝ) * (((k:ℝ)-2)*(∑ i, (fibreSum (a,x) f i)^2) + (∑ i, fibreSum (a,x) f i)^2) ≤
      ∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 2),
        targetEnergy (graph k m) f (a,x) q := by
  classical
  let b := fibreSum (a,x) f
  let g (v : Fin k → Bool) := (∑ i ∈ differences a v, b i)^2
  have hm : 0 < (m:ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt x.isLt
  have hsub :
      (∑ v ∈ (univ : Finset (Fin k → Bool)).filter (fun v => hammingDist a v = 2), g v) =
        ∑ S ∈ (univ : Finset (Finset (Fin k))).filter (fun S => S.card = 2),
          (∑ i ∈ S, b i)^2 := by
    rw [sum_subtype (p:=fun v => hammingDist a v = 2) _ (fun v => by simp) g,
      sum_subtype (p:=fun S : Finset (Fin k) => S.card = 2) _ (fun S => by simp) (fun S => (∑ i ∈ S, b i)^2)]
    exact Fintype.sum_equiv (secondSphereEquiv a) _ _ (fun _ => rfl)
  calc
    _ = ∑ v ∈ (univ : Finset (Fin k → Bool)).filter (fun v => hammingDist a v = 2),
        (-(1/2:ℝ))*g v := by
      rw [← mul_sum,hsub,sum_unordered_pairs_sq]
    _ = ∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 2),
        -(g q.1)/(2*m) := by
      symm
      rw [sum_filter,Fintype.sum_prod_type, sum_filter (fun v => hammingDist a v = 2)]
      apply sum_congr rfl
      intro v _
      change (∑ _ : Fin m, if hammingDist a v = 2 then -(g v)/(2*m) else 0) = _
      rw [sum_ite_irrel]
      by_cases h : hammingDist a v = 2
      · simp only [h, ite_true, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
        have ne := hm.ne'
        field_simp
      · simp [h]
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      have hh : hammingDist (a,x).1 q.1 = 2 := by simpa using hq
      exact eliminate_distance_two (a,x) q f hh

#print axioms second_energy_total

theorem sum_hamming_one (a : Fin k → Bool) (g : Vertex k m → ℝ) :
    (∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 1), g q) =
      ∑ i, ∑ z : Fin m, g (flip a i,z) := by
  classical
  rw [← Fintype.sum_prod_type (fun z : Fin k × Fin m => g (flip a z.1,z.2))]
  symm
  apply Finset.sum_bij (fun z _ => (flip a z.1,z.2))
  · intro z _
    simp [hamming_flip]
  · intro z hz z' hz' e
    exact Prod.ext (flip_injective _ (congrArg Prod.fst e))
      (congrArg (fun v : Vertex k m => v.2) e)
  · intro z hz
    obtain ⟨i,hi⟩ := exists_flip_of_hamming_one (show hammingDist a z.1 = 1 by simpa using hz)
    exact ⟨(i,z.2),mem_univ _,Prod.ext hi.symm rfl⟩
  · intro z _
    rfl

theorem sum_hamming_zero (a : Fin k → Bool) (g : Vertex k m → ℝ) :
    (∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 0), g q) =
      ∑ z : Fin m, g (a,z) := by
  classical
  symm
  apply Finset.sum_bij (fun z _ => (a,z))
  · intro z _
    simp
  · intro z _ z' _ e
    exact congrArg (fun v : Vertex k m => v.2) e
  · intro z hz
    have e : a = z.1 := by simpa using hz
    exact ⟨z.2,mem_univ _,Prod.ext e rfl⟩
  · intro z _
    rfl

theorem target_partition (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ)
    (fx : f (a,x)=0) :
    (∑ q : Vertex k m, targetEnergy (graph k m) f (a,x) q) =
      (∑ z ∈ (univ : Finset (Fin m)).erase x, targetEnergy (graph k m) f (a,x) (a,z)) +
      (∑ i, ∑ z : Fin m, targetEnergy (graph k m) f (a,x) (flip a i,z)) +
      ∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 2),
        targetEnergy (graph k m) f (a,x) q := by
  classical
  let g := targetEnergy (graph k m) f (a,x)
  have e0 : g (a,x)=0 := by simp [g,targetEnergy,fx]
  have ez := sum_erase_add univ (fun z => g (a,z)) (mem_univ x)
  rw [e0,add_zero] at ez
  change (∑ q, g q) = (∑ z ∈ univ.erase x, g (a,z)) + (∑ i, ∑ z : Fin m, g (flip a i,z)) +
     ∑ q ∈ univ.filter (fun q => hammingDist a q.1=2), g q
  rw [ez,← sum_hamming_zero,← sum_hamming_one]
  simp_rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases h0 : hammingDist a q.1=0
  · simp [h0]
  by_cases h1 : hammingDist a q.1=1
  · simp [h1]
  by_cases h2 : hammingDist a q.1=2
  · simp [h2]
  have far : 2 < hammingDist a q.1 := by omega
  have empty : mids (graph k m) (a,x) q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y
    simp only [mids,mem_filter,mem_neighborFinset]
    exact no_common_far (a,x) q y far
  have eg : g q=0 := by simp [g,targetEnergy,empty]
  simp [eg]

#print axioms target_partition

theorem graph_to_moments (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ)
    (fx : f (a,x)=0) :
    KiwiLean.Wave2_5Blocks.lowerEnergy k m (centralSum a x f) (centralSquares a x f)
      (outerSquares a x f) (fibreSum (a,x) f) ≤ Gamma2 (graph k m) f (a,x) := by
  let d := (k+1)*m-1
  have hm : 0 < m := Nat.zero_lt_of_lt x.isLt
  have dcast : (d:ℝ) = ((k:ℝ)+1)*m-1 := by
    have h₀ : 1 ≤ (k+1)*m := Nat.mul_pos (Nat.succ_pos k) hm
    simp [d,Nat.cast_sub h₀]
  rw [gamma2_by_target (graph k m) d (regular hm) f (a,x) fx,
    target_partition a x f fx, central_energy_total, outer_energy_total,
    neighbor_sum_split, neighbor_sum_split]
  change KiwiLean.Wave2_5Blocks.lowerEnergy k m (centralSum a x f) (centralSquares a x f)
    (outerSquares a x f) (fibreSum (a,x) f) ≤ _
  have E : KiwiLean.Wave2_5Blocks.lowerEnergy k m (centralSum a x f) (centralSquares a x f)
    (outerSquares a x f) (fibreSum (a,x) f) =
    (((d:ℝ)-1)/4+1)*centralSquares a x f -
      (centralSum a x f + ∑ i, fibreSum (a,x) f i)*centralSum a x f +
    ((((m:ℝ)-1)/2+1)*outerSquares a x f -
      centralSum a x f * (∑ i, fibreSum (a,x) f i) -
      (∑ i, (fibreSum (a,x) f i)^2)) +
    (-(1/2:ℝ) * (((k:ℝ)-2)*(∑ i, (fibreSum (a,x) f i)^2) + (∑ i, fibreSum (a,x) f i)^2)) +
    (d:ℝ)/2*(centralSquares a x f + outerSquares a x f) +
    (centralSum a x f + ∑ i, fibreSum (a,x) f i)^2/2 := by
      rw [dcast]
      unfold KiwiLean.Wave2_5Blocks.lowerEnergy
      ring
  rw [E]
  have H := second_energy_total a x f
  change _ ≤
    (((d:ℝ)-1)/4+1)*centralSquares a x f -
      (centralSum a x f + ∑ i, fibreSum (a,x) f i)*centralSum a x f +
    ((((m:ℝ)-1)/2+1)*outerSquares a x f -
      centralSum a x f * (∑ i, fibreSum (a,x) f i) -
      (∑ i, (fibreSum (a,x) f i)^2)) +
    (∑ q ∈ (univ : Finset (Vertex k m)).filter (fun q => hammingDist a q.1 = 2),
        targetEnergy (graph k m) f (a,x) q) +
    (d:ℝ)/2*(centralSquares a x f + outerSquares a x f) +
    (centralSum a x f + ∑ i, fibreSum (a,x) f i)^2/2
  linarith

#print axioms graph_to_moments

theorem moment_hypotheses (a : Fin k → Bool) (x : Fin m) (f : Vertex k m → ℝ) :
    (centralSum a x f)^2 ≤ ((m:ℝ)-1)*centralSquares a x f ∧
    (∑ i, (fibreSum (a,x) f i)^2) ≤ (m:ℝ)*outerSquares a x f := by
  classical
  constructor
  · have H := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Fin m)).erase x)
      (f:=fun z => f (a,z))
    have hc : ((univ : Finset (Fin m)).erase x).card = m-1 := by simp
    rw [hc,Nat.cast_sub (Nat.zero_lt_of_lt x.isLt)] at H
    simpa [centralSum,centralSquares] using H
  · rw [outerSquares,mul_sum]
    apply sum_le_sum
    intro i _
    have H := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Fin m))) (f:=fun z => f (flip a i,z))
    simpa [fibreSum] using H

/-- All the parameters in Wave 2.5 simultaneously give counterexamples.
The degree and diameter are those of the actual graph; the strict uniform
margin holds for every vertex and every real test function. -/
theorem normalized_curvature_family (hk : 5 ≤ k) (hm : 2 ≤ m) :
    ∃ (d : ℕ) (κ : ℝ), (graph k m).IsRegularOfDegree d ∧ (graph k m).diam = k ∧
      1/(d:ℝ) + 1/((graph k m).diam:ℝ) < κ ∧
      ∀ p : Vertex k m, ∀ f : Vertex k m → ℝ,
        κ * GammaNorm (graph k m) d f f p ≤ Gamma2Norm (graph k m) d f p := by
  let d := (k+1)*m-1
  have hdpos : 0 < d := by
    have H := Nat.mul_le_mul_left (k+1) hm
    simp [d,Nat.add_mul] at *
    omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast hdpos
  have kp : 0 < k := by omega
  have mp : 0 < m := by omega
  have kR : 0 < (k:ℝ) := by exact_mod_cast kp
  have dc : (d:ℝ) = KiwiLean.Wave2_5Blocks.degreeParam k m := by
    have H : 1 ≤ (k+1)*m := Nat.mul_pos (Nat.succ_pos k) mp
    simp [d,KiwiLean.Wave2_5Blocks.degreeParam,Nat.cast_sub H]
  obtain ⟨t,ht,htall⟩ :=
    KiwiLean.Wave2_5Blocks.moment_lower_bound (ι:=Fin k) k m
      (by exact_mod_cast hk) (by exact_mod_cast hm) (by simp)
  have diam := diameter_family kp mp
  refine ⟨d, 2*t/d, regular mp, diam, ?_, ?_⟩
  · rw [diam]
    apply (lt_div_iff₀ dp).mpr
    have hT : (1/(d:ℝ) + 1/(k:ℝ))*(d:ℝ) =
        2*KiwiLean.Wave2_5Blocks.threshold k m := by
      unfold KiwiLean.Wave2_5Blocks.threshold
      rw [← dc]
      have h₁ := dp.ne'
      have h₂ := kR.ne'
      field_simp
      ring
    rw [hT]
    linarith
  · rintro ⟨a,x⟩ f
    let u : Vertex k m → ℝ := fun y => f y - f (a,x)
    have h0 : u (a,x)=0 := sub_self _
    have H := graph_to_moments a x u h0
    obtain ⟨hC,hB⟩ := moment_hypotheses a x u
    have HU := (htall _ _ _ _ hC hB).trans H
    have hG : Gamma (graph k m) u u (a,x) = (centralSquares a x u + outerSquares a x u)/2 := by
      rw [gamma_edges]
      simp only [h0, sub_zero, ← pow_two]
      rw [neighbor_sum_split]
      rfl
    have H2 : 2*t*Gamma (graph k m) u u (a,x) ≤ Gamma2 (graph k m) u (a,x) := by
      rw [hG]
      linarith
    have gshift : Gamma (graph k m) u u (a,x) = Gamma (graph k m) f f (a,x) := by
      unfold u
      rw [gamma_shift_left,gamma_shift_right]
    have gshift2 : Gamma2 (graph k m) u (a,x) = Gamma2 (graph k m) f (a,x) :=
      gamma2_shift _ _ _ _
    rw [gshift,gshift2] at H2
    rw [gammaNorm_scale, gamma2Norm_scale]
    have hp : (0:ℝ) < (d:ℝ)^2 := by positivity
    apply (le_div_iff₀ hp).mpr
    convert H2 using 1
    have hd' := dp.ne'
    field_simp

#print axioms normalized_curvature_family

noncomputable def curvature (d : ℕ) (p : Vertex k m) : ℝ :=
  sSup {c : ℝ | ∀ f, c * GammaNorm (graph k m) d f f p ≤ Gamma2Norm (graph k m) d f p}

private theorem positive_test_energy (d : ℕ) (hd : 0 < d)
    (hreg : (graph k m).IsRegularOfDegree d) (p : Vertex k m) :
    ∃ f : Vertex k m → ℝ, 0 < GammaNorm (graph k m) d f f p := by
  classical
  let f (z : Vertex k m) : ℝ := if z=p then 1 else 0
  refine ⟨f,?_⟩
  rw [gammaNorm_scale, gamma_edges]
  have h : (∑ y ∈ (graph k m).neighborFinset p, (f y-f p)*(f y-f p)) = (d:ℝ) := by
    calc
      _ = ∑ _ ∈ (graph k m).neighborFinset p, (1:ℝ) := by
        apply sum_congr rfl
        intro y hy
        have hne := ((graph k m).mem_neighborFinset p y).mp hy |>.ne.symm
        norm_num [f,hne]
      _ = _ := by
        have hc : ((graph k m).neighborFinset p).card=d := hreg p
        simp [hc]
  rw [h]
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  positivity

/-- Literal form of the conjecture's strict counterexample, expressed as
the infimum over all vertices of the best normalized curvature bound. -/
theorem conjecture_1_9_counterexample_family (hk : 5 ≤ k) (hm : 2 ≤ m) :
    let d := (k+1)*m-1
    (graph k m).Connected ∧ (graph k m).IsRegularOfDegree d ∧ (graph k m).diam=k ∧
      1/(d:ℝ) + 1/((graph k m).diam:ℝ) < ⨅ p : Vertex k m, curvature d p := by
  let d := (k+1)*m-1
  have mp : 0 < m := by omega
  have dp : 0 < d := by
    have H := Nat.mul_le_mul_left (k+1) hm
    simp [d,Nat.add_mul] at *
    omega
  let p₀ : Vertex k m := (fun _ => false,⟨0,mp⟩)
  let _ : Nonempty (Vertex k m) := ⟨p₀⟩
  obtain ⟨d',c,hreg,hd,hc,hγ⟩ := normalized_curvature_family hk hm
  have he : d'=d := (hreg p₀).symm.trans (regular mp p₀)
  subst d'
  refine ⟨connected_family mp, hreg, hd, hc.trans_le (le_ciInf fun p => ?_)⟩
  apply le_csSup (s := {K : ℝ | ∀ f, K * GammaNorm (graph k m) d f f p ≤
    Gamma2Norm (graph k m) d f p}) _ (hγ p)
  obtain ⟨f,hf⟩ := positive_test_energy d dp hreg p
  refine ⟨Gamma2Norm (graph k m) d f p / GammaNorm (graph k m) d f f p,?_⟩
  intro K hK
  exact (le_div_iff₀ hf).mpr (hK f)

#print axioms conjecture_1_9_counterexample_family

end KiwiLean.Wave2_5Local
