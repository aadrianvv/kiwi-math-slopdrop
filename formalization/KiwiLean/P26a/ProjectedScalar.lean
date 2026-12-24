module

public import KiwiLean.P26a.ProjectorJet

public section

/-!
# Mixed derivatives of the projected products in P26a

In fixed coordinates we prove equations (5), (6) and the ensuing symmetry
of the projected products in §3 of RIGIDITY.md. Given both prolongation
assertions from §1, we deduce scalar action on ℓT and use the selected
eigenspace to prove scalar action of Y on J. The test vectors need only
span the moving space. We use nondegeneracy on the whole degree-two piece
only after passing from tests against ℓt and zt to tests against all ut.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilAdvance

open ProjectorJet

variable {F K n ι T : Type*} [Field F] [Field K] [Algebra F K] [Fintype n]

/-- Differentiate the coordinates in the original basis. -/
@[expose] def dvec (d : Derivation F K K) (a : n → K) : n → K := fun i => d (a i)

theorem d_dot (d : Derivation F K K) (a b : n → K) :
    d (dotProduct a b) = dotProduct (dvec d a) b + dotProduct a (dvec d b) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    dvec]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem d_mulVec (d : Derivation F K K) (M : Matrix n n K) (a : n → K) :
    dvec d (M.mulVecLin a) = (diff d M).mulVecLin a + M.mulVecLin (dvec d a) := by
  funext i
  exact d_dot d (M i) a

variable {B : LinearMap.BilinForm K (n → K)} {G P Y : Matrix n n K}

theorem d_pair (hG : ∀ a b, B a b = dotProduct a (G.mulVecLin b))
    (d : Derivation F K K) (a b : n → K) :
    d (B a b) = B (dvec d a) b +
      (dotProduct a ((diff d G).mulVecLin b) + B a (dvec d b)) := by
  rw [hG, d_dot, d_mulVec, dotProduct_add, hG, hG]

theorem d_pair_fixed (hG : ∀ a b, B a b = dotProduct a (G.mulVecLin b))
    (d : Derivation F K K) (h : diff d G = 0) (a b : n → K) :
    d (B a b) = B (dvec d a) b + B a (dvec d b) := by
  rw [d_pair hG, h, Matrix.mulVecLin_apply, Matrix.zero_mulVec, dotProduct_zero, zero_add]

/-- Simultaneous eigenvectors spanning J. P selects whole eigenspaces of Y. -/
structure Blocks (B : LinearMap.BilinForm K (n → K)) (P Y : Matrix n n K)
    (v : ι → n → K) (p e : ι → K) : Prop where
  idempotent : P * P = P
  commutes : Y * P = P * Y
  pSelf : ∀ a b, B (P.mulVecLin a) b = B a (P.mulVecLin b)
  ySelf : ∀ a b, B (Y.mulVecLin a) b = B a (Y.mulVecLin b)
  hp : ∀ i, P.mulVecLin (v i) = p i • v i
  he : ∀ i, Y.mulVecLin (v i) = e i • v i
  select : ∀ i, p i = 0 ∨ p i = 1
  same : ∀ i j, e i = e j → p i = p j

variable {v : ι → n → K} {p e : ι → K} (s : Blocks B P Y v p e)

/-- Equation (3) allows swapping P and M in a pairing on J. This does
not assert that M preserves J or that the two operators commute. -/
theorem Blocks.swap (s : Blocks B P Y v p e) (M : Matrix n n K)
    (off : ∀ i j, e i ≠ e j → B (M.mulVecLin (v i)) (v j) = 0)
    {a b : n → K} (ha : a ∈ Submodule.span K (Set.range v))
    (hb : b ∈ Submodule.span K (Set.range v)) :
    B (P.mulVecLin (M.mulVecLin a)) b = B (M.mulVecLin (P.mulVecLin a)) b := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [s.pSelf, s.hp, s.hp, map_smul, map_smul, map_smul, LinearMap.smul_apply]
      by_cases h : e i = e j
      · rw [s.same i j h]
      · rw [off i j h, smul_zero, smul_zero]

/-- The equation (4) calculation with the derivative acting on a moving
argument as well. -/
theorem Blocks.transport (s : Blocks B P Y v p e) (d : Derivation F K K)
    (off : ∀ i j, e i ≠ e j → B ((diff d Y).mulVecLin (v i)) (v j) = 0)
    {a b : n → K} (ha : a ∈ Submodule.span K (Set.range v))
    (hb : b ∈ Submodule.span K (Set.range v)) :
    B (dvec d (P.mulVecLin a)) b = B (P.mulVecLin (dvec d a)) b := by
  rw [d_mulVec, map_add, LinearMap.add_apply, derivative_zero_on_span d P Y s.idempotent
    s.commutes B s.pSelf s.ySelf v p e s.hp s.he s.select s.same off ha hb, zero_add]

/-- Fixed-coordinate data for constant directions indexed by T. Here L t
is ℓt and M u is the normalized multiplier by u, so M u (L t) is ut.
The pairing matrix G varies linearly with ℓ. -/
structure Products (B : LinearMap.BilinForm K (n → K)) (G : Matrix n n K)
    (L : T → n → K) (M : T → Matrix n n K) (dl : T → Derivation F K K)
    (v : ι → n → K) (e : ι → K) : Prop where
  gram : ∀ a b, B a b = dotProduct a (G.mulVecLin b)
  dGram : ∀ u, diff (dl u) G = G * M u
  dL : ∀ u t, dvec (dl u) (L t) = (M u).mulVecLin (L t)
  self : ∀ u a b, B ((M u).mulVecLin a) b = B a ((M u).mulVecLin b)
  inside : ∀ t, L t ∈ Submodule.span K (Set.range v)
  off : ∀ u i j, e i ≠ e j → B ((M u).mulVecLin (v i)) (v j) = 0
  span : Submodule.span K (Set.range (fun r : T × T => (M r.1).mulVecLin (L r.2))) = ⊤
  separate : ∀ a, (∀ b, B a b = 0) → a = 0

variable {L : T → n → K} {M : T → Matrix n n K} {dl : T → Derivation F K K}
  (h : Products B G L M dl v e)

theorem Products.detect (h : Products B G L M dl v e) (a : n → K)
    (zero : ∀ u t, B a ((M u).mulVecLin (L t)) = 0) : a = 0 := by
  apply h.separate
  intro b
  have hle : Submodule.span K (Set.range (fun r : T × T => (M r.1).mulVecLin (L r.2))) ≤
      LinearMap.ker (B a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,t⟩, rfl⟩
    exact zero u t
  rw [h.span] at hle
  exact hle (Submodule.mem_top : b ∈ (⊤ : Submodule K (n → K)))

include h s in
/-- Equation (5). The contributions from G, ℓx and ℓt are equal. -/
theorem ell_derivative (u x t : T)
    (off : ∀ i j, e i ≠ e j → B ((diff (dl u) Y).mulVecLin (v i)) (v j) = 0) :
    dl u (B (P.mulVecLin (L x)) (L t)) =
      3 * B (P.mulVecLin (L x)) ((M u).mulVecLin (L t)) := by
  rw [d_pair h.gram, s.transport (dl u) off (h.inside x) (h.inside t), h.dL,
    h.dL, h.dGram, Matrix.mulVecLin_mul, LinearMap.comp_apply, ← h.gram,
    s.swap (M u) (h.off u) (h.inside x) (h.inside t), h.self]
  rw [show (3 : K) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]

include h s in
/-- Equation (6) for one z-direction. The mixed derivative tests all
products ut, including those outside the moving space. -/
theorem z_derivative [CharZero K] (d : Derivation F K K) (x : T)
    (dG : diff d G = 0) (dL : ∀ t, dvec d (L t) = 0)
    (commute : ∀ u a, d (dl u a) = dl u (d a))
    (offL : ∀ u i j, e i ≠ e j → B ((diff (dl u) Y).mulVecLin (v i)) (v j) = 0)
    (offZ : ∀ i j, e i ≠ e j → B ((diff d Y).mulVecLin (v i)) (v j) = 0) :
    dvec d (P.mulVecLin (L x)) = 0 := by
  apply h.detect
  intro u t
  have dzq : d (B (P.mulVecLin (L x)) (L t)) = 0 := by
    rw [d_pair_fixed h.gram d dG, s.transport d offZ (h.inside x) (h.inside t), dL,
      dL, map_zero, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  have dut : dvec d ((M u).mulVecLin (L t)) = 0 := by
    rw [← h.dL]
    funext i
    change d (dl u (L t i)) = 0
    rw [commute, show d (L t i) = 0 from congrFun (dL t) i, map_zero]
  have mixed := congrArg d (ell_derivative s h u x t (offL u))
  rw [commute, dzq, map_zero, Derivation.leibniz, d_pair_fixed h.gram d dG, dut,
    map_zero, add_zero, show d (3 : K) = 0 from d.map_natCast 3, smul_zero, add_zero,
    smul_eq_mul] at mixed
  exact (mul_eq_zero.mp mixed.symm).resolve_left (by norm_num)

/-- If a z-constant vector pairs to zero with every zt, differentiate
these identities to see it pairs to zero with every ut. This works even
when ℓT + zT is a proper subspace of the degree-two piece. -/
theorem Products.detect_moving (h : Products B G L M dl v e)
    (dz : T → Derivation F K K) (Z : T → n → K)
    (dG : ∀ u, diff (dz u) G = 0)
    (dZ : ∀ u t, dvec (dz u) (Z t) = (M u).mulVecLin (L t))
    (a : n → K) (da : ∀ u, dvec (dz u) a = 0) (orth : ∀ t, B a (Z t) = 0) :
    a = 0 := by
  apply h.detect
  intro u t
  have hh := congrArg (dz u) (orth t)
  rw [d_pair_fixed h.gram _ (dG u), da, dZ, map_zero, LinearMap.zero_apply, zero_add,
    map_zero] at hh
  exact hh

/-- Z t represents zt. Its z-derivatives run through all products ut.
The two off-diagonal conditions are the conclusions of
`ProjectorJet.derivative_cross_of_multiplier` in the two families. -/
structure Variations (B : LinearMap.BilinForm K (n → K)) (G Y : Matrix n n K)
    (L Z : T → n → K) (M : T → Matrix n n K) (dl dz : T → Derivation F K K)
    (v : ι → n → K) (e : ι → K) : Prop where
  insideZ : ∀ u, Z u ∈ Submodule.span K (Set.range v)
  dG : ∀ u, diff (dz u) G = 0
  dL : ∀ u t, dvec (dz u) (L t) = 0
  dZ : ∀ u t, dvec (dz u) (Z t) = (M u).mulVecLin (L t)
  dM : ∀ u t, diff (dz u) (M t) = 0
  commute : ∀ a u b, dz a (dl u b) = dl u (dz a b)
  offL : ∀ u i j, e i ≠ e j → B ((diff (dl u) Y).mulVecLin (v i)) (v j) = 0
  offZ : ∀ u i j, e i ≠ e j → B ((diff (dz u) Y).mulVecLin (v i)) (v j) = 0

variable {Z : T → n → K} {dz : T → Derivation F K K}
  (r : Variations B G Y L Z M dl dz v e)

include r h in
theorem moving_ext {a b : n → K}
    (da : ∀ u, dvec (dz u) a = 0) (db : ∀ u, dvec (dz u) b = 0)
    (orth : ∀ t, B a (Z t) = B b (Z t)) : a = b := by
  apply sub_eq_zero.mp
  apply h.detect_moving dz Z r.dG r.dZ
  · intro u
    funext i
    change dz u (a i - b i) = 0
    rw [map_sub, show dz u (a i) = 0 from congrFun (da u) i,
      show dz u (b i) = 0 from congrFun (db u) i, sub_zero]
  · intro t
    rw [map_sub, LinearMap.sub_apply, orth, sub_self]

variable [CharZero K]
include h s r

theorem fixed_product (a b u : T) :
    dvec (dz u) ((M a).mulVecLin (P.mulVecLin (L b))) = 0 := by
  rw [d_mulVec, r.dM,
    z_derivative s h _ b (r.dG u) (r.dL u) (r.commute u) r.offL (r.offZ u),
    map_zero, add_zero, Matrix.mulVecLin_apply, Matrix.zero_mulVec]

/-- The normalized symmetry following (6) in §3. Multiplication by ℓ
then gives x f(t) = t f(x) for f(t) = P(ℓt). -/
theorem projected_symmetry
    (exchange : ∀ x t, (M x).mulVecLin (L t) = (M t).mulVecLin (L x))
    (x t : T) :
    (M x).mulVecLin (P.mulVecLin (L t)) = (M t).mulVecLin (P.mulVecLin (L x)) := by
  apply moving_ext h r (fixed_product s h r x t) (fixed_product s h r t x)
  intro u
  rw [← s.swap (M x) (h.off x) (h.inside t) (r.insideZ u),
    ← s.swap (M t) (h.off t) (h.inside x) (r.insideZ u), exchange]

/-- The second differentiation step of §3. This identity already holds
for f(x) = P(ℓx), before choosing a prolongation f(x) = x u₀. -/
theorem projected_derivative (a x : T) :
    dvec (dl a) (P.mulVecLin (L x)) = (M a).mulVecLin (P.mulVecLin (L x)) := by
  refine moving_ext h r ?_ (fixed_product s h r a x) ?_
  · intro u
    have fixed := z_derivative s h _ x (r.dG u) (r.dL u) (r.commute u) r.offL (r.offZ u)
    funext i
    change dz u (dl a (P.mulVecLin (L x) i)) = 0
    rw [r.commute, show dz u (P.mulVecLin (L x) i) = 0 from congrFun fixed i, map_zero]
  · intro t
    rw [s.transport (dl a) (r.offL a) (h.inside x) (r.insideZ t), h.dL,
      s.swap (M a) (h.off a) (h.inside x) (r.insideZ t)]

/-- Scalar action on ℓT given the two prolongation assertions of §1.
Index the constant basis vectors of degree one by T, with coordinates
`basis t` and multiplication matrices `X t`. The two prolongation
hypotheses concern arbitrary families on that basis. The derivative
family of the first factor satisfies the second symmetry by the
preceding two theorems. -/
theorem projected_scalar {m : Type*} [Fintype m] (basis : T → m → K)
    (X : T → Matrix n m K)
    (constant : ∀ a x i j, dl a (X x i j) = 0)
    (product : ∀ x t, (X x).mulVecLin (basis t) = (M x).mulVecLin (L t))
    (exchange : ∀ x t, (M x).mulVecLin (L t) = (M t).mulVecLin (L x))
    (first : ∀ f : T → n → K, (∀ x t, (M x).mulVecLin (f t) = (M t).mulVecLin (f x)) →
      ∃ u : m → K, ∀ x, f x = (X x).mulVecLin u)
    (second : ∀ b : T → m → K, (∀ x t, (X x).mulVecLin (b t) = (X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • basis a) :
    ∃ c : K, ∀ a, P.mulVecLin (L a) = c • L a := by
  have symm := projected_symmetry s h r exchange
  obtain ⟨u, hu⟩ := first (fun t => P.mulVecLin (L t)) symm
  have step (x t : T) : (X x).mulVecLin (dvec (dl t) u) =
      (M t).mulVecLin (P.mulVecLin (L x)) := by
    rw [← projected_derivative s h r, hu]
    funext i
    change dotProduct (X x i) (dvec (dl t) u) = dl t (dotProduct (X x i) u)
    rw [d_dot, show dvec (dl t) (X x i) = 0 from funext (constant t x i),
      zero_dotProduct, zero_add]
  obtain ⟨c, hc⟩ := second (fun a => dvec (dl a) u) (by
    intro x t
    rw [step, step, symm])
  refine ⟨c, fun a => sub_eq_zero.mp (h.detect _ ?_)⟩
  intro x t
  have hx := step x a
  rw [hc, map_smul, product, symm] at hx
  rw [← h.self, map_sub, map_smul, ← hx, sub_self, map_zero, LinearMap.zero_apply]

omit h s r [CharZero K] in
/-- Finish the spectral argument of §3 from scalar action on ℓT.
`separates` is nondegeneracy on J tested on the spanning family ℓt, zt.
The projector selects one nonzero eigenspace. Since zt = M_z(ℓt),
equation (3) propagates the scalar to every block, forcing a single
eigenvalue on J. No nondegeneracy on the splitting field's complement
or simplicity of the selected eigenvalue is needed. -/
theorem Blocks.scalar_on_moving (s : Blocks B P Y v p e)
    (L Z : T → n → K) (Mz : Matrix n n K)
    (inside : ∀ t, L t ∈ Submodule.span K (Set.range v))
    (mulZ : ∀ t, Mz.mulVecLin (L t) = Z t)
    (off : ∀ i j, e i ≠ e j → B (Mz.mulVecLin (v i)) (v j) = 0)
    (separates : ∀ i, (∀ t, B (L t) (v i) = 0) → (∀ t, B (Z t) (v i) = 0) → v i = 0)
    (scalar : ∃ c : K, ∀ t, P.mulVecLin (L t) = c • L t)
    (k : ι) (active : v k ≠ 0) (selected : p k = 1)
    (single : ∀ i, p i = 1 → e i = e k)
    {a : n → K} (ha : a ∈ Submodule.span K (Set.range v)) :
    Y.mulVecLin a = e k • a := by
  obtain ⟨c, hc⟩ := scalar
  have forced (i : ι) (hi : v i ≠ 0) : p i = c := by
    by_contra hne
    apply hi
    apply separates
    · intro t
      have hh := s.pSelf (L t) (v i)
      rw [hc, s.hp, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hh
      exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr hh.symm))).resolve_left
        (sub_ne_zero.mpr hne)
    · intro t
      have hh := s.swap Mz off (inside t)
        (Submodule.subset_span (Set.mem_range_self i))
      rw [mulZ, s.pSelf, s.hp, hc, map_smul, map_smul, mulZ, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hh
      exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr hh))).resolve_left
        (sub_ne_zero.mpr hne)
  have hc1 := (forced k active).symm.trans selected
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hz : v i = 0
    · rw [hz, map_zero, smul_zero]
    · rw [s.he, single i ((forced i hz).trans hc1)]
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul b x _ hx => rw [map_smul, hx, smul_comm]

#print axioms projected_symmetry
#print axioms projected_derivative
#print axioms projected_scalar
#print axioms Blocks.scalar_on_moving

end KiwiLean.P26a.PencilAdvance
