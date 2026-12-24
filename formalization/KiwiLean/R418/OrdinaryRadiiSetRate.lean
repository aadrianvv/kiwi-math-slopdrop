import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.OrbitAllowances

/-! A one-colour relation is exactly a finite subset. The universal decorated disk
gives the sharp ordinary root one in every infinite degree, with oligomorphy on
sets proved from its degree strata rather than assumed. -/
namespace KiwiLean.R418
open Filter Finset MulAction
open scoped Pointwise NNReal ENNReal Topology
variable {α : Type*}

private def singletonTag : α↪α×Unit := ⟨fun x=>(x,()),fun _ _ h=>congrArg Prod.fst h⟩

private def oneGraph (s : Finset α) : DecorationGraph α Unit := ⟨s.map singletonTag⟩
private theorem oneGraph_mem (s : Finset α) (x : α) : (x,())∈(oneGraph s).graph ↔ x∈s :=
  mem_map' singletonTag (a:=x)
private theorem oneGraph_wt (s : Finset α) : (oneGraph s).wt (fun _=>1)=s.card := by simp [oneGraph,DecorationGraph.wt]

private noncomputable def oneTagCode [DecidableEq α] (G : Subgroup (Equiv.Perm α)) :
    ((n:ℕ)×SetOrbits G α n) ↪ DecorationGraph.Orbits G Unit := by
  let q (x : (n:ℕ)×SetOrbits G α n) : DecorationGraph.Orbits G Unit := Quotient.mk _ (oneGraph x.2.out.val)
  refine ⟨q,?_⟩
  rintro ⟨n,a⟩ ⟨m,b⟩ e
  obtain ⟨g,move⟩ := Quotient.exact e
  have transported (x) : x∈b.out.val ↔ g.val x∈a.out.val := (oneGraph_mem b.out.val x).symm.trans
    (((DecorationGraph.change_ext g.val _ _).mp move x ()).trans (oneGraph_mem a.out.val (g.val x)))
  have sy : b.out.val.map g.val.toEmbedding=a.out.val := by
    ext x; obtain ⟨y,rfl⟩ := g.val.surjective x
    exact (mem_map' g.val.toEmbedding (a:=y)).trans (transported y)
  have eq : m=n := b.out.property.symm.trans ((Finset.card_map _).symm.trans ((congrArg Finset.card sy).trans a.out.property))
  subst m
  apply congrArg (Sigma.mk n)
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := by
         apply Quotient.sound; refine ⟨g,Subtype.ext ?_⟩
         ext x; rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset,←sy,Finset.mem_map]; rfl
       _ = b := b.out_eq

private theorem actual_set_orbit_sum_of_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G)
    {z : ℝ} (hz : 0<z) (hz1 : z<1) : Summable (fun x : (n:ℕ)×SetOrbits G α n=>z^x.1) := by
  have hs := H Unit (fun _=>1) (fun _=>Nat.zero_lt_one) hz hz1 Summable.of_finite
  apply (hs.comp_injective (oneTagCode G).injective).congr
  intro x; exact congrArg (z^·) ((oneGraph_wt x.2.out.val).trans x.2.out.property)

theorem set_levels_finite_of_ordinary_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G) (n) :
    Finite (SetOrbits G α n) := by
  have h := actual_set_orbit_sum_of_radii H (z:=1/2) (by norm_num) (by norm_num)
  exact Finite.of_summable_const (pow_pos (by norm_num : (0:ℝ)<1/2) n) (h.comp_injective (sigma_mk_injective (β:=fun n=>SetOrbits G α n) (i:=n)))

theorem set_series_of_ordinary_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G)
    (z : ℝ≥0) (hz : 0<z) (hz1 : z<1) : Summable (fun n=>setOrbitSeq G α n*z^n) := by
  have h := actual_set_orbit_sum_of_radii H (z:=(z:ℝ)) hz hz1
  have b := ((summable_sigma_of_nonneg (f:=fun x : (n:ℕ)×SetOrbits G α n=>(z:ℝ)^x.1) (fun _=>pow_nonneg z.2 _)).mp h).2
  apply NNReal.summable_coe.mp
  apply b.congr
  intro n
  let := set_levels_finite_of_ordinary_radii H n
  let : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem set_root_limit_of_ordinary_radii [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  refine tendsto_of_le_liminf_of_limsup_le (actual_set_liminf_one_le G (set_levels_finite_of_ordinary_radii H)) ((limsup_le_iff).mpr ?_)
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have h : (1:ℝ≥0)<r.toNNReal := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal rt]
  have sum := set_series_of_ordinary_radii H r.toNNReal⁻¹ (inv_pos.mpr (zero_lt_one.trans h)) (inv_lt_one_of_one_lt₀ h)
  have S : Summable (fun n : ℕ=>setOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable (zero_lt_one.trans h) S] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms set_levels_finite_of_ordinary_radii
#print axioms set_root_limit_of_ordinary_radii
end KiwiLean.R418
