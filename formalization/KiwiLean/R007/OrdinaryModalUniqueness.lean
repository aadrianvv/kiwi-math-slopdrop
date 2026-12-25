import KiwiLean.R007.ExactModalPooledNumerator

/-! Any converging sequence of positive inverse temperatures and
macroscopic sides has the SAME ordinary sharp coefficient at modal
ratio log 2, once existence along each such sequence is proved. The
interleaving argument prevents phase-dependent or subsequence-specific
constants from silently entering the uniform Durfee averaging. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

def weave {α:Type*}(f g:ℕ→α)(n:ℕ):α := if n%2=0 then f (n/2) else g (n/2)

theorem weave_even {α:Type*}(f g:ℕ→α)(n:ℕ):weave f g (2*n)=f n:=by
  unfold weave
  rw [ite_eq_left (by omega),show 2*n/2=n by omega]

theorem weave_odd {α:Type*}(f g:ℕ→α)(n:ℕ):weave f g (2*n+1)=g n:=by
  unfold weave
  rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]

theorem weave_tendsto {α:Type*}{l:Filter α}{f g:ℕ→α}
    (hf:Tendsto f atTop l)(hg:Tendsto g atTop l):
    Tendsto (weave f g) atTop l:=by
  apply tendsto_def.mpr;intro S hS
  obtain ⟨a,ha⟩:=eventually_atTop.mp (hf.eventually (show ∀ᶠ x in l,x∈S from hS))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (hg.eventually (show ∀ᶠ x in l,x∈S from hS))
  change ∀ᶠ n in atTop,weave f g n∈S
  refine eventually_atTop.mpr ⟨2*max a b,?_⟩
  intro n hn
  have H:max a b≤n/2:=by omega
  unfold weave
  split_ifs
  · exact ha _ ((le_max_left _ _).trans H)
  · exact hb _ ((le_max_right _ _).trans H)

theorem twice_tendsto : Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
  apply tendsto_atTop.mpr;intro a;filter_upwards [eventually_ge_atTop a] with n hn;omega

theorem twice_succ_tendsto : Tendsto (fun n:ℕ=>2*n+1) atTop atTop:=by
  apply tendsto_atTop.mpr;intro a;filter_upwards [eventually_ge_atTop a] with n hn;omega

theorem modal_convergence_unique (θ:ℝ)
    (existence:∀(M:ℕ→ℝ)(p:∀n,0<M n)(d:ℕ→ℕ),
      Tendsto M atTop atTop→Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)→
        ∃ c:ℝ,0<c ∧ Tendsto (fun n=>(M n)^θ*signPrice (p n) (d n)) atTop (𝓝 c)):
    ∃ c:ℝ,0<c ∧ OrdinaryModalSharp θ c:=by
  have bp:0<b:=log_pos (by norm_num)
  let M₀:=fun n:ℕ=>((n:ℝ)+1)/b
  let d₀:=fun n:ℕ=>n+1
  have p₀(n:ℕ):0<M₀ n:=by dsimp[M₀];positivity
  have lim₀:Tendsto M₀ atTop atTop:=
    (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const bp
  have mod₀:Tendsto (fun n=>(d₀ n:ℝ)/M₀ n) atTop (𝓝 b):=by
    apply tendsto_const_nhds.congr
    intro n;dsimp[M₀,d₀];push_cast
    have H:0<(n:ℝ)+1:=by positivity
    field_simp [bp.ne',H.ne']
  obtain ⟨c,cp,hc⟩:=existence M₀ p₀ d₀ lim₀ mod₀
  refine ⟨c,cp,?_⟩
  intro M p d large modal
  let T:=weave M₀ M
  let e:=weave d₀ d
  have tp(n:ℕ):0<T n:=by
    unfold T weave
    split_ifs
    · exact p₀ _
    · exact p _
  have tl:Tendsto T atTop atTop:=weave_tendsto lim₀ large
  have tm:Tendsto (fun n=>(e n:ℝ)/T n) atTop (𝓝 b):=by
    apply (weave_tendsto mod₀ modal).congr
    intro n;dsimp[e,T,weave];split_ifs <;> rfl
  obtain ⟨a,_,ha⟩:=existence T tp e tl tm
  have h0:Tendsto (fun n=>(M₀ n)^θ*signPrice (p₀ n) (d₀ n)) atTop (𝓝 a):=by
    apply (ha.comp twice_tendsto).congr
    intro n
    change (T (2*n))^θ*signPrice (tp (2*n)) (e (2*n))=_
    rw [show e (2*n)=d₀ n from weave_even d₀ d n]
    have eq: (⟨T (2*n),tp (2*n)⟩:{x:ℝ // 0<x})=⟨M₀ n,p₀ n⟩ :=
      Subtype.ext (weave_even M₀ M n)
    exact congrArg (fun x:{x:ℝ // 0<x}=>x.val^θ*signPrice x.property (d₀ n)) eq
  have h1:Tendsto (fun n=>(M n)^θ*signPrice (p n) (d n)) atTop (𝓝 a):=by
    apply (ha.comp twice_succ_tendsto).congr
    intro n
    change (T (2*n+1))^θ*signPrice (tp (2*n+1)) (e (2*n+1))=_
    rw [show e (2*n+1)=d n from weave_odd d₀ d n]
    have eq: (⟨T (2*n+1),tp (2*n+1)⟩:{x:ℝ // 0<x})=⟨M n,p n⟩ :=
      Subtype.ext (weave_odd M₀ M n)
    exact congrArg (fun x:{x:ℝ // 0<x}=>x.val^θ*signPrice x.property (d n)) eq
  have eq:=tendsto_nhds_unique h0 hc
  rwa [eq] at h1

#print axioms modal_convergence_unique
end KiwiLean.R007.BlockFourier.Temperature
