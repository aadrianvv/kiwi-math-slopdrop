import KiwiLean.R404.Dec24ShapeExactSequence
import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.Dec24SpatialPathCore
import KiwiLean.R404.MovingParameterLimits

/-! Any actual exact-mass sequence has increasingly spaced submeshes on
which its *literal* bias is one admissible near-critical path. Pairwise
limits then force a single common limit through arbitrary real meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Function Metric
open scoped Topology Real

private def fillConstant (lam:ℝ):NearCriticalSpatialPath lam :=
  ⟨nearCriticalProbability lam,fun _=>lam,tendsto_const_nhds,nearCriticalProbability_eventually_eq lam⟩

private theorem realize_raw_path {lam:ℝ} {r:ℕ→ℝ} {p:ℕ→Set.Icc (0:ℝ) 1}
    (inc:StrictMono r) (rp:∀i,0<r i)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(r i)^(3/4:ℝ)) atTop (𝓝 lam)) :
    ∃P:NearCriticalSpatialPath lam,∀i,P.p (r i)=p i := by
  classical
  let z i:=((p i:ℝ)-1/2)*(r i)^(3/4:ℝ)
  let f (R:ℝ):=if h:R∈range r then z h.choose else lam
  have val (i:ℕ): f (r i)=z i:=by
    have H:r i∈range r:=mem_range_self i
    rw [show f (r i)=z H.choose from dite_eq_left H,inc.injective H.choose_spec]
  have lim:Tendsto f atTop (𝓝 lam):=by
    apply Metric.tendsto_atTop.mpr
    intro ε ep
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp bias ε ep
    refine ⟨r N,fun R ht=>?_⟩
    by_cases h:R∈range r
    · obtain ⟨i,rfl⟩:=h; rw [val];exact hN i (inc.le_iff_le.mp ht)
    · rw [show f R=lam from dite_eq_right h,dist_self];exact ep
  let p' (R:ℝ):=if h:R∈range r then p h.choose else nearCriticalProbability lam R
  have idp (i:ℕ):p' (r i)=p i:=by
    have H:r i∈range r:=mem_range_self i
    rw [show p' (r i)=p H.choose from dite_eq_left H,inc.injective H.choose_spec]
  refine ⟨⟨p',f,lim,?_⟩,idp⟩
  filter_upwards [nearCriticalProbability_eventually_eq lam] with R other
  by_cases rr:R∈range r
  · obtain ⟨i,rfl⟩:=rr; rw [idp,val]
    dsimp only [z];rw [Real.rpow_neg (rp i).le,mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos (rp i) _).ne',mul_one];ring
  · rw [show p' R=nearCriticalProbability lam R from dite_eq_right rr,
      show f R=lam from dite_eq_right rr];exact other

theorem marked_roaming_transfer {lam v:ℝ} (nonempty:Nonempty (ShapeExactSequence lam v))
    (F:Set.Icc (0:ℝ) 1→ℝ→ℕ→ℝ)
    (pair:∀(P:Bool→NearCriticalSpatialPath lam)(r:Bool→ℕ→ℝ), (∀j i,0<r j i) →
      (∀j,Tendsto (r j) atTop atTop) → ∀n:Bool→ℕ→ℕ,
      (∀j,Tendsto (fun i=>(n j i:ℝ)/(r j i)^volumeExponent) atTop (𝓝 v)) →
      ∃A:ℝ,∀b,Tendsto (fun i=>F ((P b).p (r b i)) (r b i) (n b i)) atTop (𝓝 A)) :
    ∃A:ℝ,∀s:ShapeExactSequence lam v,Tendsto (fun i=>F (s.p i) (s.R i) (s.n i)) atTop (𝓝 A) := by
  let ref:=Classical.choice nonempty
  let p₀:=fillConstant lam
  let refVal i:=F (p₀.p (ref.R i)) (ref.R i) (ref.n i)
  have both (P:NearCriticalSpatialPath lam) (R:ℕ→ℝ) (rp:∀i,0<R i) (large:Tendsto R atTop atTop)
      (n:ℕ→ℕ) (size:Tendsto (fun i=>(n i:ℝ)/(R i)^volumeExponent) atTop (𝓝 v)) :
      ∃A:ℝ,Tendsto refVal atTop (𝓝 A) ∧ Tendsto (fun i=>F (P.p (R i)) (R i) (n i)) atTop (𝓝 A):=by
    let pp (j:Bool):=if j then P else p₀
    let rr (j:Bool):=if j then R else ref.R
    let nn (j:Bool):=if j then n else ref.n
    obtain ⟨A,hA⟩:=pair pp rr (fun j=>by cases j <;> first | exact ref.positiveR | exact rp)
      (fun j=>by cases j <;> first | exact ref.large | exact large) nn
      (fun j=>by cases j <;> first | exact ref.size | exact size)
    exact ⟨A,hA false,hA true⟩
  obtain ⟨A,reference,_⟩:=both p₀ ref.R ref.positiveR ref.large ref.n ref.size
  refine ⟨A,fun s=>?_⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g,hg,hmono⟩:=strictMono_subseq_of_tendsto_atTop (s.large.comp hf)
  have co:=hf.comp hg.tendsto_atTop
  obtain ⟨P,idp⟩:=realize_raw_path (p:=s.p ∘ f ∘ g) hmono (fun i=>s.positiveR _) (s.bias.comp co)
  obtain ⟨B,h₀,h₁⟩:=both P ((s.R ∘ f) ∘ g) (fun _=>s.positiveR _) (s.large.comp co) (s.n ∘ f ∘ g) (s.size.comp co)
  rw [←tendsto_nhds_unique reference h₀] at h₁
  refine ⟨g,h₁.congr (fun i=>?_ )⟩
  rw [idp i]
  rfl

#print axioms marked_roaming_transfer
end KiwiLean.R404.Triangular
end
