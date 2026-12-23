import KiwiLean.R404.Dec23ActualZeroReads
import KiwiLean.R404.Dec23LeadingFromContinuousTents
/-! Genuine ordinary area intensity for every triangular soft volume tent
at limiting parameter zero, allowing all lattice parameter paths in the
full natural window, rather than only fixed critical Bernoulli data. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

def probTent {v:ℝ}(vp:0<v):VolumeRead where
  test:=fun x=>volumeTent ((x-1)/v)
  continuous:=volumeTent_cont.comp ((continuous_id.sub continuous_const).div_const v)
  unit:=fun _=>⟨volumeTent_nonneg _,volumeTent_le_one _⟩
  off:=fun _ h=>volumeTent_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) vp.le))

theorem natural_zero_tent_means {M D J c:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    (hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(camia:CamiaWholePlaneMultipoints):
    ∀h:ℕ,0<h→Nonempty (OrdinaryTentMean 0 h):=by
  intro h hp
  let v:=positiveTentWidth h
  have vp:0<v:=by dsimp only [v,positiveTentWidth];positivity
  let F:=probTent vp
  obtain ⟨A,H⟩:=F.zero_all_paths env J1 four hc disk camia
  refine ⟨⟨A,?_⟩⟩
  intro m p grow ang
  let R (i:ℕ):ℝ:=(m i:ℝ)^(1/volumeExponent)
  have byGeom:0<1/volumeExponent:=by norm_num [volumeExponent]
  have inf:Tendsto R atTop atTop:=(tendsto_rpow_atTop byGeom).comp (tendsto_natCast_atTop_atTop.comp grow)
  have scale₁ (n:ℕ): ((n:ℝ)^(1/volumeExponent))^(3/4:ℝ)=(n:ℝ)^(36/91:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;norm_num [volumeExponent]
  have scale₂ (n:ℕ): ((n:ℝ)^(1/volumeExponent))^armExponent=(n:ℝ)^(5/91:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;norm_num [volumeExponent,armExponent]
  have rescale (n:ℕ): ((n:ℝ)^(1/volumeExponent))^volumeExponent=(n:ℝ):=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n),div_mul_cancel₀ _ (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]
  have small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) atTop (𝓝 0):=by
    have Z:=ang.abs
    rw [abs_zero] at Z
    refine Z.congr (fun n=> ?_)
    change |((p n:ℝ)-1/2)*(m n:ℝ)^(36/91:ℝ)|=_
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),show (R n)^(3/4:ℝ)=(m n:ℝ)^(36/91:ℝ) from scale₁ _]
    rfl
  refine (H inf p small).congr (fun n=> ?_)
  dsimp only [VolumeRead.full, F,probTent,finiteVolumeValue,R,v,areaTemplate]
  rw [scale₂,rescale]

theorem natural_zero_atom {M D J c cV:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    (hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(camia:CamiaWholePlaneMultipoints)
    (upper:UniformLocalUpper 1 1 1)
    (criticalAtom:Tendsto (fun n:ℕ=>leadingAtom n critical) atTop (𝓝 ((5/91:ℝ)*cV))):
    ∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
      Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 0) →
      Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  have U:UniformLocalUpper (|(0:ℝ)|+1) 1 1:=by simpa only [abs_zero,zero_add] using upper
  obtain ⟨L,all⟩:=leading_limit_from_tent_means U (natural_zero_tent_means env J1 four hc disk camia)
  have eq:L=(5/91:ℝ)*cV:=tendsto_nhds_unique (all id (fun _=>critical) tendsto_id (by
    simpa only [leadingArgument,show (critical:ℝ)=1/2 from rfl,sub_self,zero_mul] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0)))) criticalAtom
  exact eq ▸ all

#print axioms natural_zero_tent_means
#print axioms natural_zero_atom
end KiwiLean.R404.Triangular.RecordCross