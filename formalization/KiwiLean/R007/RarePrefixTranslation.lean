import KiwiLean.R007.NormalizedEndpoints
/-! An injection which pays *relative* mass even for exponentially
rare cut tests. One extra favorable count at index K adds min(k,K) to
every cut and costs exactly q^K in Boltzmann mass. There is also an
exact same-map comparison on distinct size fibers n and n+K. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def bumpWing {d:ℕ} (j:Fin d) (x:Fin d→ℕ):Fin d→ℕ:=
  fun i=>x i+(if i=j then 1 else 0)

def bumpFavorable {d:ℕ} (j:Fin d) (v:ArrayPair d):ArrayPair d:=(v.1,bumpWing j v.2)

theorem weighted_bump {d:ℕ} (j:Fin d) (x w:Fin d→ℕ) :
    (∑i,w i*bumpWing j x i)=(∑i,w i*x i)+w j := by
  simp [bumpWing,mul_add,sum_add_distrib,mul_ite]

theorem bump_area {d:ℕ} (j:Fin d) (v:ArrayPair d):
    sizeOfArrays d (bumpFavorable j v)=sizeOfArrays d v+(j.val+1) := by
  change d^2+arrayMass v.1+(∑i:Fin d,(i.val+1)*bumpWing j v.2 i) = d^2+arrayMass v.1+(∑i:Fin d,(i.val+1)*v.2 i)+(j.val+1)
  rw [weighted_bump];omega

theorem bump_mass {d:ℕ} (j:Fin d) (v:ArrayPair d) (k:ℕ):
    cappedMass k (bumpFavorable j v).2=cappedMass k v.2+min k (j.val+1) := by
  exact weighted_bump j v.2 (fun i=>min k (i.val+1))

theorem bump_injective {d:ℕ} (j:Fin d):Function.Injective (bumpFavorable j):=by
  rintro ⟨x,y⟩ ⟨z,w⟩ he
  have E:=congrArg Prod.fst he
  have F:=congrArg Prod.snd he
  change x=z at E
  apply Prod.ext E
  funext i
  exact Nat.add_right_cancel (congrFun F i)

theorem bump_atom {d:ℕ} (q:Tilt) (j:Fin d) (v:ArrayPair d):
    pairLaw q d {bumpFavorable j v}=ENNReal.ofReal ((q:ℝ)^(j.val+1))*(pairLaw q d {v}) := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg q.property.1.le _)]
  change (pairLaw q d).real {bumpFavorable j v}=(q:ℝ)^(j.val+1)*(pairLaw q d).real {v}
  rw [pairLaw_atom,pairLaw_atom]
  dsimp [bumpFavorable,arrayMass]
  rw [weighted_bump,←add_assoc,pow_add];ring

theorem bump_push_law {d:ℕ} (q:Tilt) (j:Fin d):
    ENNReal.ofReal ((q:ℝ)^(j.val+1)) • ((pairLaw q d).map (bumpFavorable j)) =
      (pairLaw q d).restrict (Set.range (bumpFavorable j)) := by
  apply Measure.ext_of_singleton
  intro y
  let f:=bumpFavorable j
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h:y∈Set.range f
  · obtain ⟨v,rfl⟩:=h
    have H:f ⁻¹' {f v}={v}:=by ext z;exact (bump_injective j).eq_iff
    have I:{f v}∩Set.range f={f v}:=Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Set.mem_range_self v))
    rw [H,I];exact (bump_atom q j v).symm
  · have H:f ⁻¹' {y}=∅:=by ext v;change f v=y ↔ False;simp only [iff_false];exact fun e=>h ⟨v,e⟩
    have I:{y}∩Set.range f=∅:=by
      ext z;change (z=y ∧ z∈Set.range f)↔False
      exact ⟨fun ⟨e,he⟩=>h (e ▸ he),False.elim⟩
    rw [H,I,measure_empty,mul_zero]

theorem shifted_events_bound {d:ℕ} (q:Tilt) (j:Fin d) (B C:Set (ArrayPair d))
    (inj:∀v∈B,bumpFavorable j v∈C) :
    ENNReal.ofReal ((q:ℝ)^(j.val+1))*pairLaw q d B≤pairLaw q d C := by
  have E:=congrArg (fun μ:Measure (ArrayPair d)=>μ C) (bump_push_law q j)
  have hc:MeasurableSet C:=(Set.to_countable C).measurableSet
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _) hc,
    Measure.restrict_apply hc] at E
  have T : ENNReal.ofReal ((q:ℝ)^(j.val+1))*pairLaw q d B ≤
      ENNReal.ofReal ((q:ℝ)^(j.val+1))*pairLaw q d (bumpFavorable j ⁻¹' C) := by
    gcongr
    exact inj
  exact (T.trans_eq E).trans (measure_mono Set.inter_subset_left)

/-- The remaining cuts may already have arbitrary thresholds. Thus the
cost is still relative if all right-end tests are imposed in advance. -/
theorem rare_cut_shift_relative {d:ℕ} (q:Tilt) (j:Fin d) (base gain:ℕ→ℕ)
    (h:∀k≤d,gain k≤min k (j.val+1)):
    ENNReal.ofReal ((q:ℝ)^(j.val+1))*pairLaw q d {v|gapTests base ⟨d,v⟩}
      ≤ pairLaw q d {v|gapTests (fun k=>base k+gain k) ⟨d,v⟩} := by
  apply shifted_events_bound
  intro v hv k hk
  change cappedMass k v.1+(base k+gain k)≤cappedMass k (bumpFavorable j v).2
  rw [bump_mass,←Nat.add_assoc]
  exact Nat.add_le_add (hv k hk) (h k hk)

theorem rare_cut_shift_fiber {d:ℕ} (q:Tilt) (j:Fin d) (base gain:ℕ→ℕ)
    (h:∀k≤d,gain k≤min k (j.val+1)) (n:ℕ):
    ENNReal.ofReal ((q:ℝ)^(j.val+1))*
      pairLaw q d {v|gapTests base ⟨d,v⟩ ∧ sizeOfArrays d v=n}
      ≤ pairLaw q d {v|gapTests (fun k=>base k+gain k) ⟨d,v⟩ ∧ sizeOfArrays d v=n+(j.val+1)} := by
  apply shifted_events_bound
  rintro v ⟨hv,hn⟩
  refine ⟨?_,by rw [bump_area,hn]⟩
  intro k hk
  change cappedMass k v.1+(base k+gain k)≤cappedMass k (bumpFavorable j v).2
  rw [bump_mass,←Nat.add_assoc]
  exact Nat.add_le_add (hv k hk) (h k hk)

theorem rare_prefix_correction_lower {d:ℕ} (q:Tilt) (j:Fin d) (s:ℕ→ℕ)
    (h:∀k≤d,s k≤min k (j.val+1)):
    ENNReal.ofReal ((q:ℝ)^(j.val+1))*pairLaw q d {v|gapTests (fun _=>0) ⟨d,v⟩}
      ≤ pairLaw q d {v|gapTests s ⟨d,v⟩} := by
  apply shifted_events_bound
  intro v hv k hk
  change cappedMass k v.1+s k≤cappedMass k (bumpFavorable j v).2
  rw [bump_mass]
  have A:=hv k hk
  change cappedMass k v.1+0≤cappedMass k v.2 at A
  exact Nat.add_le_add (by simpa using A) (h k hk)

theorem rare_prefix_area_fiber_lower {d:ℕ} (q:Tilt) (j:Fin d) (s:ℕ→ℕ)
    (h:∀k≤d,s k≤min k (j.val+1)) (n:ℕ):
    ENNReal.ofReal ((q:ℝ)^(j.val+1))*
      pairLaw q d {v|gapTests (fun _=>0) ⟨d,v⟩ ∧ sizeOfArrays d v=n}
      ≤ pairLaw q d {v|gapTests s ⟨d,v⟩ ∧ sizeOfArrays d v=n+(j.val+1)} := by
  apply shifted_events_bound
  rintro v ⟨hv,hn⟩
  refine ⟨?_,by rw [bump_area,hn]⟩
  intro k hk
  change cappedMass k v.1+s k≤cappedMass k (bumpFavorable j v).2
  rw [bump_mass]
  have A:=hv k hk
  change cappedMass k v.1+0≤cappedMass k v.2 at A
  exact Nat.add_le_add (by simpa using A) (h k hk)

#print axioms rare_prefix_correction_lower
#print axioms rare_prefix_area_fiber_lower
end KiwiLean.R007.BlockFourier
