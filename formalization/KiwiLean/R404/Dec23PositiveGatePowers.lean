import KiwiLean.R404.Dec23FlexibleQueryWeight
import KiwiLean.R404.Dec23AnnularBothGates
import KiwiLean.R404.Dec23ShellScaleInventory
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def freeExponent (k:ℕ):ℝ:=if k=2 then 1 else 33/16

theorem query_exponents (Q:ShellQuery):
    0≤phaseExponent Q.whites Q.inner ∧ phaseExponent Q.whites Q.inner≤5/2 ∧
    0≤freeExponent Q.whites ∧ freeExponent Q.whites≤5/2 ∧
    (phaseExponent Q.whites Q.inner-freeExponent Q.whites=0 ∨ phaseExponent Q.whites Q.inner-freeExponent Q.whites=1/4):=by
  rcases Q.kind with k|k <;> by_cases q:Q.inner≤3 <;> norm_num [k,q,phaseExponent,freeExponent]

theorem smaller_gate_inside {Q:ShellQuery} {K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) {u:ℕ}(lo:Q.inner≤u) (lt:u<Q.outer):
    phaseCost p Q.whites Q.center Q.inner u≤K*((Q.inner:ℝ)/u)^(phaseExponent Q.whites Q.inner):=by
  let A:ShellQuery:=⟨Q.center,Q.whites,Q.inner,u,Q.kind,Q.pos,lo⟩
  exact lower A (lower_outer_rank A Q lt) p cp le_rfl

theorem smaller_gate_outside {Q:ShellQuery} {K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) {s:ℕ}(gt:Q.inner<s) (large:3<s) (le:s≤Q.outer):
    phaseCost p Q.whites Q.center s Q.outer≤K*((s:ℝ)/Q.outer)^(freeExponent Q.whites):=by
  let A:ShellQuery:=⟨Q.center,Q.whites,s,Q.outer,Q.kind,Q.pos.trans gt,le⟩
  have cap:=lower A (larger_inner_rank (A:=A) (B:=Q) rfl gt) p cp le_rfl
  change phaseCost p Q.whites Q.center s Q.outer≤K*((s:ℝ)/Q.outer)^(phaseExponent Q.whites s) at cap
  have same:phaseExponent Q.whites s=freeExponent Q.whites:=by simp [phaseExponent,freeExponent,not_le.mpr large]
  rwa [same] at cap

theorem flag_empty_before_source {c x:Site}{r T k:ℕ}(off:latticeDist c x<r):shellTimeFlag k c r T x=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro w flagged
  apply flagged.2
  apply (shell_reads k c r T (Function.update w x true) (Function.update w x false) ?_).mp flagged.1
  intro z hz
  have ne:z≠x:=by intro eq;subst z;apply hz.2;change latticeDist c x≤r-1;omega
  simp only [Function.update_of_ne ne]

def gateFactor:ℝ:=(64:ℝ)^(5/2:ℝ)

theorem power_le_gateFactor {u v e:ℝ}(up:0≤u) (vp:0≤v) (small:u≤64*v) (ep:0≤e) (ehi:e≤5/2):
    u^e≤gateFactor*v^e:=by
  calc _≤(64*v)^e:=Real.rpow_le_rpow up small ep
       _=64^e*v^e:=Real.mul_rpow (by norm_num) vp
       _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤64) ehi) (Real.rpow_nonneg vp _)

theorem hard_query_wide {Q:ShellQuery}{K:ℝ}(large:gateFactor≤K) (hard:K*anchorWeight Q<1):64*Q.inner≤Q.outer:=by
  by_contra! h
  have rp:0<(Q.inner:ℝ):=by exact_mod_cast Q.pos
  have tp:0<(Q.outer:ℝ):=by exact_mod_cast Q.pos.trans_le Q.ordered
  have r:(Q.outer:ℝ)≤64*(Q.inner:ℝ):=by exact_mod_cast h.le
  have ratio:(1:ℝ)≤64*((Q.inner:ℝ)/Q.outer):=by rw [←mul_div_assoc];exact (one_le_div tp).mpr r
  let e:=phaseExponent Q.whites Q.inner
  have ex:=query_exponents Q
  have hp:=Real.one_le_rpow ratio ex.1
  rw [Real.mul_rpow (by norm_num:0≤(64:ℝ)) (div_nonneg rp.le tp.le)] at hp
  have hi:(64:ℝ)^e≤gateFactor:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤64) ex.2.1
  exact hard.not_ge (hp.trans (mul_le_mul_of_nonneg_right (hi.trans large) (anchorWeight_pos Q).le))

#print axioms smaller_gate_outside
#print axioms flag_empty_before_source
#print axioms hard_query_wide
end KiwiLean.R404.Triangular.ArmMenger