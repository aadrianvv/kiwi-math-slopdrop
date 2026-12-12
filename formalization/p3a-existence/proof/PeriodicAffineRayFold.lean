import AffineCellRaySum
import RayPhaseSum

namespace KiwiLean.P3a
open scoped BigOperators Classical

abbrev ResGrid (σ : Type*) (m : ℕ) := σ→Fin m

def residueOf {σ : Type*} (m : ℕ) (hm : 0<m) (y : σ→ℤ) : ResGrid σ m :=
  fun i => ⟨(y i%(m:ℤ)).toNat,by have H := Int.emod_lt_of_pos (y i) (show (0:ℤ)<(m:ℤ) by exact_mod_cast hm); omega⟩

def resVal {σ : Type*} {m : ℕ} (a : ResGrid σ m) : σ→ℤ :=
  fun i => ((a i).val:ℤ)

theorem residueOf_eq {σ : Type*} (m : ℕ) (hm : 0<m) (y : σ→ℤ) (i : σ) :
    resVal (residueOf m hm y) i=y i%(m:ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

def IsPeriodicAffineCellFn {σ : Type*} [Fintype σ] (f : (σ→ℤ)→ℚ) : Prop :=
  ∃ m : ℕ, 0<m ∧ ∀ a : ResGrid σ m,
    IsAffineCellFn (fun x => f (fun i => resVal a i+(m:ℤ)*x i))

noncomputable def rayFold {σ : Type*} (u : σ→ℤ) (i₀ : σ) (f : (σ→ℤ)→ℚ) (y : σ→ℤ) : ℚ :=
  ∑ k∈Finset.Icc 0 (y i₀),f (fun i => y i-k*u i)

noncomputable def rayPhaseCoord {σ : Type*} (u c : σ→ℤ) (i : σ) :
    IntAffine (Option σ) :=
  ⟨fun o => o.elim (-u i) (fun j => if j=i then 1 else 0),c i⟩

theorem eval_rayPhaseCoord {σ : Type*} [Fintype σ]
    (u c x : σ→ℤ) (i : σ) (k : ℤ) :
    (rayPhaseCoord u c i).eval (fun o => o.elim k x) = x i-k*u i+c i := by
  classical
  simp only [IntAffine.eval,rayPhaseCoord,Fintype.sum_option,Option.elim_none,Option.elim_some,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

noncomputable def rayPhaseUpper {σ : Type*} (i₀ : σ) (c : ℤ) : IntAffine σ :=
  ⟨(pickCoord i₀).slope,c⟩

@[simp] theorem eval_rayPhaseUpper {σ : Type*} [Fintype σ]
    (i₀ : σ) (c : ℤ) (x : σ→ℤ) :
    (rayPhaseUpper i₀ c).eval x=x i₀+c := by
  classical
  simp [rayPhaseUpper,pickCoord,IntAffine.eval,ite_mul]

theorem residue_phase_address {σ : Type*} (m : ℕ) (hm : 0<m)
    (r x u : σ→ℤ) (a : Fin m) (k : ℤ) :
    let b := fun i => r i-(a.val:ℤ)*u i
    (fun i => r i+(m:ℤ)*x i-((a.val:ℤ)+(m:ℤ)*k)*u i) =
      fun i => resVal (residueOf m hm b) i+(m:ℤ)*(x i-k*u i+b i/(m:ℤ)) := by
  dsimp only
  funext i
  rw [residueOf_eq]
  have H := Int.emod_add_mul_ediv (r i-(a.val:ℤ)*u i) (m:ℤ)
  linear_combination -H

noncomputable def nonzeroAbs (z : ℤ) : ℕ := if z=0 then 1 else z.natAbs

theorem nonzeroAbs_pos (z : ℤ) : 0<nonzeroAbs z := by
  by_cases h : z=0 <;> simp [nonzeroAbs,h,Int.natAbs_pos]

theorem dvd_nonzeroAbs (z : ℤ) (hz : z≠0) : z∣(nonzeroAbs z:ℤ) := by
  rw [nonzeroAbs,ite_eq_right hz]
  exact Int.dvd_natAbs_self

noncomputable def pieceDenom {σ : Type*} (p : AffinePolyPiece (Option σ)) : ℕ :=
  ∏ g∈p.guards,nonzeroAbs (g.slope none)

theorem pieceDenom_pos {σ : Type*} (p : AffinePolyPiece (Option σ)) :
    0<pieceDenom p := Finset.prod_pos (fun _ _ => nonzeroAbs_pos _)

theorem guard_dvd_pieceDenom {σ : Type*} (p : AffinePolyPiece (Option σ))
    (g : IntAffine (Option σ)) (hg : g∈p.guards) (h : g.slope none≠0) :
    g.slope none∣(pieceDenom p:ℤ) := by
  exact (dvd_nonzeroAbs _ h).trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hg))

theorem ray_work_modulus {σ ι : Type*} [Fintype ι]
    (P : ι→List (AffinePolyPiece (Option σ))) :
    ∃ D : ℕ, 0<D ∧ ∀ i p, p∈P i → ∀ g∈p.guards,g.slope none≠0 → g.slope none∣(D:ℤ) := by
  classical
  let d : ι→ℕ := fun i => ∏ p∈(P i).toFinset,pieceDenom p
  let D := ∏ i,d i
  have pos : 0<D := Finset.prod_pos (fun i _ => Finset.prod_pos (fun p _ => pieceDenom_pos p))
  refine ⟨D,pos,fun i p hp g hg h => (guard_dvd_pieceDenom p g hg h).trans ?_⟩
  apply Int.natCast_dvd_natCast.mpr
  exact (Finset.dvd_prod_of_mem _ (List.mem_toFinset.mpr hp)).trans
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

#print axioms residue_phase_address
#print axioms ray_work_modulus
end KiwiLean.P3a
