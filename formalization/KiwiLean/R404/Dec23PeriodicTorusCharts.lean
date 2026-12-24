import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Data.ZMod.Basic
/-! Honest finite periodic triangular lattice. Every translated odd
fundamental square projects bijectively and all nearby disjoint patches
inject jointly without a boundary-wall loss. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set
open scoped Classical

abbrev Torus (n:ℕ):=ZMod n × ZMod n

def modProjection (n:ℕ):Site→+Torus n where
  toFun x:=(x.1,x.2)
  map_zero':=by simp
  map_add' x y:=by ext <;> simp

theorem eq_of_close_fibres {n:ℕ}{x y:Site}(equal:modProjection n x=modProjection n y) (close:latticeDist x y<n):x=y:=by
  change max (y.1-x.1).natAbs (y.2-x.2).natAbs<n at close
  have one (a b:ℤ)(h:(a:ZMod n)=(b:ZMod n)) (c:(b-a).natAbs<n):a=b:=by
    have d:((n:ℕ):ℤ)∣b-a:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    have z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (show (b-a).natAbs<(n:ℤ).natAbs by simpa only [Int.natAbs_natCast] using c)
    omega
  exact Prod.ext (one _ _ (congrArg Prod.fst equal) (lt_of_le_of_lt (le_max_left _ _) close))
    (one _ _ (congrArg Prod.snd equal) (lt_of_le_of_lt (le_max_right _ _) close))

theorem injective_on_ball {n R:ℕ}(c:Site) (width:2*R<n):Set.InjOn (modProjection n) (boxAround c R):=by
  intro x hx y hy eq
  apply eq_of_close_fibres eq
  have a:=latticeDist_triangle x c y
  rw [latticeDist_comm x c] at a
  exact lt_of_le_of_lt (a.trans (by change latticeDist c x≤R at hx;change latticeDist c y≤R at hy;omega)) width

theorem injective_on_two_charts {n R S:ℕ}(c d:Site) (rc:2*R<n) (sc:2*S<n) (cross:R+latticeDist c d+S<n):
    Set.InjOn (modProjection n) (boxAround c R∪boxAround d S):=by
  have far(x y:Site) (hx:x∈boxAround c R) (hy:y∈boxAround d S):latticeDist x y<n:=by
    have t:=latticeDist_triangle x c y
    have v:=latticeDist_triangle c d y
    rw [latticeDist_comm x c] at t
    change latticeDist c x≤R at hx;change latticeDist d y≤S at hy
    omega
  intro x hx y hy eq
  rcases hx with cx|dx
  · rcases hy with cy|dy
    · exact injective_on_ball c rc cx cy eq
    · exact eq_of_close_fibres eq (far x y cx dy)
  · rcases hy with cy|dy
    · exact (eq_of_close_fibres eq.symm (far y x cy dx)).symm
    · exact injective_on_ball d sc dx dy eq

def centeredCoordinate (N:ℕ)(v:ZMod (2*N+1)):ℤ:=((v+N).val:ℤ)-(N:ℤ)

theorem centered_bounds (N:ℕ)(v:ZMod (2*N+1)):(-(N:ℤ))≤centeredCoordinate N v ∧ centeredCoordinate N v≤N:=by
  have b:=ZMod.val_lt (v+(N:ZMod (2*N+1)))
  unfold centeredCoordinate
  omega

theorem centered_projects (N:ℕ)(v:ZMod (2*N+1)):(centeredCoordinate N v:ZMod (2*N+1))=v:=by
  rw [centeredCoordinate,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,add_sub_cancel_right]

theorem fundamental_bijective (N:ℕ)(c:Site):
    Function.Bijective (fun x:boxAround c N=>modProjection (2*N+1) x.val):=by
  let π:=modProjection (2*N+1)
  constructor
  · intro x y h
    exact Subtype.ext (injective_on_ball c (by omega:2*N<2*N+1) x.property y.property h)
  · intro q
    let v:=q-π c
    let a:Site:=(centeredCoordinate N v.1,centeredCoordinate N v.2)
    have h:π a=v:=Prod.ext (centered_projects N v.1) (centered_projects N v.2)
    have fits:c+a∈boxAround c N:=by
      rw [boxAround_eq_prod]
      obtain ⟨hl,hu⟩:=centered_bounds N v.1
      obtain ⟨jl,ju⟩:=centered_bounds N v.2
      change ((c.1-(N:ℤ)≤c.1+centeredCoordinate N v.1 ∧ c.1+centeredCoordinate N v.1≤c.1+N) ∧
        (c.2-(N:ℤ)≤c.2+centeredCoordinate N v.2 ∧ c.2+centeredCoordinate N v.2≤c.2+N))
      omega
    refine ⟨⟨c+a,fits⟩,?_⟩
    change π (c+a)=q
    rw [map_add,h];dsimp only [v];abel

def fundamentalEquiv (N:ℕ)(c:Site):boxAround c N ≃ Torus (2*N+1):=Equiv.ofBijective _ (fundamental_bijective N c)

#print axioms injective_on_two_charts
#print axioms fundamental_bijective
end KiwiLean.R404.Triangular.PeriodicPlateau