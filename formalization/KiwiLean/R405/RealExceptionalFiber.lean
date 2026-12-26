import KiwiLean.R405.GenuineExceptionalPoints

/-! # Elimination of the real exceptional case of the normalized semiconjugacy
Only the *one-step* local degree product is needed. There is no assumption
that a full-degree return has already been found or that its fiber is real. -/
namespace KiwiLean.R405
open Function Set
noncomputable section
variable {X:Type*} {g f h:X→X}

theorem exceptional_under_involution (J:X→X) (inv:Involutive J) (com:Function.Commute g J)
    {x:X} (e:x∈exceptionalSet g) : J x∈exceptionalSet g := by
  apply ((show (fullBack g x).Finite from e).image J).subset
  rintro z ⟨n,ev⟩
  refine ⟨J z,⟨n,?_⟩,inv z⟩
  rw [com.iterate_left n z,ev,inv]

/-- At most two exceptional points and a real one; reality acts trivially on
the *entire* exceptional locus, not just on the chosen real point. -/
theorem one_real_implies_all_exceptional_real (G:SphereBranchData g) (J:X→X)
    (inv:Involutive J) (com:Function.Commute g J) {a:X} (hA:a∈exceptionalSet g) (fixed:J a=a) :
    ∀z∈exceptionalSet g,J z=z := by
  classical
  intro z hz
  by_contra nf
  have za:z≠a:=by rintro rfl;exact nf fixed
  have ja:J z≠a:=by intro he;exact za (inv.injective (he.trans fixed.symm))
  let T:Set X:={a,z,J z}
  have sub:T⊆exceptionalSet g:=by
    intro w hw
    rcases hw with rfl|rfl|hw
    · exact hA
    · exact hz
    · exact (Set.mem_singleton_iff.mp hw) ▸ exceptional_under_involution J inv com hz
  have card:T.ncard=3:=Set.ncard_eq_three.mpr ⟨a,z,J z,Ne.symm za,Ne.symm ja,Ne.symm nf,rfl⟩
  have ub:=Set.ncard_le_ncard sub (exceptional_finite G)
  rw [card] at ub
  have :=(genuine_exceptional_classification G).1
  omega

/-- Once every exceptional point is on the physical oval, the actual
unramified/injective projection and one-step semiconjugacy force a fiber
of the projection simultaneously to have weight one and degree at least two. -/
theorem eliminate_real_exception_by_semiconjugacy (G:SphereBranchData g)
    (F:SphereBranchData f) (H:SphereBranchData h) (sameDegree:F.degree=G.degree)
    (semi:Semiconj h g f) (localProduct:∀x,G.e x*H.e (g x)=H.e x*F.e (h x))
    (oval:Set X) (injective:InjOn h oval) (unram:∀x∈oval,H.e x=1)
    (allReal:exceptionalSet g⊆oval) : exceptionalSet g=∅ := by
  classical
  obtain ⟨_,full,fw,onto⟩:=genuine_exceptional_classification G
  let E:=exceptionalSet g
  have isfull (x:X) (hx:x∈E):F.e (h x)=F.degree:=by
    have e:=localProduct x
    simpa [full x hx,unram x (allReal hx),unram _ (allReal (fw x hx)),sameDegree] using e.symm
  have hback (y:X) (hy:f y∈h '' E):y∈h '' E:=by
    obtain ⟨w,hw,eq⟩:=hy
    obtain ⟨t,ht,et⟩:=onto w hw
    have fe:f y=f (h t):=eq.symm.trans ((congrArg h et.symm).trans (semi t))
    exact ⟨t,ht,(maximal_local_fiber F (h t) (isfull t ht) fe).symm⟩
  let T:Finset X:=((exceptional_finite G).toFinset.image h).biUnion H.fiber
  have memT (x:X):x∈T ↔ h x∈h '' E := by
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩:=Finset.mem_biUnion.mp hx
      obtain ⟨w,hw,ew⟩:=Finset.mem_image.mp hy
      exact ⟨w,(exceptional_finite G).mem_toFinset.mp hw,ew.trans ((H.mem_fiber x y).mp hyx).symm⟩
    · rintro ⟨w,hw,eq⟩
      exact Finset.mem_biUnion.mpr ⟨h x,Finset.mem_image.mpr ⟨w,(exceptional_finite G).mem_toFinset.mpr hw,eq⟩,
        (H.mem_fiber x _).mpr rfl⟩
  have tc (x:X) (ht:g x∈T):x∈T:=(memT _).mpr (hback _ ((semi x) ▸ (memT _).mp ht))
  have inE (x:X) (hx:x∈T):x∈E:=exceptional_of_finite_backward_set (T:Set X) T.finite_toSet tc hx
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have wish:H.fiber (h a)={a}:=by
    ext x;rw [H.mem_fiber,Finset.mem_singleton]
    refine ⟨fun eq=>?_,fun eq=>congrArg h eq⟩
    have hT:x∈T:=(memT _).mpr ⟨a,ha,eq.symm⟩
    exact injective (allReal (inE _ hT)) (allReal ha) eq
  have degr:=H.fiber_degree (h a)
  rw [wish,Finset.sum_singleton,unram _ (allReal ha)] at degr
  have :=H.degree_ge
  omega

/-- Literal finite backwards orbits are excluded, not just periodic critical
ones. This form is directly suited to maximal compatible-weight construction. -/
theorem full_back_infinite_unless_nonreal_pair (G:SphereBranchData g)
    (F:SphereBranchData f) (H:SphereBranchData h) (sameDegree:F.degree=G.degree)
    (semi:Semiconj h g f) (localProduct:∀x,G.e x*H.e (g x)=H.e x*F.e (h x))
    (J:X→X) (_inv:Involutive J) (_com:Function.Commute g J)
    (injective:InjOn h {x|J x=x}) (unram:∀x,J x=x→H.e x=1)
    (pairImpossible:∀z,J z≠z→z∈exceptionalSet g→False) : ∀z,(fullBack g z).Infinite := by
  have allFix:exceptionalSet g⊆{x|J x=x}:=by
    intro x hx
    by_contra ne
    exact pairImpossible x ne hx
  have empty:=eliminate_real_exception_by_semiconjugacy G F H sameDegree semi localProduct
    {x|J x=x} injective unram allFix
  intro z hf
  have hz:z∈exceptionalSet g:=hf
  rw [empty] at hz
  exact hz

#print axioms one_real_implies_all_exceptional_real
#print axioms eliminate_real_exception_by_semiconjugacy
#print axioms full_back_infinite_unless_nonreal_pair
end
end KiwiLean.R405
