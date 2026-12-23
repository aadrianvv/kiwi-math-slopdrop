import KiwiLean.R404.Dec23BoardArmMenger
/-! An actual positive directed pivot of the unordered 2+2 four-arm
event necessarily witnesses ordinary connectivity pivotality after removal
of AT MOST ONE other occupied vertex (the same held vertex in both colors
of the pivotal site). This includes adjacent equal-color arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal
open scoped Classical

private def pick {κ ι:Type*}{color:κ→Set Site}{c:Site}{r t:ℕ}
    (W:ColorArmBundle κ color c r t)(f:ι→κ)(inj:Injective f):
    ColorArmBundle ι (fun i=>color (f i)) c r t:=
  ⟨W.region ∘ f,W.source ∘ f,W.target ∘ f,fun _ _ ne=>W.disjoint (fun e=>ne (inj e)),
      fun i=>W.colored (f i),fun i=>W.starts (f i),fun i=>W.ends (f i),fun i=>W.walk (f i)⟩

private def widen {k r t:ℕ}{c:Site}{U V:Set Site}(uv:U⊆V)
    (W:ColorArmBundle (Fin k) (fun _=>U) c r t):ColorArmBundle (Fin k) (fun _=>V) c r t:=
  {W with colored:=fun i _ hx=>⟨uv (W.colored i hx).1,(W.colored i hx).2⟩}

theorem four_iff_two_pairs {w:Config}{c:Site}{t:ℕ}:FourBox w c t ↔
    Nonempty (ColorArmBundle (Fin 2) (fun _=>openSites w) c 1 t) ∧
    Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false}) c 1 t):=by
  constructor
  · rintro ⟨W⟩;exact ⟨⟨pick W Sum.inl Sum.inl_injective⟩,⟨pick W Sum.inr Sum.inr_injective⟩⟩
  · rintro ⟨⟨O⟩,⟨C⟩⟩
    exact join_closed O ⟨C.region 0,C.region 1,C.source 0,C.source 1,C.target 0,C.target 1,
      C.disjoint (by decide:(0:Fin 2)≠1),C.colored 0,C.colored 1,C.starts 0,C.starts 1,C.ends 0,C.ends 1,C.walk 0,C.walk 1⟩

theorem positive_pivot_one_defect {w:Config}{c:Site}{t:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t):
    let U:=usable c t (openSites (update w x.val false))
    ∃Z:Finset (Board c t),Z.card≤1 ∧ (Z:Set (Board c t))⊆U ∧
       avoidTrack edges (inner c 1 t) (outer c t) (insert x U) Z ∧
       ¬avoidTrack edges (inner c 1 t) (outer c t) U Z:=by
  let _:Fintype (Board c t):=(finite_boxAround c t).fintype
  let U:=usable c t (openSites (update w x.val false))
  obtain ⟨⟨O⟩,⟨C⟩⟩:=four_iff_two_pairs.mp yes
  have monotone:{z:Site|update w x.val true z=false}⊆{z:Site|update w x.val false z=false}:=by
    intro z hz
    by_cases q:z=x.val
    · subst z;simp at hz
    · simpa only [Set.mem_ofPred_eq,Function.update_of_ne q] using hz
  have noPair:¬routes 2 c 1 t (openSites (update w x.val false)):=by
    intro existsPair
    exact no (four_iff_two_pairs.mpr ⟨bundle_of_routes existsPair,⟨widen monotone C⟩⟩)
  have update_eq:usable c t (openSites (update w x.val true))=insert x U:=by
    ext z
    by_cases q:z=x
    · subst z;simp [usable,openSites]
    · have diff:z.val≠x.val:=fun e=>q (Subtype.ext e)
      simp [usable,U,openSites,q,Function.update_of_ne diff]
  have truePair:=routes_of_bundle O
  unfold routes at truePair noPair
  rw [update_eq] at truePair
  obtain ⟨Z,small,sub,success,off⟩:=single_site_pivot_after_deleting truePair noPair
  exact ⟨Z,by omega,sub,success,off⟩

#print axioms four_iff_two_pairs
#print axioms positive_pivot_one_defect
end KiwiLean.R404.Triangular.ArmMenger