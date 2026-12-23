import KiwiLean.R404.Dec23PeriodicProtectedLayout
/-! Place the physical pivotal and tag boxes from just the distances.
No independent arm slot is counted twice; near a marked point both
its one-arm and the four-arm are tested at one quarter of their separation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

namespace TaggedLayout
variable {ι:Type*} [Fintype ι] {N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)

def price {ι:Type*} (N:ℕ)(u:ι→Site)(p:Icc (0:ℝ) 1)(x:Site):ℝ:=(quotientBits (Torus (2*N+1)) p).real (togetherFlag (modProjection (2*N+1)) u (modProjection (2*N+1) x))
include G

theorem far_site (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j)
    (far:∀j,4*s<latticeDist x (u j)):
    price N u p x ≤ (siteLaw p).real {w|FourBox w x s}*∏j,(siteLaw p).real (fullPlaneArm (u j) s):=by
  have sp:=G.scale
  apply G.sum_of_tags x hx p Finset.univ (fun _=>s) v (fun j _=>foreign j) (fun _ _=>le_rfl) (fun _ _=>by omega) sp (by omega)
  · intro j;have :=far j;omega
  · intro j _hj;have :=far j;omega

omit [Fintype ι] in
theorem near_other {x:Site}{a j:ι}(near:latticeDist x (u a)≤4*s)(ne:a≠j): 20*s<latticeDist x (u j):=by
  have d:=G.apart ne
  have b:=latticeDist_triangle (u a) x (u j)
  rw [latticeDist_comm (u a) x] at b
  omega

theorem close_site (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j)
    (a:ι){d:ℕ}(dist:latticeDist x (u a)=d)(near:d≤4*s)(pos:8≤d):
    price N u p x ≤ (siteLaw p).real {w|FourBox w x (d/4)}*
       ∏j,(siteLaw p).real (fullPlaneArm (u j) (if j=a then d/4 else s)):=by
  have sp:=G.scale
  apply G.sum_of_tags x hx p Finset.univ (fun j=>if j=a then d/4 else s) v (fun j _=>foreign j)
    (fun j _=>by split <;> omega) (fun j _=>by split <;> omega) (by omega) (by omega)
  · intro j
    by_cases h:j=a
    · subst j;omega
    · have h':=G.near_other (x:=x) (a:=a) (j:=j) (dist.trans_le near) (Ne.symm h);omega
  · intro j _hj
    by_cases h:j=a
    · subst j;simp only [↓reduceIte];omega
    · simp only [h,↓reduceIte];have h':=G.near_other (x:=x) (a:=a) (j:=j) (dist.trans_le near) (Ne.symm h);omega

theorem microscopic_site (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j)
    (a:ι)(near:latticeDist x (u a)≤4*s):
    price N u p x ≤ ∏j∈Finset.univ.erase a,(siteLaw p).real (fullPlaneArm (u j) s):=by
  let I:Finset ι:=Finset.univ.erase a
  let π:=modProjection (2*N+1)
  have ss:=G.scale
  have central:masks (fun j=>boxAround (u j) s) I⊆boxAround c (N/2):=by
    intro z h
    obtain ⟨j,h⟩:=mem_iUnion.mp h
    obtain ⟨_hj,hz⟩:=mem_iUnion.mp h
    exact G.tag_patch le_rfl hz
  have pay:=tagged_site_price π u (π x) p I (fun _=>s) v (U:=(∅:Set Site)) (L:=Set.univ)
    (fun _ _=>Set.mem_univ _) Set.finite_empty (fun _ _ _=>Iff.rfl)
    (fun j _hj=>G.far_tag_fibre (foreign j) le_rfl) (by
       intro j hj y hy eq
       have inj:=G.big_chart x hx
       have x0:x∈boxAround x (4*s+1):=by simp [boxAround,latticeDist_self]
       have yx:y=x:=inj (Or.inr (G.tag_patch le_rfl hy)) (Or.inl x0) eq
       have hj':j≠a:=(Finset.mem_erase.mp hj).1
       have h:=G.near_other near (Ne.symm hj')
       rw [latticeDist_comm x (u j)] at h
       change latticeDist (u j) y≤s at hy
       subst y;omega)
    (fun _ _=>by omega) (fun i _ j _ ne=>G.disjoint_tags ne le_rfl le_rfl) (by simp) (by
      rw [empty_union];exact (injective_on_ball c (by omega:2*(N/2)<2*N+1)).mono central)
  simpa only [price,I,π,probReal_univ,one_mul] using pay

#print axioms far_site
#print axioms close_site
#print axioms microscopic_site
end TaggedLayout
end KiwiLean.R404.Triangular.PeriodicPlateau