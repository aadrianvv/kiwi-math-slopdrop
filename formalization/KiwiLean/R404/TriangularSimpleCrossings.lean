import KiwiLean.R404.TriangularLowerRepresentative
import KiwiLean.R404.TriangularSingleEdgeContact
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Preorder.Finite

/-! R404: a left-right walk yields a literal simple crosscut with no
intermediate hits of either side. The family of such crosscuts is
finite. A radius arm yields one of these crosscuts in the *origin
cluster*, not just an unrelated crossing in the same rectangle. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def siteInducedGraph (U : Set Site) : SimpleGraph U where
  Adj x y := adjacent x.val y.val
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun _ h => adjacent_ne h rfl⟩

theorem Walk.siteInducedGraph_reachable {U : Set Site} {x y : U} (h : Walk U x.val y.val) :
    (siteInducedGraph U).Reachable x y := by
  obtain ⟨n,u,hu₁,hu₂,he,hu⟩ := h.exists_path
  let v (i : Fin (n+1)) : U := ⟨u i,hu i⟩
  have hw (i : Fin (n+1)) : (siteInducedGraph U).Walk (v 0) (v i) :=
    Fin.induction SimpleGraph.Walk.nil (fun j q => q.concat (he j)) i
  exact ⟨(hw (Fin.last n)).copy (Subtype.ext hu₁) (Subtype.ext hu₂)⟩

theorem finite_attachmentRectangle (s : ℕ) : (attachmentRectangle s).Finite := by
  unfold attachmentRectangle
  exact (finite_Icc _ _).prod (finite_Icc _ _)

namespace RectangleCrossing

variable {s : ℕ}

theorem length_lt_card_rectangle (r : RectangleCrossing s) :
    r.length < (attachmentRectangle s).ncard := by
  let _ := (finite_attachmentRectangle s).fintype
  let f (i : Fin (r.length+2)) : attachmentRectangle s := ⟨r.path i,r.inside i⟩
  have h := Fintype.card_le_of_injective f (fun a b he => r.simple (congrArg Subtype.val he))
  rw [Fintype.card_fin,Set.fintypeCard_eq_ncard] at h
  omega

def finiteCode (r : RectangleCrossing s) :
    (n : Fin ((attachmentRectangle s).ncard+1)) × (Fin (n.val+2) → attachmentRectangle s) :=
  ⟨⟨r.length,r.length_lt_card_rectangle.trans (Nat.lt_succ_self _)⟩,fun i => ⟨r.path i,r.inside i⟩⟩

theorem finiteCode_injective : Injective (finiteCode (s := s)) := by
  intro r v he
  have hn := congrArg (fun z => z.1.val) he
  obtain ⟨n,u,hu₁,hu₂,hu₃,hu₄,hu₅,hu₆⟩ := r
  obtain ⟨m,w,hw₁,hw₂,hw₃,hw₄,hw₅,hw₆⟩ := v
  change n = m at hn
  subst m
  have hh : (fun i : Fin (n+2) => (⟨u i,_⟩ : attachmentRectangle s)) =
      (fun i : Fin (n+2) => (⟨w i,_⟩ : attachmentRectangle s)) :=
    eq_of_heq ((Sigma.ext_iff.mp he).2)
  have heq : u = w := funext fun i => congrArg Subtype.val (congrFun hh i)
  subst w
  rfl

instance : Finite (RectangleCrossing s) := by
  let _ : Finite (attachmentRectangle s) := (finite_attachmentRectangle s).to_subtype
  exact Finite.of_injective finiteCode finiteCode_injective

instance : Fintype (RectangleCrossing s) := Fintype.ofFinite _

/-- Minimize the graph walk length among all left-to-right walks in
the allowed region. Loop erasure and trimming would each contradict
minimality if the result were not a simple crosscut. -/
theorem exists_vertices_subset_of_walk {U : Set Site} (hU : U ⊆ attachmentRectangle s)
    (hs : 0 < s) {x y : Site} (hL : x.1 = (s : ℤ)) (hR : y.1 = 2*(s : ℤ)) (hw : Walk U x y) :
    ∃ r : RectangleCrossing s, r.vertices ⊆ U := by
  let G := siteInducedGraph U
  let P (n : ℕ) : Prop :=
    ∃ a b : U, a.val.1 = (s : ℤ) ∧ b.val.1 = 2*(s : ℤ) ∧ ∃ q : G.Walk a b, q.length = n
  let x' : U := ⟨x,hw.1⟩
  let y' : U := ⟨y,hw.target_mem⟩
  obtain ⟨q⟩ := Walk.siteInducedGraph_reachable (x := x') (y := y') hw
  have hP : ∃ n, P n := ⟨q.length,x',y',hL,hR,q,rfl⟩
  obtain ⟨a,b,ha,hb,p,hp⟩ := Nat.find_spec hP
  have hmin {u v : U} (hu : u.val.1 = (s : ℤ)) (hv : v.val.1 = 2*(s : ℤ)) (w : G.Walk u v) :
      p.length ≤ w.length := hp.symm ▸ Nat.find_min' hP ⟨u,v,hu,hv,w,rfl⟩
  have hsimple : p.IsPath :=
    ((SimpleGraph.Walk.length_le_bypass_length_iff p).mp (hmin ha hb p.bypass)) ▸
      p.bypass_isPath
  have hpos : 0 < p.length := by
    by_contra! h
    have hh : p.length = 0 := by omega
    have hAB : a = b := by simpa [hh] using p.getVert_length
    have he := congrArg (fun x : U => x.val.1) hAB
    rw [ha,hb] at he
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
  let u (i : Fin (l+2)) := (p.getVert i.val).val
  have hSide (j : ℕ) (hj : j ≤ p.length)
      (h : (p.getVert j).val.1 = (s : ℤ) ∨ (p.getVert j).val.1 = 2*(s : ℤ)) :
      j = 0 ∨ j = p.length := by
    rcases h with h | h
    · have h' := hmin h hb (p.drop j)
      rw [SimpleGraph.Walk.drop_length] at h'
      exact Or.inl (by omega)
    · have h' := hmin ha h (p.take j)
      rw [SimpleGraph.Walk.take_length] at h'
      exact Or.inr (by omega)
  refine ⟨⟨l,u,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j hij
    have hi : i.val ≤ p.length := by have hi := i.isLt; omega
    have hj : j.val ≤ p.length := by have hj := j.isLt; omega
    have he : p.getVert (i : ℕ) = p.getVert (j : ℕ) := Subtype.ext hij
    rw [p.getVert_eq_support_getElem hi,p.getVert_eq_support_getElem hj] at he
    exact Fin.ext ((hsimple.support_nodup.getElem_inj_iff).mp he)
  · simpa only [u,Fin.val_zero,SimpleGraph.Walk.getVert_zero] using ha
  · simpa only [u,Fin.val_last,← hl,SimpleGraph.Walk.getVert_length] using hb
  · intro i
    exact hU (p.getVert i.val).property
  · intro i h
    have hi : i.val ≤ p.length := by have hi := i.isLt; omega
    rcases hSide i.val hi h with hh | hh
    · exact Or.inl (Fin.ext hh)
    · exact Or.inr (Fin.ext (hh.trans hl))
  · intro i
    exact p.adj_getVert_succ (by have hi := i.isLt; omega)
  · rintro z ⟨i,rfl⟩
    exact (p.getVert i.val).property

end RectangleCrossing

def clusterColors (ω : Config) : Config := fun x => decide (x ∈ originCluster ω)

theorem openSites_clusterColors (ω : Config) : openSites (clusterColors ω) = originCluster ω := by
  ext x
  simp [openSites,clusterColors]

theorem originCluster_clusterColors (ω : Config) : originCluster (clusterColors ω) = originCluster ω := by
  ext x
  rw [mem_originCluster_iff_walk,openSites_clusterColors]
  constructor
  · exact Walk.target_mem
  · intro hx
    have hw := (mem_originCluster_iff_walk.mp hx).restrict_of_component
      (V := originCluster ω) (fun _ hz => mem_originCluster_iff_walk.mpr hz)
    exact hw.mono inter_subset_right

theorem clusterRadius_clusterColors (ω : Config) : clusterRadius (clusterColors ω) = clusterRadius ω := by
  unfold clusterRadius
  rw [originCluster_clusterColors]

/-- The selected orientation and entire simple rectangle crosscut
come from the very same origin cluster that reaches radius 4s. -/
theorem radius_arm_contains_rectangleCrossing {s : ℕ} (hs : 0 < s) {ω : Config}
    (h : (4*s : ℕ) ≤ clusterRadius ω) :
    ∃ (swap negate : Bool) (r : RectangleCrossing s),
      ∀ x ∈ r.vertices, orientSite swap negate x ∈ originCluster ω := by
  have hc : (4*s : ℕ) ≤ clusterRadius (clusterColors ω) := clusterRadius_clusterColors ω ▸ h
  obtain ⟨swap,negate,a,b,ha,hb,hw⟩ := radius_arm_crosses_attachmentRectangle hs hc
  obtain ⟨r,hr⟩ := RectangleCrossing.exists_vertices_subset_of_walk inter_subset_right hs ha hb hw
  refine ⟨swap,negate,r,fun x hx => ?_⟩
  have h' : orientSite swap negate x ∈ openSites (clusterColors ω) := (hr hx).1
  rwa [openSites_clusterColors] at h'

#print axioms RectangleCrossing.exists_vertices_subset_of_walk
#print axioms radius_arm_contains_rectangleCrossing

end KiwiLean.R404.Triangular
