import KiwiLean.R404.Dec24ShapeLastExit
import KiwiLean.R404.Dec24PatchGridCore
/-! Map an actual triangular path to integer cells. The last-exit centers,
their witnesses in the original root cluster, geometric sizes and the
finite 203² possible steps all use the same half-open H-grid. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function
open scoped Classical
private theorem div_adj (x y:ℤ){H:ℕ}(hp:0<H)(a:(x-y).natAbs≤1):
    (x/(H:ℤ)-y/(H:ℤ)).natAbs≤1:=by
  have P:(0:ℤ)<H:=by exact_mod_cast hp
  have up (u v:ℤ) (h:u≤v+1):u/(H:ℤ)≤v/(H:ℤ)+1:=by
    obtain hh:=Int.ediv_le_ediv P (show u≤v+1*(H:ℤ) by omega)
    rw [Int.add_mul_ediv_right _ _ P.ne'] at hh
    exact hh
  have l:=up x y (by omega)
  have r:=up y x (by omega)
  omega
theorem latticeDist_patchIndex_step {H:ℕ}(hp:0<H){x y:Site}(h:adjacent x y):
    latticeDist (patchIndex H x) (patchIndex H y)≤1:=by
  have R:=adjacent_latticeDist_le_one h
  change max (y.1-x.1).natAbs (y.2-x.2).natAbs≤1 at R
  exact max_le (div_adj _ _ hp (max_le_iff.mp R).1) (div_adj _ _ hp (max_le_iff.mp R).2)
structure CoarsePrefix (m:ℕ) where
  center:Fin (m+1)→Site
  start:center 0=0
  step:∀i:Fin m,latticeDist (center i.castSucc) (center i.succ)≤101
  sep:∀i j:Fin (m+1),i<j→100<latticeDist (center i) (center j)
def coarseStep (t:ℕ):Type := ↥(boxAround (0:Site) t)
instance coarseStep_finite (t:ℕ):Fintype (coarseStep t):=(finite_boxAround 0 t).fintype
def increments {m:ℕ}(P:CoarsePrefix m)(i:Fin m):coarseStep 101:=
  ⟨P.center i.succ-P.center i.castSucc,by
    change siteRadius ((P.center i.succ-P.center i.castSucc)-0)≤101
    rw [sub_zero];exact P.step i⟩
theorem increments_injective {m:ℕ}:Injective (@increments m):=by
  intro P Q e
  have same (i:Fin (m+1)):P.center i=Q.center i:=by
    induction i using Fin.induction with
    | zero => rw [P.start,Q.start]
    | succ i ih =>
      have d:=congrArg Subtype.val (congrFun e i)
      change P.center i.succ-P.center i.castSucc=Q.center i.succ-Q.center i.castSucc at d
      rw [ih] at d
      exact sub_left_inj.mp d
  cases P;cases Q;congr;funext i;exact same i
instance prefix_fintype (m:ℕ):Fintype (CoarsePrefix m):=Fintype.ofInjective _ increments_injective
theorem prefix_count (m:ℕ):Fintype.card (CoarsePrefix m)≤41209^m:=by
  have C:=Fintype.card_le_of_injective (@increments m) increments_injective
  have size:Fintype.card (coarseStep 101)=41209:=by
    rw [show Fintype.card (coarseStep 101)=(boxAround (0:Site) 101).ncard from Set.fintypeCard_eq_ncard _,ncard_boxAround]
    norm_num
  simpa only [Fintype.card_fun,Fintype.card_fin,size] using C
theorem centers_from_open_path {H m:ℕ}(hp:0<H){x:Site}{ω:Config} (far:H*(101*(m+1)+2)≤siteRadius x)
    (link:x∈originCluster ω):
    ∃P:CoarsePrefix m, (∀i,∃v∈originCluster ω,v∈boxAround (patchCenter H (P.center i)) H) ∧
      ∀i,latticeDist 0 (P.center i)≤101*i.val:=by
  obtain ⟨N,t,op⟩:=link
  let v (j:ℕ):=t.val ⟨min j N,by omega⟩
  let q (j:ℕ):=patchIndex H (v j)
  have vi (i:Fin (N+1)):v i.val=t.val i:=by
    exact congrArg t.val (Fin.ext (Nat.min_eq_left (by omega)))
  have v0:v 0=0:=(vi 0).trans t.property.1
  have vN:v N=x:=(vi (Fin.last N)).trans t.property.2.1
  have q0:q 0=0:=by simp [q,v0,patchIndex]
  have edges (j:ℕ)(hj:j<N):latticeDist (q j) (q (j+1))≤1:=by
    apply latticeDist_patchIndex_step hp
    let i:Fin N:=⟨j,hj⟩
    rw [show v j=t.val i.castSucc from vi i.castSucc,show v (j+1)=t.val i.succ from vi i.succ]
    exact t.property.2.2 i
  have close:=mem_box_patchCenter hp x
  have tr:=latticeDist_triangle 0 (patchCenter H (patchIndex H x)) x
  have cx:latticeDist 0 (patchCenter H (patchIndex H x))=H*latticeDist 0 (patchIndex H x):=by
    have zz:patchCenter H (0:Site)=0:=by ext <;> simp [patchCenter]
    simpa only [zz] using latticeDist_patchCenter H 0 (patchIndex H x)
  have fdist:(101:ℕ)*m<latticeDist (q 0) (q N):=by
    rw [q0,show q N=patchIndex H x from congrArg (patchIndex H) vN]
    rw [cx] at tr
    change siteRadius (x-0)≤_ at tr
    rw [sub_zero] at tr
    change latticeDist _ x≤H at close
    by_contra! h
    have le:=Nat.mul_le_mul_left H h
    nlinarith
  obtain ⟨f,hzero,range,move,sep⟩:=separated_skeleton q N 100 m edges fdist
  let P:CoarsePrefix m:=⟨fun i=>q (f i.val),by simpa only [Fin.val_zero,hzero] using q0,
    fun i=>(move i.val i.isLt).2,fun i j ij=>sep _ _ ij (by omega)⟩
  have vertex (i:Fin (m+1)): v (f i.val)∈originCluster ω:=by
    let j:Fin (N+1):=⟨min (f i.val) N,by omega⟩
    have W (u:Fin (N+1)):Walk (openSites ω) (t.val 0) (t.val u):=
      Fin.induction (Walk.refl (op 0)) (fun k ih=>ih.tail (t.property.2.2 k) (op k.succ)) u
    exact mem_originCluster_iff_walk.mpr (t.property.1▸W j)
  refine ⟨P,fun i=>⟨_,vertex i,mem_box_patchCenter hp _⟩,?_⟩
  intro i
  simpa only [q0] using (range i.val (by omega)).2
#print axioms prefix_count
#print axioms centers_from_open_path
end KiwiLean.R404.Triangular.Shape
