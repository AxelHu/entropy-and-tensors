import OscillatingBox.Geometry

/-! A compact fixed set from the orbit of a fixed point, and its projection. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E : Type*} [MetricSpace E]

structure Fixed (f : Letter → E → E) (K : Set E) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  inv : K = ⋃ i, f i '' K

lemma Fixed.step {f : Letter → E → E} {K : Set E} (h : Fixed f K)
    (i : Letter) {x : E} (hx : x ∈ K) : f i x ∈ K :=
  h.inv.symm ▸ (Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hx⟩ : f i x ∈ ⋃ i,f i '' K)

lemma Fixed.peel {f : Letter → E → E} {K : Set E} (h : Fixed f K)
    {x : E} (hx : x ∈ K) : ∃ i y, y ∈ K ∧ f i y = x := by
  rw [h.inv] at hx
  exact Set.mem_iUnion.mp hx

lemma fixed_of_orbit {f : Letter → E → E} {R : Set E} (hR : IsCompact R)
    (c : ∀ i, Continuous (f i)) (h : ∀ i, Set.MapsTo (f i) R R)
    {z : E} (hz : z ∈ R) {d : Letter} (hd : f d z = z) :
    ∃ K, Fixed f K ∧ K ⊆ R ∧ z ∈ K := by
  let S : Set E := Set.range (fun w : List Letter => w.foldr f z)
  have hs : S ⊆ R := by
    rintro _ ⟨w,rfl⟩
    induction w with
    | nil => exact hz
    | cons i w ih => exact h i ih
  have sz : z ∈ S := ⟨[],rfl⟩
  have hs' := closure_minimal hs hR.isClosed
  have hc := hR.of_isClosed_subset isClosed_closure hs'
  have h0 := subset_closure sz
  refine ⟨closure S,⟨⟨z,h0⟩,hc,?_⟩,hs',h0⟩
  refine Set.Subset.antisymm (closure_minimal ?_ (isCompact_iUnion
    (fun i => hc.image (c i))).isClosed) (Set.iUnion_subset ?_)
  · rintro _ ⟨w,rfl⟩
    cases w with
    | nil => exact Set.mem_iUnion.mpr ⟨d,z,h0,hd⟩
    | cons i w => exact Set.mem_iUnion.mpr ⟨i,_,subset_closure (show w.foldr f z ∈ S from
        ⟨w,rfl⟩),rfl⟩
  · intro i
    refine (image_closure_subset_closure_image (s:=S) (c i)).trans (closure_mono ?_)
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨i::w,rfl⟩

lemma fixed_lift {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    ∃ L, Fixed (G t) L ∧ L ⊆ cube ∧ ((0,0),0) ∈ L := by
  have hc : IsCompact cube := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  refine fixed_of_orbit (d:=.inl (false,false)) hc ?_ (fun d _ => G_maps ht d)
    (by norm_num [cube,box]) (by norm_num [G,F,Z,tag,bit])
  intro d
  rw [continuous_iff_continuousAt]
  exact fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε,hε,fun {y} hy => (G_contract t d y x).trans_lt (by linarith)⟩

lemma fixed_plane {t : ℝ} {L : Set Space} (h : Fixed (G t) L) :
    Fixed (F t) (Prod.fst '' L) := by
  refine ⟨h.nonempty.image _,h.compact.image continuous_fst,?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := h.peel hx
    exact Set.mem_iUnion.mpr ⟨i,_,Set.mem_image_of_mem _ hy,rfl⟩
  · refine Set.iUnion_subset fun i => ?_
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,h.step i hx,rfl⟩

lemma plane_box {L : Set Space} (h : L ⊆ cube) : Prod.fst '' L ⊆ box := by
  rintro _ ⟨x,hx,rfl⟩
  exact (h hx).1

end OscillatingBox
