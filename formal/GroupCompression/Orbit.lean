import GroupCompression.Characteristic

/-! A normalization trick for the nonmodular lattice of arbitrary subgroups. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]

def pushSub (A : Subgroup G) (g : MulAut G) := A.map g.toMonoidHom

lemma pushSub_inf (A B : Subgroup G) (g : MulAut G) :
    pushSub (A ⊓ B) g = pushSub A g ⊓ pushSub B g :=
  Subgroup.map_inf A B g.toMonoidHom g.injective

lemma pushSub_mul (A : Subgroup G) (g h : MulAut G) :
    pushSub A (g*h) = pushSub (pushSub A h) g := (A.map_map g.toMonoidHom h.toMonoidHom).symm

lemma pushSub_len (A : Subgroup G) (g : MulAut G) :
    len (pushSub A g) = len A := len_map A (show Function.Injective g.toMonoidHom from g.injective)

variable [Finite G]
def profit (d : ℝ) (D A : Subgroup G) :=
  d * avg (fun i : MulAut G => len (A ⊓ pushSub D i : Subgroup G)) - (d-1) * len A

lemma profit_pushSub (d : ℝ) (D A : Subgroup G) (g : MulAut G) :
    profit d D (pushSub A g) = profit d D A := by
  have e := avg_equiv (Equiv.mulLeft g)
    (fun h => len (pushSub A g ⊓ pushSub D h : Subgroup G))
  have hh (x : MulAut G) : (Equiv.mulLeft g) x = g*x := rfl
  simp only [hh,pushSub_mul,← pushSub_inf,pushSub_len] at e
  unfold profit
  rw [pushSub_len,← e]

lemma profit_super {d : ℝ} (hd : 0 ≤ d) (D B A : Subgroup G) (hb : B ≤ normalizer (A : Set G)) :
    profit d D B + profit d D A ≤ profit d D (B ⊔ A) + profit d D (B ⊓ A) := by
  let U := normalizer (A : Set G)
  have ha : A ≤ U := le_normalizer
  haveI : (A.subgroupOf U).Normal := (normal_subgroupOf_iff_le_normalizer ha).mpr le_rfl
  have e := len_modular (B.subgroupOf U) (A.subgroupOf U)
  have e' : B.subgroupOf U ⊓ A.subgroupOf U = (B ⊓ A : Subgroup G).subgroupOf U := rfl
  rw [← subgroupOf_sup hb ha,e',len_within,len_within,len_within,len_within,
    inf_eq_left.mpr (sup_le hb ha),inf_eq_left.mpr (inf_le_left.trans hb),
    inf_eq_left.mpr hb,inf_eq_left.mpr ha] at e
  have hh (i : MulAut G) : len (B ⊓ pushSub D i : Subgroup G) + len (A ⊓ pushSub D i : Subgroup G) ≤
      len ((B ⊔ A) ⊓ pushSub D i : Subgroup G) + len ((B ⊓ A) ⊓ pushSub D i : Subgroup G) := by
    have h := join_bound (inf_le_inf_right (pushSub D i) (show B ≤ B ⊔ A from le_sup_left))
      (inf_le_inf_right (pushSub D i) le_sup_right)
    rw [show B ⊓ pushSub D i ⊓ (A ⊓ pushSub D i) = B ⊓ A ⊓ pushSub D i by
      simp [inf_comm,inf_left_comm]] at h
    exact h
  have h := avg_le hh
  rw [avg_add,avg_add] at h
  unfold profit
  linarith only [mul_le_mul_of_nonneg_left h hd,congrArg (fun x => (d-1)*x) e]

theorem orbit_best [Group.IsNilpotent G] {d : ℝ} (hd : 0 ≤ d) (D : Subgroup G) :
    ∃ A : Subgroup G, A.Characteristic ∧ Best (profit d D) A := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  obtain ⟨T,_,hT⟩ := Finset.exists_max_image Finset.univ (profit d D) Finset.univ_nonempty
  let S := Finset.univ.filter (fun x => profit d D T ≤ profit d D x)
  obtain ⟨A,hA,e⟩ := Finset.exists_min_image S (fun x => len x)
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  have htop := (Finset.mem_filter.mp hA).2
  have he (V : Subgroup G) := (hT V (Finset.mem_univ _)).trans htop
  have low (B : Subgroup G) (hb : B ≤ normalizer (A : Set G)) (hv : profit d D A ≤ profit d D B) : A ≤ B := by
    have hu : profit d D T ≤ profit d D (B ⊓ A) := by linarith [profit_super hd D B A hb,he (B ⊔ A)]
    have hi := e _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
    have heq : B ⊓ A = A := (inf_le_right : B ⊓ A ≤ A).eq_or_lt.resolve_right
      (fun k => hi.not_gt (len_strict k))
    exact inf_eq_right.mp heq
  have fixed (g : MulAut G) (h : pushSub A g ≤ normalizer (A : Set G)) : A = pushSub A g :=
    (low _ h (profit_pushSub d D A g).symm.le).eq_or_lt.resolve_right
      (fun hu => (len_strict hu).ne (pushSub_len A g).symm)
  have nm : normalizer (A : Set G) = ⊤ := by
    apply (normalizerCondition_iff_only_full_group_self_normalizing.mp
      (normalizerCondition_of_isNilpotent (G := G))) (normalizer (A : Set G))
    refine le_antisymm ?_ le_normalizer
    intro g hg
    have h : pushSub A (MulAut.conj g) ≤ normalizer (A : Set G) := by
      rintro _ ⟨x,hx,rfl⟩
      exact (mem_normalizer_iff.mp hg x).mp (le_normalizer hx)
    have hf := fixed (MulAut.conj g) h
    refine mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_,fun hx => ?_⟩
    · exact hf.ge ⟨x,hx,rfl⟩
    · have hy : (MulAut.conj g) x ∈ pushSub A (MulAut.conj g) := hf.le hx
      simpa only [MulEquiv.symm_apply_apply] using mem_map_equiv.mp hy
  have hi (B : Subgroup G) : B ≤ normalizer (A : Set G) := by rw [nm]; exact le_top
  exact ⟨A,characteristic_iff_map_le.mpr fun g => (fixed g (hi _)).ge,he,
    fun B => low B (hi B)⟩

end GroupCompression
