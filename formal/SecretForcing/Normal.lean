import SecretForcing.Nodes

/-! # Realization and stability of normal-coset profiles -/
namespace SecretForcing.Group
open Subgroup
noncomputable section
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]
variable (hg : IsPGroup p G)
local instance node_normal (i : Node G) : i.val.Normal := i.property

def original : Rank (Place G) :=
  Coset.rank (kernels hg) (show (1:ℝ) < p by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)

open scoped Classical in
lemma dealer (S : Set (Place G)) :
    (original hg).c {none} S =
      if Coset.ker (kernels hg) S ≤ secret G p then 0 else 1 :=
  Coset.conditional (kernels hg) S (Fact.out : Nat.Prime p) none
    (normal hg _) (secret_index G p)

lemma neutral (X : Set (Place G)) (hX : X ⊆ ⋃ i, {ordinary i}) :
    (original hg).c {none} X = 1 := by
  rw [dealer,if_neg]
  haveI : Nontrivial (Key p) := Finite.one_lt_card_iff_nontrivial.mp
    ((card_key p).symm ▸ (Fact.out : Nat.Prime p).one_lt)
  obtain ⟨d,hd⟩ := exists_ne (1 : Key p)
  have h : (1,d) ∈ Coset.ker (kernels hg) X := by
    apply (Coset.mem _ _).mpr
    intro l hl
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hX hl)
    obtain rfl : l = ordinary i := hi
    exact ⟨i.val.one_mem,mem_top _⟩
  exact fun hle => hd (hle h).2

lemma det {i j : Place G} (h : kernels hg i ≤ kernels hg j) :
    (original hg).c {j} {i} = 0 := by
  rw [original,Coset.read,Coset.single,Coset.single,relIndex_eq_one.mpr h]
  simp

def system : Tower (original hg) (Node G) where
  D := {none}
  Y i := {ordinary i}
  A i := {twisted i}
  k := level hg
  privateY i := neutral hg _ (Set.subset_iUnion (fun i => {ordinary i}) i)
  privateA i := by
    rw [dealer,Coset.single,if_neg]
    exact twist_private (symbol hg i) (QuotientGroup.mk'_surjective _)
  layer i hi := by
    refine ⟨?_,parent hg i,lower hg i hi,det hg (from_ordinary hg i),det hg (from_twisted hg i)⟩
    rw [dealer,Coset.join,Coset.single,Coset.single,if_pos (show _ ≤ secret G p from pair hg i hi)]

lemma cost (i : Node G) (l : Place G) (h : (kernels hg l).index = i.val.index) :
    (original hg).h {l} = level hg i := by
  change Real.logb p (Coset.ker (kernels hg) {l}).index = _
  rw [Coset.single,h,power hg,Nat.cast_pow,Real.logb_pow,
    Real.logb_self_eq_one (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt),mul_one]

lemma realizes : (system hg).Alternative (original hg) 0 := by
  refine ⟨le_rfl,fun _ => rfl,fun i => ?_,fun i => ?_⟩
  · have h : (kernels hg (ordinary i)).index = i.val.index := by
      change (i.val.prod (⊤ : Subgroup (Key p))).index = _
      rw [index_prod,index_top,mul_one]
    simpa only [add_zero] using (cost hg i _ h).le
  · have h : (kernels hg (twisted i)).index = i.val.index :=
      (twist_index (symbol hg i) (QuotientGroup.mk'_surjective _)).trans (index_eq_card _).symm
    simpa only [add_zero] using (cost hg i _ h).le

variable {β : Type*} (f : β → Node G) (J : Finset β)

lemma profile :
    (original hg).h (⋃ j ∈ J, {ordinary (f j)}) =
      Real.logb p (⨅ j ∈ J, (f j).val).index := by
  have h : Coset.ker (kernels hg) (⋃ j ∈ J, {ordinary (f j)}) =
      (⨅ j ∈ J, (f j).val).prod ⊤ := by
    ext z
    rw [Coset.mem,Subgroup.mem_prod]
    simp only [Set.mem_iUnion,Set.mem_singleton_iff,mem_iInf,mem_top,and_true]
    constructor
    · exact fun hx j hj => (hx (ordinary (f j)) ⟨j,hj,rfl⟩).1
    · rintro hx _ ⟨j,hj,rfl⟩
      exact ⟨hx j hj,mem_top _⟩
  change Real.logb p (Coset.ker (kernels hg) _).index = _
  rw [h,index_prod,index_top,mul_one]

/-- On *any* list of normal subgroups, every allowed competitor has
the same profile up to a dimension-independent, explicit error. -/
theorem transfer {s : Rank (Place G)} {δ : ℝ} (a : (system hg).Alternative s δ) :
    |s.h (⋃ j ∈ J, {ordinary (f j)}) - Real.logb p (⨅ j ∈ J, (f j).val).index| ≤
      ∑ j ∈ J, Tower.error (level hg (f j)) δ := by
  rw [← profile hg]
  exact Tower.joint a (realizes hg) (neutral hg) f J

theorem rigid {s : Rank (Place G)} (a : (system hg).Alternative s 0) :
    s.h (⋃ j ∈ J, {ordinary (f j)}) = Real.logb p (⨅ j ∈ J, (f j).val).index :=
  (Tower.rigid a (realizes hg) (neutral hg) f J).trans (profile hg f J)

end
end SecretForcing.Group
