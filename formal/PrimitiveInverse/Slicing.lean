import PrimitiveInverse.Rows
import PrimitiveInverse.Thin

/-! A separated primitive form on the enlarged support supplies
equations escaping every finite ideal, all vanishing on its kernel. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

variable (D : Finset B.Idx) {T : Word p n} {i : κ}

lemma compress (hi : i ∉ t) (hT : T ∈ forms p n (insert i t))
    (hall : ∀ y, row T i y ∈ B.ideal D t) : T ∈ low u p n (insert i t) := by
  have ex : ∀ r, ∃ g, B.Rest D i r g ∧
      ((∀ y, B.RowOK D T i r y) → T r = ∑ j : D, B.atoms j r * g j) := by
    intro r
    by_cases h : ∀ y, B.RowOK D T i r y
    · obtain ⟨g,hg,he⟩ := B.extend_rows D T i r hi hT h
      exact ⟨g,hg,fun _ => he⟩
    exact ⟨0,fun j => ⟨by simp [LinearAt],by simp⟩,fun h' => (h h').elim⟩
  choose G hG hE using ex
  let g : D → Word p n := fun j r => G r j
  let W := ∑ j : D, B.atoms j * g j
  have hw : W ∈ low u p n (insert i t) := by
    apply Submodule.sum_mem
    intro j _
    have hsub := B.subset j
    have hd : Disjoint (B.loc j) (insert i (t \ B.loc j)) := by
      apply Finset.disjoint_left.mpr
      intro l hl h
      rcases Finset.mem_insert.mp h with rfl|h'
      · exact hi (hsub hl)
      exact (Finset.mem_sdiff.mp h').2 hl
    have hu : B.loc j ∪ insert i (t \ B.loc j) = insert i t := by
      ext l
      have h : l ∈ B.loc j → l ∈ t := fun hl => hsub hl
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff];tauto
    exact Submodule.subset_span (s:=generators u p n (insert i t))
      (Or.inr ⟨_,_,B.atoms j,g j,j.val.1.property,Finset.insert_nonempty _ _,hd,hu,
        B.atom_mem j,fun r => hG r j,rfl⟩)
  have hz : T - W ∈ low u p n (insert i t) := by
    refine low_null ((forms p n _).sub_mem hT (low_le hw)) ?_
    filter_upwards [B.all_rows D T i hall] with r hr
    rw [Pi.sub_apply,sub_eq_zero]
    simpa only [W,Finset.sum_apply,Pi.mul_apply,g] using hE r hr
  simpa only [sub_add_cancel] using (low u p n _).add_mem hz hw

def kernel (T : Word p n) (i : κ) (r : ℕ) (x : Data p (n r)) :=
  ∀ y, T r (input i x y) = 0

lemma separates (hi : i ∉ t) (hT : T ∈ forms p n (insert i t))
    (hn : T ∉ low u p n (insert i t)) : B.Separates (kernel T i) := by
  intro D
  have h : ¬ ∀ y, row T i y ∈ B.ideal D t :=
    fun hall => hn (B.compress D hi hT hall)
  obtain ⟨y,hy⟩ := not_forall.mp h
  exact ⟨row T i y,fun r => freeze hi (forms_at hT r) (y r),hy,
    Eventually.of_forall (fun r x hx => hx (y r))⟩

variable [Fintype κ] [Fact p.Prime]

lemma kernel_bias (hT : T ∈ forms p n (insert i t)) (r : ℕ) :
    bias ZMod.stdAddChar (T r) = 𝔼 x, if kernel T i r x then (1:ℝ) else 0 := by
  have h := (forms_at hT r).1 i (Finset.mem_insert_self _ _)
  have he : ∀ x, fiber h ZMod.stdAddChar x = 0 ↔ kernel T i r x := by
    intro x
    constructor
    · intro he y
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one]
      exact DFunLike.congr_fun he y
    · intro hk;ext y
      rw [fiber_apply,hk y,AddChar.map_zero_eq_one,AddChar.zero_apply]
  apply Complex.ofReal_injective
  rw [←mean_eq_bias (input_switch i) h,mean_fiber (input_switch i) h,Complex.ofReal_expect]
  simp only [he]
  apply Finset.expect_congr rfl
  intro x _;by_cases hx : kernel T i r x <;> simp [hx]

lemma enlarge (d : Decay u p n t) (ht : t.Nonempty) (hi : i ∉ t)
    (hT : T ∈ forms p n (insert i t)) (hn : T ∉ low u p n (insert i t)) :
    Tendsto (fun r => bias ZMod.stdAddChar (T r)) u (𝓝 0) := by
  obtain ⟨C⟩ := frame_exists u p n t
  simp_rw [kernel_bias hT]
  exact thin d ht (C.separates hi hT hn)

#print axioms enlarge

end Frame

end
end PrimitiveInverse
