import GroupCompression.Symmetry

/-! The cost of symmetry for finite groups with a normal law subgroup. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]

def Word.on (e : Word) (H : Subgroup G) := e.val (fun A B => ⁅A,B⁆) H

lemma Word.realize (e : Word) (A : NG G) : (e.val bracket A).val = e.on A.val := by
  induction e with
  | slot => rfl
  | node a b ha hb =>
    change ⁅(a.val bracket A).val,(b.val bracket A).val⁆ = ⁅a.on A.val,b.on A.val⁆
    rw [ha,hb]

variable [Finite G]

lemma log_index (H : Subgroup G) : Real.log (H.index : ℝ) = len G - len H := by
  simpa only [relIndex_top_right,len_top] using len_rel (le_top : H ≤ ⊤)

lemma index_bound (A H : Subgroup G) (d : ℕ)
    (h : len G - len A ≤ (d:ℝ) * (len G - len H)) : A.index ≤ H.index ^ d := by
  have h₀ (K : Subgroup G) : 0 < (K.index : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))
  rw [← log_index,← log_index,← Real.log_pow,
    Real.log_le_log_iff (h₀ A) (pow_pos (h₀ H) _)] at h
  exact_mod_cast h

theorem symmetrize (D : Subgroup G) [D.Normal] (e : Word) (h : e.on D = ⊥) :
    ∃ U : Subgroup G, U.Characteristic ∧ e.on U = ⊥ ∧ U.index ≤ D.index ^ e.degree := by
  let H : NG G := ⟨D,show D.Normal from inferInstance⟩
  have h₁ : e.val bracket H = nbot G := Subtype.ext ((e.realize H).trans h)
  have h₂ (i : MulAut G) : e.val bracket (move H i) = nbot G := by
    rw [← move_word,h₁]
    exact Subtype.ext (Subgroup.map_bot i.toMonoidHom)
  haveI : Nonempty (NG G) := ⟨H⟩
  have hp : 0 ≤ (e.degree : ℝ) := Nat.cast_nonneg _
  obtain ⟨A,hA⟩ := best_exists (logScale G) _
    (score_super (logScale G) (move H) hp)
  refine ⟨A.val,best_char A H _ hA,?_,index_bound _ _ _ (best_price A H _ hp hA)⟩
  have he := e.optimized (pairing G) bracket_left bracket_right
    (zero_le A) (fun _ => zero_le _) h₂ hA
  exact (e.realize A).symm.trans (congrArg Subtype.val he)

end GroupCompression
