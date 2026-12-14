import GroupCompression.Normal
import GroupCompression.Law

/-! Finite-group specialization: optimize simultaneously over all automorphic images. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]

def move (A : NG G) (g : MulAut G) : NG G :=
  ⟨A.val.map g.toMonoidHom,(norm_inst A).map g.toMonoidHom g.surjective⟩

lemma move_inf (A B : NG G) (g : MulAut G) :
    move (A ⊓ B) g = move A g ⊓ move B g := by
  apply Subtype.ext
  exact Subgroup.map_inf A.val B.val g.toMonoidHom g.injective

lemma move_mul (A : NG G) (g h : MulAut G) :
    move A (g*h) = move (move A h) g := by
  apply Subtype.ext
  exact (A.val.map_map g.toMonoidHom h.toMonoidHom).symm

lemma move_bracket (A B : NG G) (g : MulAut G) :
    move (bracket A B) g = bracket (move A g) (move B g) :=
  Subtype.ext (map_commutator _ _ _)

lemma move_word (e : Word) (A : NG G) (g : MulAut G) :
    move (e.val bracket A) g = e.val bracket (move A g) := by
  induction e with
  | slot => rfl
  | node a b ha hb => rw [Word.val,Word.val,move_bracket,ha,hb]

lemma zero_le (A : NG G) : nbot G ≤ A := (bot_le : (⊥ : Subgroup G) ≤ A.val)
lemma below (A : NG G) : A ≤ ntop G := (le_top : A.val ≤ ⊤)

variable [Finite G]
lemma move_len (A : NG G) (g : MulAut G) :
    (logScale G).w (move A g) = (logScale G).w A :=
  len_map A.val (show Function.Injective g.toMonoidHom from g.injective)

lemma score_move (A H : NG G) (d : ℝ) (g : MulAut G) :
    score (logScale G) (move H) d (move A g) = score (logScale G) (move H) d A := by
  have e := avg_equiv (Equiv.mulLeft g)
    (fun h => (logScale G).w (move A g ⊓ move H h))
  have hh (x : MulAut G) : (Equiv.mulLeft g) x = g*x := rfl
  simp only [hh,move_mul,← move_inf,move_len] at e
  unfold score
  rw [move_len,← e]

lemma best_char (A H : NG G) (d : ℝ) (h : Best (score (logScale G) (move H) d) A) :
    A.val.Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro g
  have e := h.2 (move A g) (score_move A H d g).symm.le
  have he : A = move A g := e.eq_or_lt.resolve_right
    (fun hu => (logScale G).strict hu |>.ne <| (move_len A g).symm)
  exact he.symm.le

lemma best_price (A H : NG G) (d : ℝ) (hd : 0 ≤ d) (h : Best (score (logScale G) (move H) d) A) :
    len G - len A.val ≤ d * (len G - len H.val) := by
  have e := h.1 (ntop G)
  have h₁ := avg_le (fun i : MulAut G =>
    (logScale G).strict.monotone (show A ⊓ move H i ≤ A from inf_le_left))
  rw [avg_const] at h₁
  have h₂ (i : MulAut G) : ntop G ⊓ move H i = move H i := inf_eq_right.mpr (below _)
  unfold score at e
  simp_rw [h₂,move_len,avg_const] at e
  have hv : (logScale G).w (ntop G) = len G := len_top
  rw [hv] at e
  change len G - (logScale G).w A ≤ d * (len G - (logScale G).w H)
  linarith only [e,mul_le_mul_of_nonneg_left h₁ hd]

end GroupCompression
