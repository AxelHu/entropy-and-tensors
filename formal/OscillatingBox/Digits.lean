import OscillatingBox.Pattern

/-! Erasing the prefix A-labels leaves precisely one vertical digit pair. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def erase : Letter → Letter
  | .inl _ => .inl (false,false)
  | .inr u => .inr u

def normWord (w : List Letter) : List Letter := w.map erase

lemma erase_kind (i : Letter) : kind (erase i) = kind i := by cases i <;> rfl

@[simp] lemma norm_patt (w : List Letter) : patt (normWord w) = patt w := by
  induction w <;> simp_all [patt,normWord,erase_kind, List.map_map,Function.comp_def]

def shift (t : ℝ) (n i j : ℕ) := ((i:ℝ) + t*j) * s n

lemma add_bit (n : ℕ) (u : Bool) {i : ℕ} (hi : i < 2^n) :
    i + u.toNat * 2^n < 2^(1+n) := by
  cases u <;> simp [pow_add] <;> omega

lemma shift_A (t : ℝ) (n i j : ℕ) (u v : Bool) :
    shift t (1+n) (i + u.toNat * 2^n) (j + v.toNat * 2^n) =
      (shift t n i j + bit u + t*bit v)/2 := by
  unfold shift bit
  rw [s_add,s_one]
  push_cast
  linear_combination (((u.toNat:ℝ) + t*v.toNat)/2) * mul_s n

lemma digits (t : ℝ) (w : List Letter) :
    ∃ i j : ℕ, i < 2^(b (patt w)) ∧ j < 2^(b (patt w)) ∧
      ∀ p, w.foldr (F t) p = (((normWord w).foldr (F t) p).1,
        ((normWord w).foldr (F t) p).2 + shift t (b (patt w)) i j) := by
  induction w with
  | nil => exact ⟨0,0,by simp [patt],by simp [patt],by simp [patt,normWord,shift]⟩
  | cons d w ih =>
    obtain ⟨i,j,hi,hj,he⟩ := ih
    have hp : b (patt (d::w)) = byv (kind d) + b (patt w) := by simp [patt]
    rw [hp]
    rcases d with ⟨u,v⟩|u
    · refine ⟨_,_,add_bit _ u hi,add_bit _ v hj,?_⟩
      intro p
      rw [List.foldr_cons,he,show byv (kind (.inl (u,v))) = 1 from rfl,shift_A]
      simp only [F,normWord,List.map_cons,erase,List.foldr_cons]
      ext <;> norm_num [bit]; ring
    · have hl : 2^(b (patt w)) ≤ 2^(byv (kind (.inr u)) + b (patt w)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨i,j,hi.trans_le hl,hj.trans_le hl,?_⟩
      intro p
      rw [List.foldr_cons,he]
      simp only [F,normWord,List.map_cons,erase,List.foldr_cons,shift,s_add,kind,byv]
      ext <;> simp; ring

end OscillatingBox
