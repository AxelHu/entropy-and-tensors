import AffineEmbeddings.Family

/-! Stopping words, compatibility under concatenation and the gap between their cylinders. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : A → Sim E} {X : Set E}

def Cut (φ : A → Sim E) : ℝ → List A → Prop
  | s, [] => 1 ≤ s
  | s, i::v => s < 1 ∧ Cut φ (s/(φ i).r) v

variable {s t M : ℝ} {v w : List A}

lemma Cut.upper (h : Cut φ s v) : (word φ v).r ≤ s := by
  induction v generalizing s with
  | nil => exact h
  | cons i v ih =>
    rw [word_r_cons,mul_comm]
    exact (le_div_iff₀ (φ i).pos).mp (ih h.2)

lemma Cut.lower {b : ℝ} (h : Cut φ s v) (lo : ∀ i, b ≤ (φ i).r) (hs : s < 1) :
    b*s < (word φ v).r := by
  induction v generalizing s with
  | nil => exact (hs.not_ge h).elim
  | cons i v ih =>
    rw [word_r_cons]
    by_cases he : v = []
    · subst v
      rw [word_r_nil,mul_one]
      have hsp := (word φ [i]).pos.trans_le h.upper
      exact (mul_le_mul_of_nonneg_right (lo i) hsp.le).trans_lt
        (mul_lt_of_lt_one_right (φ i).pos hs)
    have hc : s/(φ i).r < 1 := by
      rcases v with _|⟨j,v⟩
      · exact (he rfl).elim
      exact h.2.1
    have hh := mul_lt_mul_of_pos_left (ih h.2 hc) (φ i).pos
    simpa only [mul_left_comm (φ i).r b,mul_div_cancel₀ _ (φ i).ne] using hh

lemma Cut.length (h : Cut φ s v) (up : ∀ i, (φ i).r ≤ M) {n : ℕ} (hs : M^n ≤ s) :
    v.length ≤ n := by
  induction v generalizing s n with
  | nil => simp
  | cons i v ih =>
    cases n with
    | zero => rw [pow_zero] at hs; exact (h.1.not_ge hs).elim
    | succ n =>
      apply Nat.succ_le_succ
      apply ih h.2
      rw [le_div_iff₀ (φ i).pos]
      rw [pow_succ] at hs
      have hm := (φ i).pos.trans_le (up i)
      exact (mul_le_mul_of_nonneg_left (up i) (pow_nonneg hm.le _)).trans hs

lemma Cut.cat (h : Cut φ s v) (z : Cut φ (t/(word φ v).r) w) (ht : t ≤ s) :
    Cut φ t (v++w) := by
  induction v generalizing s t with
  | nil => simpa using z
  | cons i v ih =>
    rw [word_r_cons,← div_div] at z
    exact ⟨ht.trans_lt h.1,ih h.2 z (div_le_div_of_nonneg_right ht (φ i).pos.le)⟩

lemma Attr.stop_aux (h : Attr φ X) (up : ∀ i, (φ i).r ≤ M)
    {n : ℕ} (hs : M^n ≤ s) {x : E} (hx : x ∈ X) :
    ∃ v, Cut φ s v ∧ ∃ y ∈ X, (word φ v).act y = x := by
  induction n generalizing s x with
  | zero =>
    rw [pow_zero] at hs
    exact ⟨[],hs,x,hx,Sim.unit_act _⟩
  | succ n ih =>
    by_cases hsmall : s < 1
    · obtain ⟨i,y,hy,he⟩ := h.cover x hx
      rw [pow_succ] at hs
      have hm := (φ i).pos.trans_le (up i)
      have hs' : M^n ≤ s / (φ i).r := (le_div_iff₀ (φ i).pos).mpr
        ((mul_le_mul_of_nonneg_left (up i) (pow_nonneg hm.le _)).trans hs)
      obtain ⟨w,hw,z,hz,he'⟩ := ih hs' hy
      exact ⟨i::w,⟨hsmall,hw⟩,z,hz,by rw [word_act_cons,he',he]⟩
    exact ⟨[],le_of_not_gt hsmall,x,hx,Sim.unit_act _⟩

lemma Attr.stop (h : Attr φ X) (up : ∀ i, (φ i).r ≤ M) (hm : M < 1)
    (hs : 0 < s) {x : E} (hx : x ∈ X) :
    ∃ v, Cut φ s v ∧ ∃ y ∈ X, (word φ v).act y = x := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hs hm
  exact h.stop_aux up hn.le hx

lemma Cut.gap {g : ℝ} (h : Cut φ s v) (h' : Cut φ s w) (hne : v ≠ w)
    (hc : Attr φ X) (hg : Gap φ X g) (hgp : 0 < g)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    g*s < dist ((word φ v).act x) ((word φ w).act y) := by
  induction v generalizing s w with
  | nil =>
    cases w with
    | nil => exact (hne rfl).elim
    | cons j w => exact (h'.1.not_ge h).elim
  | cons i v ih =>
    cases w with
    | nil => exact (h.1.not_ge h').elim
    | cons j w =>
      rw [word_act_cons,word_act_cons]
      by_cases he : i = j
      · subst j
        rw [Sim.dist_act]
        have hh := mul_lt_mul_of_pos_left (ih h.2 h'.2 (by simpa using hne)) (φ i).pos
        simpa only [mul_left_comm (φ i).r g,mul_div_cancel₀ _ (φ i).ne] using hh
      exact (mul_lt_of_lt_one_right hgp h.1).trans_le
        (hg i j he _ (hc.maps_word v hx) _ (hc.maps_word w hy))

end AffineEmbeddings
