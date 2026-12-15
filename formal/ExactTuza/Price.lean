import ExactTuza.Range

/-! A real price per row, with a common lower bound for all envelope values. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

def price (a b : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  n + (b:ℝ) + ((a:ℝ)-n+v)*(n+b).choose b

def Ceiling (a b : ℕ) (v M : ℝ) := ∀ n : ℕ, 1 ≤ n → n ≤ a → price a b v n ≤ M

variable {a b m L n : ℕ} {v M : ℝ}

lemma has_ceiling (b : ℕ) (v : ℝ) (ha : 1 ≤ a) :
    ∃ M, Ceiling a b v M ∧ ∃ n, 1 ≤ n ∧ n ≤ a ∧ price a b v n = M := by
  obtain ⟨n,hn,he⟩ := exists_max_image (Icc 1 a) (price a b v)
    ⟨a,mem_Icc.mpr ⟨ha,le_rfl⟩⟩
  exact ⟨_,fun j hj hl => he j (mem_Icc.mpr ⟨hj,hl⟩),n,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2,rfl⟩

lemma Ceiling.trial (hc : Ceiling a b v M) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) :
    2*((a:ℝ)+b+v)*(17*m)^b ≤ M := by
  let t := 128*b*m
  have hb := h.hb
  have hm := h.mp
  have ha := h.ab
  have ht : 2*t ≤ a := by unfold t; nlinarith [h.lo]
  have ht' : 1 ≤ t := by unfold t; exact Nat.succ_le_of_lt (by positivity)
  have hp := hc t ht' (by omega)
  have hn : 8*(17*m)^b ≤ (t+b).choose b := by
    refine le_trans ?_ (choose_block (n:=128*m) (by omega) (by unfold t; nlinarith))
    rw [mul_pow,mul_pow 128,← mul_assoc]
    have hx : 8*17^b ≤ 128^b := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
      rw [hj,pow_add,pow_add 128,← mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 17 ≤ 128) _)
    exact Nat.mul_le_mul_right _ hx
  have hx : 2*((a:ℝ)+b+v) ≤ ((a:ℝ)-t+v)*8 := by
    have h₁ : (2:ℝ)*t ≤ a := by exact_mod_cast ht
    have h₂ : (4:ℝ)*b ≤ a := by exact_mod_cast (by omega : 4*b ≤ a)
    linarith
  have hy : 0 ≤ (a:ℝ)-t+v := by
    have h₁ : (2:ℝ)*t ≤ a := by exact_mod_cast ht
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  refine le_trans ?_ hp
  unfold price
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ (17*m)^b)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hy

lemma Ceiling.base (hc : Ceiling a b v M) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) :
    (m:ℝ)^(b+1) ≤ M := by
  have hp := hc.trial h hv
  have hb := h.hb
  have hl : (m:ℝ) ≤ a := by
    exact_mod_cast (Nat.le_mul_of_pos_left m (by omega : 0 < 256*b)).trans h.lo
  rw [pow_succ,mul_comm]
  exact (mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) b] : (m:ℝ) ≤ 2*((a:ℝ)+b+v))
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) b)
    (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) a])).trans hp

lemma Ceiling.pos (hc : Ceiling a b v M) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) : 0 < M :=
  (pow_pos (by exact_mod_cast h.mp : (0:ℝ) < m) _).trans_le (hc.base h hv)

end ExactTuza
