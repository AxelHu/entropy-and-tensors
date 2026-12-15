import PolygonStar.Carry
import PlanarStar.Elimination
import Mathlib.Tactic.IntervalCases
open PlanarStar Finset Matrix

/-! Both tests use the same base, degree bounds and exact sign mask.
Only exponents 1 and 1645 in the previous packing are active.
The determinant test has no symbolic expansion step. -/
namespace PolygonStar
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 500000

def packed (q : Poly) :=
  q.val (Int.ofNat (1 <<< 512)) (Int.ofNat (1 <<< (512*47))) (Int.ofNat (1 <<< (512*1645)))

noncomputable def site (x y : ℝ) : Site := ⟨x,0,y,radix⟩
noncomputable def value (q : Poly) (x y : ℝ) := q.real (site x y)

lemma expansion (q : Poly) (x y : ℝ) :
    Expand (site x y) q.mass q.cap (packed q) (value q x y) := by
  have h := q.expands (site x y)
  unfold packed value
  simp only [Nat.shiftLeft_eq,one_mul,Int.ofNat_eq_natCast,Nat.cast_pow,
    Nat.cast_ofNat,pow_mul]
  exact h

abbrev Good (w : ℤ) := 0 < w ∧ w.toNat &&& mask = 0
abbrev Pass (q : Poly) := q.mass ≤ 2^510 ∧ q.cap ≤ (145,0,145) ∧ Good (packed q)

theorem positive (q : Poly) (h : Pass q) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < value q x y :=
  transfer (site x y) hx hy rfl _ _ h.2.2.1 h.2.2.2 ((expansion q x y).mono h.1 h.2.1)

abbrev Budget (q : Poly) := q.mass ≤ 2^100 ∧ q.cap ≤ (29,0,29)
abbrev Table := ℕ → ℕ → Poly

def check (f : Table) (n : ℕ) := PlanarStar.run n (fun i j => packed (f i j)) 1
noncomputable def base (f : Table) (x y : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => value (f i j) x y

private lemma signed {n : ℕ} (hn : n ≤ 5) (f : Table) (x y : ℝ)
    (hb : ∀ i j : Fin 5, Budget (f i j)) (σ : Equiv.Perm (Fin n)) :
    Expand (site x y) ((2^100)^n) (145,0,145)
      (((Equiv.Perm.sign σ:ℤˣ):ℤ) * ∏ i, block n (fun a b => packed (f a b)) (σ i) i)
      ((((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ) * ∏ i, base f x y n (σ i) i) := by
  have hc (i : Fin n) : Expand (site x y) (2^100) (29,0,29)
      (block n (fun a b => packed (f a b)) (σ i) i) (base f x y n (σ i) i) := by
    have h := hb (Fin.castLE hn (σ i)) (Fin.castLE hn i)
    exact (expansion _ x y).mono h.1 h.2
  have h := Expand.prod univ hc
  rw [prod_const,sum_const,card_univ,Fintype.card_fin] at h
  have hl : n • ((29,0,29):Cap) ≤ (145,0,145) := by
    interval_cases n <;> decide
  have h' := h.mono le_rfl hl
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simp only [he,Units.val_one,Int.cast_one,one_mul]; exact h'
  · simp only [he,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
    exact h'.neg

theorem minor_pos {n : ℕ} (hn : n < 5) (f : Table)
    (hb : ∀ i j : Fin 5, Budget (f i j)) (hc : Good (check f n))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (base f x y (n+1)).det := by
  have h := Expand.sum univ (signed hn f x y hb)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at h
  have h : Expand (site x y) ((n+1).factorial * (2^100)^(n+1)) (145,0,145)
      (block (n+1) (fun i j => packed (f i j))).det (base f x y (n+1)).det := by
    rw [det_apply', det_apply']; exact h
  have he := run_eq_det n (fun i j => packed (f i j)) 1 hc.1.ne'
  rw [one_pow,one_mul] at he
  rw [he] at h
  have hl : (n+1).factorial * (2^100)^(n+1) ≤ 2^510 := by interval_cases n <;> decide +kernel
  exact transfer (site x y) hx hy rfl _ _ hc.1 hc.2 (h.mono hl le_rfl)
end PolygonStar
