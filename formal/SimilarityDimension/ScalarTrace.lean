import SimilarityDimension.DeterminantJet

/-! Eliminating infinitesimal scalar rotations on a nonzero complex eigenspace. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t f g u v : ℕ → ℂ} {x y : ℂ}

theorem scalar_trace [Nonempty ι] (Z : ℕ → Matrix ι ι ℂ)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, t n ≠ 0)
    (hz : ∀ i j, Tendsto (fun n => Z n i j) atTop (𝓝 ((x • (1:Matrix ι ι ℂ)) i j)))
    (hh : ∀ n, (1+t n • Z n).det = 1) : x = 0 := by
  let F (n : ℕ) := 1+t n • Z n
  let G (n : ℕ) := (1+t n*x) • (1:Matrix ι ι ℂ)
  have he : Agree t (fun n => (F n).det) (fun n => (G n).det) 1 := by
    refine (Matrix.det_one (n:=ι) (R:=ℂ)) ▸ Agree.det F G 1 ?_
    intro i j
    simp only [F,G,add_smul,one_smul,mul_assoc,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul]
    exact Agree.vary ht (hz i j) _
  obtain ⟨d,hd,he⟩ := he.2.2
  let m := Fintype.card ι
  let w (n : ℕ) := 1+t n*x
  have ha : Tendsto w atTop (𝓝 1) := by simpa using (ht.mul_const x).const_add 1
  have hb : Tendsto (fun n => ∑ i ∈ range m, (w n)^i) atTop (𝓝 (m:ℂ)) := by
    simpa using (tendsto_finset_sum (range m) (fun i _ => ha.pow i))
  have hc : (fun n => -x * ∑ i ∈ range m, (w n)^i) = d := by
    ext1 n
    apply mul_left_cancel₀ (hp n)
    rw [←he]
    dsimp only [F,G]
    rw [hh,Matrix.det_smul,Matrix.det_one,mul_one]
    have hx := mul_geom_sum (w n) m
    unfold w at hx ⊢
    unfold m at hx ⊢
    linear_combination -hx
  have hi := hb.const_mul (-x)
  rw [hc] at hi
  have hy := tendsto_nhds_unique hi hd
  exact neg_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=ι))))

end SimilarityDimension
