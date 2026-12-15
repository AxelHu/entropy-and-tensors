import PlaneDiameter.Chord

/-! Uniform control over both kinds of arc under barycentric motion. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

structure Local (k : Param) (g : ι → Param) (w : ι → ℝ) (h : ℝ) : Prop where
  law : Law w
  center : ∀ j, avg w (fun i => g i j) = k j
  close : ∀ j i l, |g i j-g l j| ≤ h

structure Good (k : Param) (g : ι → Param) (w : ι → ℝ) (h : ℝ) (f : Param → ℝ) : Prop where
  center : avg w (fun i => f (g i)) = f k
  close : ∀ i l, |f (g i)-f (g l)| ≤ h

variable {k : Param} {g : ι → Param} {w : ι → ℝ} {h : ℝ}

lemma Local.dir (r : Local k g w h) (j : Fin 3) : Good k g w (2*h/3) (fun p => slope p j) := by
  constructor
  · have hp := r.center j
    have hq := r.center (j-1)
    unfold avg at *
    simp only [slope,mul_div_assoc',mul_sub,sum_sub_distrib,← sum_div,hp,hq]
  · intro i l
    have ha := abs_le.mp (r.close j i l)
    have hb := abs_le.mp (r.close (j-1) i l)
    unfold slope
    rw [abs_le]
    constructor <;> linarith

lemma Local.exit (r : Local k g w h) (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Good k g w (2*h/3) (fun p => outer p j t) := by
  have p := r.dir j
  have q := r.dir (j+1)
  constructor
  · have hp := p.center
    have hq := q.center
    unfold avg at *
    have id (i) : w i * outer (g i) j t =
        (1-t)*(w i*slope (g i) j) + t*(w i*slope (g i) (j+1)) + (2*t-1)/3 * w i := by
      unfold outer
      ring
    simp only [id,sum_add_distrib,← mul_sum,hp,hq,r.law.sum]
    unfold outer
    ring
  · intro i l
    have ⟨h1,h2⟩ := abs_le.mp (p.close i l)
    have ⟨h3,h4⟩ := abs_le.mp (q.close i l)
    have ht' := sub_nonneg.mpr ht.2
    rw [abs_le]
    unfold outer
    constructor
    · linarith [mul_le_mul_of_nonneg_left h1 ht',mul_le_mul_of_nonneg_left h3 ht.1]
    · linarith [mul_le_mul_of_nonneg_left h2 ht',mul_le_mul_of_nonneg_left h4 ht.1]

lemma Good.scaled {f : Param → ℝ} (r : Good k g w h f) {θ : ℝ} (ht : 0 ≤ θ) :
    Good k g w (θ*h) (fun p => f p*θ) := by
  constructor
  · simpa only [avg, ← mul_assoc,← sum_mul] using congrArg (fun z => z*θ) r.center
  · intro i l
    rw [← sub_mul,abs_mul,abs_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_left (r.close i l) ht
