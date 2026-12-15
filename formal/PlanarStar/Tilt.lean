import PlanarStar.Fee

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι]

def field (x a : ι → ℝ) (z : Vec 2) (t : ℝ) := potential x a t - 2/3*dot z t
def test (x a : ι → ℝ) (z : Vec 2) :=
  fee (gram K x a) (normSq z) (field x a z) (dot z)

theorem Inside.test_sum {u v w : ℝ} (h : Inside u v w)
    (x a : ι → ℝ) (z : Vec 2) :
    0 ≤ ∑ i : Fin 3, masses v w i *
      test x a z (angles u v w i.succ) (angles u v w 0) := by
  obtain ⟨d,hd,he⟩ := h.interpolate x a
  let S := scene u v w
  have hv : S.values (d,z) = fun i => field x a z (angles u v w i) := by
    ext i
    change (scene u v w).eval d i - 2/3*dot z (angles u v w i) = _
    rw [hd];rfl
  have hp : 0 ≤ S.form (d,z) (d,z) := h.coercive.semi _
  have hm : 0 ≤ S.A*gram K x a+S.B*normSq z+
      S.response (S.values (d,z)) z (S.values (d,z)) z := by
    exact le_trans hp (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he h.Apos.le)
      (le_refl _)) (le_refl _))
  rw [S.bill_form _ _ _ (mass_one h.den.ne'),hv] at hm
  exact hm

lemma dot_eq (z : Vec 2) (t : ℝ) : dot z t = cos t*z 0 + sin t*z 1 := by
  simp [dot,ray,Fin.sum_univ_succ]

lemma normSq_eq (z : Vec 2) : normSq z = (z 0)^2 + (z 1)^2 := by
  simp [normSq,Fin.sum_univ_succ,pow_two]

def shift (s : Bool) (r t : ℝ) := if s then r-t else r+t
def unshift (s : Bool) (r t : ℝ) := if s then r-t else t-r
def turn (s : Bool) (r : ℝ) (z : Vec 2) : Vec 2 :=
  ![dot z r, if s then sin r*z 0-cos r*z 1 else cos r*z 1-sin r*z 0]

lemma turn_dot (s : Bool) (r t : ℝ) (z : Vec 2) :
    dot (turn s r z) t = dot z (shift s r t) := by
  simp only [dot_eq]
  cases s <;> simp [turn,dot_eq,shift,sin_add,sin_sub,cos_add,cos_sub] <;> ring

lemma turn_sq (s : Bool) (r : ℝ) (z : Vec 2) :
    normSq (turn s r z) = normSq z := by
  cases s <;> simp [turn,dot_eq,normSq_eq] <;>
    linear_combination ((z 0)^2+(z 1)^2) * sin_sq_add_cos_sq r

lemma shift_ker (s : Bool) (r t u : ℝ) :
    chord (shift s r t) (shift s r u) = chord t u ∧
    K (shift s r t) (shift s r u) = K t u ∧ G (shift s r t) (shift s r u) = G t u := by
  have he : shift s r t - shift s r u = if s then -(t-u) else t-u := by
    cases s <;> simp [shift]
  cases s
  · simp [K,G,chord,he]
  · simp only [K,G,chord,he,if_true,neg_div,sin_neg,abs_neg,cos_neg,
      true_and]

lemma test_shift (x a : ι → ℝ) (z : Vec 2) (s : Bool) (r t u : ℝ) :
    test (fun i => unshift s r (x i)) a (turn s r z) t u =
    test x a z (shift s r t) (shift s r u) := by
  have hi (l) : shift s r (unshift s r l) = l := by cases s <;> simp [shift,unshift]
  have hg (l m) : K (unshift s r l) (unshift s r m) = K l m := by
    simpa only [hi] using (shift_ker s r (unshift s r l) (unshift s r m)).2.1.symm
  have hf (l m) : K l (unshift s r m) = K (shift s r l) m := by
    simpa only [hi] using (shift_ker s r l (unshift s r m)).2.1.symm
  simp only [test,fee,field,potential,gram,hg,hf,turn_dot,turn_sq,
    (shift_ker s r u t).1,(shift_ker s r u t).2.2]

end PlanarStar
