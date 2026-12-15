import StarRatio.Kernel

/-! The inverse-radius symmetrization has positive angular multipliers. -/
noncomputable section
namespace StarRatio
open Filter Topology Finset
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 900000


def q (r s : ℝ) := 2*r*s/(r^2+s^2)
def weight (r s : ℝ) := (r⁻¹+s⁻¹)/2 * Real.sqrt (r^2+s^2)
def amp (u : ℝ) := Real.sqrt (1+u)

lemma q_range {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < q r s ∧ q r s ≤ 1 := by
  unfold q
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (r-s)])⟩

lemma q_inv {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (q r s)⁻¹=(r⁻¹*s+s⁻¹*r)/2 := by
  unfold q
  field_simp;ring

lemma weight_amp {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    weight r s * q r s = amp (q r s) := by
  have hq := (q_range hr hs).1
  unfold amp
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by unfold weight;positivity)).mpr
  rw [mul_pow,weight,mul_pow,Real.sq_sqrt (by positivity)]
  unfold q;field_simp;ring

lemma Schur.cauchy {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Schur (fun i j => (r i+r j)⁻¹) := by
  let u := fun i => (r i-1)/(r i+1)
  let w := fun i => (r i+1)⁻¹
  have hu (i) : |u i| < 1 := by
    have := hr i
    rw [show u i=(r i-1)/(r i+1) from rfl,abs_div,abs_of_pos (by positivity : 0<r i+1),
      div_lt_iff₀ (by positivity),abs_lt]
    constructor <;> linarith
  have hb (i j) : |u i*u j| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hu i).le (abs_nonneg (u j))).trans_lt (by simpa using hu j)
  have he (i j) : (r i+r j)⁻¹=2*(w i*w j*(1-u i*u j)⁻¹) := by
    have hi := hr i
    have hj := hr j
    have hh : 1-u i*u j=2*(r i+r j)/((r i+1)*(r j+1)) := by
      unfold u;field_simp;ring
    rw [hh]
    unfold w
    field_simp
  simp_rw [he]
  exact ((Schur.gram w).mul ((Schur.gram u).series hb)).scale (by norm_num)

lemma Schur.q_kernel {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Schur (fun i j => q (r i) (r j)) := by
  have he (i j) : q (r i) (r j)=2*(r i*r j*(r i^2+r j^2)⁻¹) := by
    unfold q;rw [div_eq_mul_inv];ring
  simp_rw [he]
  exact ((Schur.gram r).mul (Schur.cauchy (fun i => sq_pos_of_pos (hr i)))).scale (by norm_num)

lemma Schur.amp_kernel {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Schur (fun i j => amp (q (r i) (r j))) := by
  let z := fun i j => 2*(r i*r j)*((r i+r j)⁻¹)^2
  have hz : Schur z := ((Schur.gram r).scale (by norm_num : (0:ℝ)≤2)).mul
    ((Schur.cauchy hr).pow 2)
  have he (i j) : 1-z i j=(1+q (r i) (r j))⁻¹ := by
    have hi := hr i
    have hj := hr j
    have ht : 1+q (r i) (r j)=(r i+r j)^2/(r i^2+r j^2) := by
      unfold q;field_simp;ring
    rw [ht];unfold z;field_simp;ring
  have hb (i j) : |z i j| < 1 := by
    have hi := hr i
    have hj := hr j
    have hq := (q_range hi hj).1
    rw [abs_of_nonneg (by unfold z;positivity : 0≤z i j),← sub_pos,he]
    positivity
  have hs (i j) : |StarRatio.saving (z i j)| < 1 := by
    have := abs_lt.mp (hb i j)
    unfold StarRatio.saving;rw [abs_lt]
    have hh : 0<1-z i j := by linarith
    constructor <;> nlinarith [Real.sqrt_pos.mpr hh, Real.sq_sqrt hh.le]
  have h := (hz.saving fun i j => (hb i j).le).series hs
  simpa only [StarRatio.saving,sub_sub_cancel,he,Real.sqrt_inv,inv_inv,amp] using h

end StarRatio
