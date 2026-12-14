import SliceDescent.Power
import SliceDescent.Layers

/-! Carry-free multiplication of coefficients and the induced monotone flag. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (b : PowerBasis K L)

lemma fits_pow {j : ℕ} (h : j < b.dim) : Fits b j (b.gen^j) :=
  fun k hk => by rw [digit_pow _ h, if_neg hk.ne']

lemma fits_mul {a c : ℕ} {x y : L} (hx : Fits b a x) (hy : Fits b c y)
    (hs : a+c < b.dim) : Fits b (a+c) (x*y) :=
  fun k hk => by rw [digit_mul b hx hy hs hk.le,if_neg hk.ne']

lemma lead_prod {I : Type*} (s : Finset I) (x : I → L) (a : I → ℕ)
    (hx : ∀ i, Fits b (a i) (x i)) (hs : ∑ i ∈ s, a i < b.dim) :
    Fits b (∑ i ∈ s, a i) (∏ i ∈ s, x i) ∧
    digit b (∑ i ∈ s, a i) (∏ i ∈ s, x i) = ∏ i ∈ s, digit b (a i) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := fits_pow b b.dim_pos
    have e := digit_pow b b.dim_pos 0
    simp only [pow_zero,if_true] at h e
    exact ⟨by simpa using h,by simpa using e⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    obtain ⟨h,e⟩ := ih (by omega)
    exact ⟨fits_mul b (hx i) h hs,by rw [digit_mul b (hx i) h hs le_rfl,if_pos rfl,e]⟩

variable {J : Type*}

def ray (j : ℕ) : (J → L) →ₗ[K] (J → K) :=
  LinearMap.pi fun u => (digit b j).comp (LinearMap.proj u)

lemma ray_stop (k : ℕ) (hk : b.dim ≤ k) (x : J → L) : ray b k x = 0 :=
  funext fun _ => digit_stop b hk _

lemma ray_sep (x : J → L) (h : ∀ j, ray b j x = 0) : x = 0 :=
  funext fun u => digit_sep b _ (fun j => congrFun (h j) u)

def flag (U : Submodule L (J → L)) (j : ℕ) : Submodule K (J → K) :=
  layer (ray b) (U.restrictScalars K) j

lemma on_flag {U : Submodule L (J → L)} {j : ℕ} {v : J → K} :
    v ∈ flag b U j ↔ ∃ x ∈ U, (∀ u, Fits b j (x u)) ∧ ray b j x = v := by
  rw [flag,on_layer]
  constructor
  · rintro ⟨x,hx,h,e⟩
    exact ⟨x,hx,fun u k hk => congrFun (h k hk) u,e⟩
  · rintro ⟨x,hx,h,e⟩
    exact ⟨x,hx,fun k hk => funext fun u => h u k hk,e⟩

lemma mono {U : Submodule L (J → L)} {i j : ℕ} (hi : i ≤ j) (hj : j < b.dim) :
    flag b U i ≤ flag b U j := by
  intro v hv
  obtain ⟨x,hx,ht,rfl⟩ := (on_flag b).mp hv
  let c := j-i
  have hc : c < b.dim := by unfold c; omega
  have eq : c+i = j := Nat.sub_add_cancel hi
  refine (on_flag b).mpr ⟨b.gen^c • x,U.smul_mem _ hx,?_,?_⟩
  · intro u
    exact eq ▸ fits_mul b (fits_pow b hc) (ht u) (eq.symm ▸ hj)
  · funext u
    change digit b j (b.gen^c * x u) = digit b i (x u)
    rw [digit_mul b (fits_pow b hc) (ht u) (eq.symm ▸ hj) eq.le, if_pos eq.symm,
        digit_pow b hc,if_pos rfl,one_mul]

lemma flag_bill [Fintype J] (U : Submodule L (J → L)) :
    ∑ j ∈ range b.dim, cod (flag b U j) = b.dim * cod U := by
  letI := b.finite
  have hd : finrank K (J → L) = b.dim * finrank K (J → K) := by
    rw [Module.finrank_pi,Module.finrank_pi_fintype]
    simp [b.finrank,mul_comm]
  unfold flag
  rw [cod_sum (ray_sep b) (ray_stop b) hd]
  unfold cod
  have e : finrank K (U.restrictScalars K) = b.dim * finrank L U := by
    rw [← b.finrank,Module.finrank_mul_finrank]; rfl
  rw [e,Nat.mul_sub, ← b.finrank, Module.finrank_mul_finrank K L (J → L)]

end
end SliceDescent
