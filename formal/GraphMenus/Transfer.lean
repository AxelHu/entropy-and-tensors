import GraphMenus.Uniform

/-! Log costs of direct-sum menus. Neither multiplicativity nor
subadditivity of asymptotic circuit cost is assumed. -/
open Finset
namespace GraphMenus
variable {J : Type*} [Fintype J]

theorem menu_upper {C : (J → ℕ) → ℝ} {R L : ℝ}
    (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w, Upper (fun n => C (ray w n)) (R*size w))
    {D : ℕ → ℝ} {b : ℕ} (hb : 0 < b)
    (expand : ∀ n, ∃ v, size v = b*n ∧ D n ≤ n*L+C v) :
    Upper D (L+b*R) := by
  intro ε he
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨N,hN⟩ := uniform pos mono rays (div_pos he hb')
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨v,hv,hd⟩ := expand n
  have hm := hN (b*n) (le_trans hn (Nat.le_mul_of_pos_left _ hb)) v hv
  rw [Nat.cast_mul] at hm
  apply hd.trans
  have he' : (b:ℝ)*(n:ℝ)*(ε/b)=n*ε := by field_simp
  linarith

theorem menu_lower {C : (J → ℕ) → ℝ} {R : ℝ} {D : ℕ → ℝ}
    {b : ℕ} (hd : Upper D (b*R))
    (block : ∀ v, C (ray v b) ≤ D (size v))
    (v : J → ℕ) (hv : 0 < size v) :
    Upper (fun n => C (ray v (b*n))) (b*R*size v) := by
  intro ε he
  have hv' : (0:ℝ) < size v := by exact_mod_cast hv
  obtain ⟨N,hN⟩ := hd _ (div_pos he hv')
  refine ⟨N,fun n hn => ?_⟩
  have hm := block (ray v n)
  have ht : size (ray v n) = n*size v := by simp only [size,ray,← mul_sum]
  have hs : ray (ray v n) b = ray v (b*n) := by ext i; simp [ray,mul_assoc]
  rw [ht,hs] at hm
  have hu := hN _ (le_trans hn (Nat.le_mul_of_pos_right _ hv))
  rw [Nat.cast_mul] at hu
  apply hm.trans
  apply hu.trans
  have he' : (n:ℝ)*(size v:ℝ)*(ε/size v)=n*ε := by field_simp
  linarith

theorem choose_block {L R c ε : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ R)
    (he : 0 < ε) : ∃ m b : ℕ, 0 < m ∧ 0 < b ∧
    (m:ℝ)*c ≤ b ∧ L+b*R ≤ m*(c*R+ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((L+R)/ε))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have h : 0 < (m:ℝ)*c := mul_pos hm₁ (by linarith)
  have h₁ : (m:ℝ)*c ≤ (⌈(m:ℝ)*c⌉₊:ℝ) := Nat.le_ceil _
  have hb := lt_of_lt_of_le h h₁
  refine ⟨m,⌈(m:ℝ)*c⌉₊,by exact_mod_cast hm₁,by exact_mod_cast hb,h₁,?_⟩
  linarith only [(div_lt_iff₀ he).mp hm₂,
    mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h.le).le hp]

theorem menu_transfer {Φ : Type*} {C : (J → ℕ) → ℝ} {s : Φ → ℝ} {g : Φ → J → ℝ}
    {R L c X : ℝ} {D : ℕ → ℕ → ℝ}
    (hc : 1 ≤ c) (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w, Upper (fun n => C (ray w n)) (R*size w))
    (expand : ∀ b n, ∃ v, size v = b*n ∧ D b n ≤ n*L+C v)
    (test : ∀ φ, ∃ j, 0 ≤ g φ j ∧ s φ ≤ c*g φ j)
    (compare : ∀ m b : ℕ, 0 < m → 0 < b →
      (∀ φ, ∃ j, m*s φ ≤ b*g φ j) → ∀ r, Upper (D b) r → m*X ≤ r) :
    X ≤ c*R := by
  apply le_of_forall_sub_le
  intro ε he
  obtain ⟨m,b,hm,hb,hc',h⟩ := choose_block (L := L) hc pos he
  have htest : ∀ φ, ∃ j, m*s φ ≤ b*g φ j := by
    intro φ
    obtain ⟨j,hj,hj'⟩ := test φ
    refine ⟨j,(mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg m)).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' hj
  have hu := (compare m b hm hb htest _ (menu_upper pos mono rays hb (expand b))).trans h
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  linarith only [(mul_le_mul_iff_right₀ hm').mp hu]

end GraphMenus
