import LayerTree.Narrow

/-! Primary estimates glue without adding ranks across different primes. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Local (U : ∀ i, Submodule ℤ (X i)) (m : ℕ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, budget (K i) ≤ (1+tri m) * budget (U i)) ∧
    Uniform.{w} U K

lemma factor_pos (m : ℕ) : 0 ≤ 1 + tri m := by
  have h := tri_inc 0 m
  rw [zero_add,show tri 0 = 0 by simp [tri]] at h;linarith

lemma Controlled.pull (c : Controlled m U)
    {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] (f : ∀ i, Y i →ₗ[ℤ] X i) :
    Controlled m (fun i => (U i).comap (f i)) := by
  intro p hp
  obtain ⟨r,h,g⟩ := c p hp
  exact ⟨r,h,fun i => Narrow.pull (g i) (f i)⟩

lemma primary [∀ i, Finite (X i)] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (c : Controlled m U) : Local.{w} U m := by
  obtain ⟨r,h,g⟩ := c p hp
  have h₁ : (∑ i, dropP p (U i)) ≤ m := (Finset.sum_le_sum
    (fun i _ => Narrow.drop hp (g i))).trans h
  have cl : ClosedAt p 0 U := fun i => by simp
  obtain ⟨K,ku,b,s⟩ := rank_policy.{w} hp hX (fun _ => le_rfl) (n:=0) (by simp) cl h₁
  refine ⟨K,ku,?_,?_⟩
  · intro i
    have u := b i
    rw [zero_add,show tri 0 = 0 by simp [tri]] at u
    have v : cod p (K i) ≤ (1+tri m)*cod p (U i) := by linarith
    rw [cod,cod,←mul_div_assoc] at v
    exact (div_le_div_iff_of_pos_right (lg_pos hp)).mp v
  intro W _ T hz a y hy
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨t,d,h₀,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha p hp.ne_one
  rw [e] at hy ⊢
  have re : Ready T U p 0 Finset.univ y := by
    intro z h₂ _
    simpa using hz z (fun i => h₂ i (Finset.mem_univ i))
  have f := s.2 T y t (Nat.zero_le t) re (fun i _ =>
    coeff hp (hX i) h₀ ((qtest _).mpr (hy i)))
  rw [mul_comm,mul_smul,f,smul_zero]

variable {a b : ℕ}

lemma join [∀ i, Finite (X i)] (co : a.Coprime b) (kill : ∀ i, Kills (X i) (a*b))
    (ha : Local.{w} (fun i => LayerPacking.inside (U i) a) m)
    (hb : Local.{w} (fun i => LayerPacking.inside (U i) b) m) :
    Local.{w} U m := by
  obtain ⟨I,Iu,Ic,Ie⟩ := ha
  obtain ⟨J,Ju,Jc,Je⟩ := hb
  let K := fun i => (I i).comap (projection (kill i)) ⊓ (J i).comap (projection (kill i).flip)
  refine ⟨K,?_,?_,?_⟩
  · intro i z hz
    have h₁ : b • z ∈ U i := Iu i hz.1
    have h₂ : a • z ∈ U i := Ju i hz.2
    exact (Submodule.Quotient.mk_eq_zero _).mp (common_zero co.symm
      ((qtest (U i)).mpr h₁) ((qtest (U i)).mpr h₂))
  · intro i
    refine (combine_vol _ _ (I i) (J i)).trans ((add_le_add (Ic i) (Jc i)).trans ?_)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (torsion_size co (kill i) (U i)) (factor_pos m)
  intro W _ T hz r x hx
  exact common_zero (co.symm.pow (Fintype.card ι) (Fintype.card ι))
    (on_piece hz kill Ie r (fun i => (hx i).1))
    (on_piece hz (fun i => (kill i).flip) Je r (fun i => (hx i).2))

theorem finite (n : ℕ) (hn : 0 < n) :
    ∀ {X : ι → Type v} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
      {U : ∀ i, Submodule ℤ (X i)},
      (∀ i, Kills (X i) n) → Controlled m U →
      Local.{w} U m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ U k c
    by_cases h : n = 1
    · subst n
      exact primary Nat.prime_two (fun i => primary_trivial (k i)) c
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hr : r ≠ 0 := by
      intro e;apply hb;simpa [e,eq] using hd
    have h₁ : 0 < b := Nat.pos_of_ne_zero (fun h₀ => hn.ne' (by rw [eq,h₀,mul_zero]))
    have h₂ : b < n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hr hp.one_lt) h₁
    have co := (hp.coprime_iff_not_dvd.mpr hb).pow_left r
    rw [eq] at k
    exact join co k
      (primary hp (fun i => primary_tors (X i) p r)
        (c.pull (fun i => (tors (X i) (p^r)).subtype)))
      (ih b h₂ h₁ (fun i => killed_tors (X i) b)
        (c.pull (fun i => (tors (X i) b).subtype)))

end
end LayerTree
