import PolynomialSpectrum.Idempotent

/-! An almost-everywhere finite-alphabet polynomial relation is eventually exact. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] {A : Type} [Finite A]
  [AddCommGroup A] {d : ℕ} (u : Ultrafilter ℕ)

def sample (f : ∀ n, X n → A) (x : ∀ n, X n) : A :=
  (fixed u (fun n => f n (x n))).choose

omit [∀ n, AddCommGroup (X n)] [AddCommGroup A] in
lemma sample_eq (f : ∀ n, X n → A) (x : ∀ n, X n) :
    ∀ᶠ n in u, f n (x n) = sample u f x :=
  (fixed u (fun n => f n (x n))).choose_spec

lemma poly_sample {f : ∀ n, X n → A} (hf : ∀ n, Poly d (f n)) :
    Poly d (sample u f) := by
  induction d generalizing f with
  | zero =>
    rw [Poly]
    intro x y
    obtain ⟨n,hx,hy⟩ := ((sample_eq u f x).and (sample_eq u f y)).exists
    rw [←hx,←hy]
    exact (Poly.eq_1 (f n) ▸ hf n : ∀ x y, f n x = f n y) _ _
  | succ d ih =>
    apply poly_succ.mpr
    intro h
    let g := fun n => diff (f n) (h n)
    convert ih (f:=g) (fun n => poly_succ.mp (hf n) (h n)) using 1
    funext x
    obtain ⟨n,hx,hy,hg⟩ := ((sample_eq u f x).and
      ((sample_eq u f (x+h)).and (sample_eq u g x))).exists
    rw [diff,←hy,←hx,←hg]
    rfl

variable [∀ n, Fintype (X n)]

def fail (P : ∀ n, X n → Prop) (n : ℕ) : ℝ :=
  𝔼 x, if P n x then 0 else 1

lemma thick {P : ∀ n, X n → Prop} (h : Tendsto (fail P) u (𝓝 0))
    (F : Finset (∀ n, X n)) :
    ∃ b : ∀ n, X n, ∀ x ∈ F, ∀ᶠ n in u, P n (x n+b n) := by
  let f (n : ℕ) (z : X n) : ℝ := if P n z then 0 else 1
  have hn (n : ℕ) (z : X n) : 0 ≤ f n z := by unfold f;split <;> simp
  have hE (n : ℕ) : (𝔼 z, ∑ x ∈ F, f n (x n+z)) = F.card * fail P n := by
    rw [Finset.expect_sum_comm]
    have he (x : ∀ n, X n) : (𝔼 z, f n (x n+z)) = fail P n :=
      Fintype.expect_equiv (Equiv.addLeft (x n)) _ _ fun _ => rfl
    simp [he]
  have hl : Tendsto (fun n => (𝔼 z, ∑ x ∈ F, f n (x n+z))) u (𝓝 0) := by
    simp_rw [hE]
    simpa using (tendsto_const_nhds (x:=(F.card:ℝ))).mul h
  have he : ∀ᶠ n in u, ∃ z : X n, ∀ x ∈ F, P n (x n+z) := by
    filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with n hn'
    by_contra! hh
    refine hn'.not_ge (Finset.le_expect Finset.univ_nonempty ?_)
    intro z _
    obtain ⟨x,hx,hf⟩ := hh z
    exact le_trans (le_of_eq (by simp [f,hf])) (Finset.single_le_sum
      (f:=fun y => f n (y n+z)) (fun _ _ => hn _ _) hx)
  let b (n : ℕ) := if h : ∃ z : X n, ∀ x ∈ F, P n (x n+z) then h.choose else 0
  refine ⟨b,fun x hx => ?_⟩
  filter_upwards [he] with n h'
  rw [show b n = h'.choose by simp [b,h']]
  exact h'.choose_spec x hx

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

lemma exact_relation {f : ∀ n, X n → A} (hf : ∀ n, Poly d (f n))
    (P : A → Prop) (h : Tendsto (fail (fun n x => P (f n x))) u (𝓝 0)) :
    ∀ᶠ n in u, ∀ x, P (f n x) := by
  let S : Set (∀ n, X n) := {x | ∀ᶠ n in u, P (f n (x n))}
  by_contra! he
  let x (n : ℕ) := if hn : ∃ t, ¬P (f n t) then hn.choose else 0
  have hn : ∀ᶠ n in u, ¬P (f n (x n)) := by
    filter_upwards [he] with n hn
    rw [show x n = hn.choose by simp [x,hn]]
    exact hn.choose_spec
  have hp : ∀ F : Finset (∀ n, X n), ∃ b, ∀ z ∈ F, z+b+x ∈ S := by
    intro F
    obtain ⟨b,hb⟩ := thick u h F
    exact ⟨b-x, fun z hz => by rw [add_assoc,sub_add_cancel];exact hb z hz⟩
  obtain ⟨v,hv,ht⟩ := thick_idempotent (S:={y | y+x ∈ S}) hp
  obtain ⟨y,hy,hr⟩ := (ht.and (((poly_sample u hf).affine (AddMonoidHom.id _) x).recur hv)).exists
  change sample u f (y+x) = sample u f (0+x) at hr
  rw [zero_add] at hr
  obtain ⟨n,hp,hx,hy',hn'⟩ := ((show ∀ᶠ n in u, P (f n ((y+x) n)) from hy).and
    ((sample_eq u f x).and ((sample_eq u f (y+x)).and hn))).exists
  rw [hy',hr,←hx] at hp
  exact hn' hp

end PolynomialSpectrum
