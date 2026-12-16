import RotationClouds.Numerators

/-! Exact coding and the Euclidean separation at each length. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma spin_inj (i : Bool) : Function.Injective (spin (k:=ℤ) i) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  cases i <;> simp only [spin,Prod.mk.injEq] <;> omega

lemma numerator_inj {u v : List Bool} (hl : u.length = v.length)
    (he : numerator u = numerator v) : u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons i u ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      obtain rfl := recover he
      exact congrArg (List.cons i) (ih (by simpa using hl) (spin_inj i he))

lemma second_unit (w : List Bool) : (residue (numerator w)).2.1 ≠ 0 := by
  rcases primitive w with h|h
  · rw [h]; decide
  · exact h.1

lemma lattice_sep {u v : Triple ℤ} (hn : u ≠ v) : 1 ≤ dist (lift u) (lift v) := by
  have h : (u.1-v.1)^2+(u.2.1-v.2.1)^2+(u.2.2-v.2.2)^2 ≥ (1:ℤ) := by
    rcases u with ⟨a,b,c⟩
    rcases v with ⟨x,y,z⟩
    simp at hn ⊢
    have ha := sq_nonneg (a-x)
    have hb := sq_nonneg (b-y)
    have hc := sq_nonneg (c-z)
    by_contra! h'
    have he : (a-x)^2=0 ∧ (b-y)^2=0 ∧ (c-z)^2=0 := by omega
    simp only [sq_eq_zero_iff,sub_eq_zero] at he
    exact hn he.1 he.2.1 he.2.2
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) dist_nonneg,dist_sq]
  change (1:ℝ)^2 ≤ (u.1-(v.1:ℝ))^2+(u.2.1-(v.2.1:ℝ))^2+(u.2.2-(v.2.2:ℝ))^2
  rw [one_pow]
  exact_mod_cast h

lemma scale_rot (i : Bool) (r : ℝ) (x : Space) :
    rot i (r • x) = r • rot i x := by
  ext j
  cases i <;> fin_cases j <;> simp [rot] <;> ring

lemma scale_spin (i : Bool) (u : Triple ℤ) :
    lift (spin i u) = (5:ℝ) • rot i (lift u) := by
  ext j
  cases i <;> fin_cases j <;> simp [rot,lift,spin] <;> ring

def orbit (w : List Bool) : Space := w.foldr rot north

lemma orbit_scale (w : List Bool) : lift (numerator w) = (5:ℝ)^w.length • orbit w := by
  induction w with
  | nil =>
    simp only [numerator,List.foldr_nil,List.length_nil,pow_zero,one_smul,orbit]
    ext j
    fin_cases j <;> simp [north,lift,seed]
  | cons i w ih =>
    change lift (spin i (numerator w)) = (5:ℝ)^((i::w).length) • rot i (orbit w)
    rw [scale_spin,ih,scale_rot,smul_smul,List.length_cons,pow_succ']

lemma orbit_inj_len {u v : List Bool} (hl : u.length = v.length)
    (he : orbit u = orbit v) : u = v := by
  apply numerator_inj hl
  by_contra hn
  have hh := lattice_sep hn
  rw [orbit_scale,orbit_scale,he,hl,dist_self] at hh
  norm_num at hh

lemma length_not_lt {u v : List Bool} (he : orbit u = orbit v) (hl : u.length < v.length) :
    False := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hl
  have e : lift (numerator v) = ((5:ℝ) * 5^n) • lift (numerator u) := by
    rw [orbit_scale,orbit_scale,he,smul_smul,hn,pow_add,pow_succ]
    congr 1
    ring
  have h₁ := congrArg (fun x : Space => x 1) e
  change ((numerator v).2.1:ℝ) = (5:ℝ) * 5^n * ((numerator u).2.1:ℝ) at h₁
  have hh : (numerator v).2.1 = (5:ℤ) * 5^n * (numerator u).2.1 := by exact_mod_cast h₁
  apply second_unit v
  change ((numerator v).2.1 : ZMod 5) = 0
  rw [hh]
  push_cast
  rw [show (5:ZMod 5) = 0 by decide, zero_mul,zero_mul]

lemma orbit_inj : Function.Injective orbit := by
  intro u v he
  exact orbit_inj_len (le_antisymm (le_of_not_gt (length_not_lt he.symm))
    (le_of_not_gt (length_not_lt he))) he

end RotationClouds
