import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Interval.Finset.Nat

/-! A directed Luzin gap, written as two graphs over the natural rows.
Each pair meets on bounded rows, but there is no separating colouring
modulo bounded rows. No continuum hypothesis. -/
namespace CountableCorner.Gap
open Cardinal Ordinal Filter Classical
noncomputable section

abbrev S : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev Prev (a : S) := {b : S // b < a}

theorem size : #S = ℵ₁ := Cardinal.mk_ord_toType _

instance (a : S) : Countable (Prev a) := by
  have h := Ordinal.typein_lt_type (fun x y : S => x < y) a
  rw [Ordinal.type_toType] at h
  have t := Cardinal.lt_ord.mp h
  rw [Ordinal.card_typein] at t
  exact Set.countable_coe_iff.mpr ((countable_iff_lt_aleph_one (Set.Iio a)).mpr t)

def key (a : S) : Prev a → ℕ := (Countable.exists_injective_nat (Prev a)).choose

lemma unique (a : S) : Function.Injective (key a) := (Countable.exists_injective_nat _).choose_spec

lemma bounded (a : S) (n : ℕ) :
    {b : Prev a | key a b ≤ n}.Finite :=
  Set.Finite.preimage (unique a).injOn (Set.finite_Iic n)

def step (a : S) (w : ∀ b : S, b < a → ℕ → ℕ) (n : ℕ) :=
  (bounded a n).toFinset.sup (fun b => w b.val b.property n) + 1

def height : S → ℕ → ℕ := wellFounded_lt.fix (C := fun _ : S => ℕ → ℕ) step

lemma separates (a : S) (b : Prev a) {n : ℕ} (hn : key a b ≤ n) :
    height b.val n < height a n := by
  conv_rhs => rw [height,WellFounded.fix_eq]
  apply Nat.lt_succ_of_le
  exact Finset.le_sup (f := fun c : Prev a => height c.val n)
    (show b ∈ (bounded a n).toFinset from (Set.Finite.mem_toFinset _).mpr hn)

lemma apart {a b : S} (n : a ≠ b) : ∀ᶠ k : ℕ in atTop, height a k ≠ height b k := by
  rcases lt_or_gt_of_ne n with l|l
  · exact (eventually_ge_atTop (key b ⟨a,l⟩)).mono fun _ e =>
      ne_of_lt (separates b ⟨a,l⟩ e)
  exact (eventually_ge_atTop (key a ⟨b,l⟩)).mono fun _ e =>
    ne_of_gt (separates a ⟨b,l⟩ e)

lemma room (a : S) (b : Prev a) :
    ∃ n ≥ key a b, ∀ c : Prev a, key a c < key a b → height b.val n ≠ height c.val n := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ c ∈ {c : Prev a | key a c ≤ key a b},
      key a c < key a b → height b.val n ≠ height c.val n := by
    apply (eventually_all_finite (bounded a (key a b))).mpr
    intro c _
    by_cases e : key a c < key a b
    · exact (apart (a := b.val) (b := c.val)
        (fun k => (ne_of_lt e) (congrArg _ (Subtype.ext k.symm)))).mono fun _ l _ => l
    simp [e]
  obtain ⟨n,k,p⟩ := ((eventually_ge_atTop (key a b)).and h).exists
  exact ⟨n,k,fun c e => p c (le_of_lt e) e⟩

def row (a : S) (b : Prev a) := (room a b).choose
def A (a : S) (n u : ℕ) := ∃ b : Prev a, row a b = n ∧ height b.val n = u
def B (b : S) (n u : ℕ) := height b n = u

theorem thin (a b : S) : ∀ᶠ n : ℕ in atTop, ∀ u, A a n u → ¬ B b n u := by
  rcases lt_or_ge b a with h|h
  · let c : Prev a := ⟨b,h⟩
    have q := ((bounded a (key a c)).image (row a)).bddAbove
    obtain ⟨k,hk⟩ := q
    filter_upwards [eventually_gt_atTop k] with n hn
    rintro u ⟨d,rfl,rfl⟩ t
    have r : key a c < key a d :=
      lt_of_not_ge fun l => not_lt.mpr (hk (Set.mem_image_of_mem _ l)) hn
    exact ((room a d).choose_spec.2 c r) (Eq.symm t)
  have f : ∀ᶠ n : ℕ in atTop, height a n ≤ height b n := by
    rcases h.eq_or_lt with v|v
    · simp [v]
    exact (eventually_ge_atTop (key b ⟨a,v⟩)).mono fun _ t => (separates b ⟨a,v⟩ t).le
  filter_upwards [f] with n hn
  rintro u ⟨d,rfl,rfl⟩ t
  exact (ne_of_lt (lt_of_lt_of_le (separates a d (room a d).choose_spec.1) hn)) (Eq.symm t)

end
end CountableCorner.Gap
