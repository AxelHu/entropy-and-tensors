import GuardedDuality.Tickets

/-! # Dimension bounds on actual finite alphabets -/

namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

namespace Source
variable {G : Type} [Group G] [Finite G] (b : Source G)

def H (S : Finset Point) := Real.logb 128 (b.face S).index

def W (t : Ticket) := Real.logb 128 (b.width t)

def len (t : Ticket) := ⌊b.W t⌋₊

def letters (t : Ticket) := 128 ^ b.len t

def site : Option Point → Finset Point
  | some i => {i}
  | none => Finset.univ

def raw (m : Option Point) := ⌈b.H (site m)⌉₊ + 1

def marks (b : Source G) : Ticket → ℕ
  | .tag _ => 0
  | t => ⌈b.W t⌉₊

lemma index_nonneg (S) : 0 ≤ b.H S :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast b.positive S)

omit [Finite G] in
lemma zero : b.H ∅ = 0 := by simp [H,b.empty]

lemma small (t) : 0 ≤ b.W t :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast b.wide t)

lemma exact_width (t : Ticket) :
    b.W t = b.H t.aim - b.H t.ctx := by
  have h : (b.width t : ℝ) ≠ 0 := by exact_mod_cast (b.wide t).ne'
  have k : ((b.face t.ctx).index : ℝ) ≠ 0 := by exact_mod_cast (b.positive t.ctx).ne'
  rw [W,H,H,← b.area t,Nat.cast_mul,Real.logb_mul h k,add_sub_cancel_right]

omit [Finite G] in
lemma delta (t) : b.W t - 1 ≤ b.len t := by
  rw [len]
  linarith only [Nat.lt_floor_add_one (b.W t)]

lemma card_ok (t : Ticket) : b.letters t ≤ b.width t := by
  have p : (0 : ℝ) < b.width t := by exact_mod_cast b.wide t
  have u : (128 : ℝ) ^ b.len t ≤ b.width t := by
    rw [← Real.logb_le_logb (b := 128) (by norm_num) (by positivity) p,
      Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    exact Nat.floor_le (b.small t)
  unfold letters
  exact_mod_cast u

lemma room (n : ℕ) (h : 0 < n) :
    n ≤ (128:ℕ) ^ ⌈Real.logb 128 n⌉₊ := by
  have p : (0 : ℝ) < n := by exact_mod_cast h
  have u : (n : ℝ) ≤ (128:ℝ) ^ ⌈Real.logb 128 n⌉₊ := by
    rw [← Real.logb_le_logb (b := 128) (by norm_num) p (by positivity),
      Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    exact Nat.le_ceil _
  exact_mod_cast u

lemma biggest (S) : b.H S ≤ b.H Finset.univ := by
  have h := b.anti (Finset.subset_univ S)
  have t : (b.face S).index ≤ (b.face Finset.univ).index :=
    Nat.le_of_dvd (b.positive _) (Subgroup.index_dvd_of_le h)
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast b.positive S)
    (by exact_mod_cast t)

lemma cap_values (cap : b.H Finset.univ ≤ 2999800) (S) : ⌈b.H S⌉₊ ≤ 2999800 :=
  Nat.ceil_le.mpr (by norm_num; exact (b.biggest S).trans cap)

lemma cap_width (cap : b.H Finset.univ ≤ 2999800) (t) :
    ⌈b.W t⌉₊ ≤ 2999800 ∧ b.len t ≤ 2999800 := by
  have s : b.W t ≤ 2999800 := by
    rw [b.exact_width]
    exact (sub_le_self _ (b.index_nonneg _)).trans ((b.biggest _).trans cap)
  have r : ⌈b.W t⌉₊ ≤ 2999800 := Nat.ceil_le.mpr (by norm_num; exact s)
  exact ⟨r,(Nat.floor_le_ceil _).trans r⟩

lemma raw_cost : ((b.raw none : ℕ) : ℝ) + Fintype.card Ticket ≤ b.H Finset.univ + 128 - 1 := by
  simp only [raw,site,Nat.cast_add,Nat.cast_one,Ticket.count,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (b.index_nonneg Finset.univ)]

lemma tag_cost (i : Point) : (4:ℝ) + ((b.raw (some i) : ℝ) + Fintype.card Ticket) -
    b.len (.tag i) ≤ 128 := by
  simp only [raw,site,Nat.cast_add,Nat.cast_one,Ticket.count,Nat.cast_ofNat,len,b.exact_width,
    Ticket.aim,Ticket.ctx,b.zero,sub_zero]
  linarith only [Nat.ceil_lt_add_one (b.index_nonneg {i}),Nat.lt_floor_add_one (b.H {i})]

end Source
end
end GuardedDuality.Channel
