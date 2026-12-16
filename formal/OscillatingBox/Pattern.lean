import OscillatingBox.System

/-! Stopping a two-symbol pattern at its peak budget. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Pattern := List Bool

def kind : Letter → Bool
  | .inl _ => false
  | .inr _ => true

def patt (w : List Letter) : Pattern := w.map kind

def ax (i : Bool) : ℕ := if i then 1 else 2
def byv (i : Bool) : ℕ := if i then 24 else 1
def a (w : Pattern) : ℕ := (w.map ax).sum
def b (w : Pattern) : ℕ := (w.map byv).sum
def q (w : Pattern) : ℕ := (w.map Bool.toNat).sum

@[simp] lemma a_nil : a [] = 0 := rfl
@[simp] lemma b_nil : b [] = 0 := rfl
@[simp] lemma q_nil : q [] = 0 := rfl
@[simp] lemma a_cons (i : Bool) (w : Pattern) : a (i::w) = ax i + a w := by simp [a]
@[simp] lemma b_cons (i : Bool) (w : Pattern) : b (i::w) = byv i + b w := by simp [b]
@[simp] lemma q_cons (i : Bool) (w : Pattern) : q (i::w) = i.toNat + q w := by simp [q]
@[simp] lemma a_app (v z : Pattern) : a (v++z) = a v + a z := by simp [a]
@[simp] lemma b_app (v z : Pattern) : b (v++z) = b v + b z := by simp [b]
@[simp] lemma q_app (v z : Pattern) : q (v++z) = q v + q z := by simp [q]

def D : Pattern → ℕ
  | [] => 0
  | i::w => max (ax i + D w) (byv i + b w)

def M (w : Pattern) : ℕ := D w - b w

lemma length_le_b (w : Pattern) : w.length ≤ b w := by
  induction w with
  | nil => simp
  | cons i w ih => cases i <;> simp [byv] <;> omega

lemma b_le_D (w : Pattern) : b w ≤ D w := by
  cases w with
  | nil => simp [D]
  | cons i w => exact (b_cons i w).le.trans (le_max_right _ _)

lemma a_le_D (w : Pattern) : a w ≤ D w := by
  induction w with
  | nil => simp [D]
  | cons i w ih =>
    rw [a_cons,D]
    exact (Nat.add_le_add_left ih _).trans (le_max_left _ _)

lemma D_split (w : Pattern) : ∃ v z : Pattern, w = v++z ∧ D w = a v + b z := by
  induction w with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons i w ih =>
    rw [D]
    rcases le_total (ax i + D w) (byv i + b w) with h|h
    · exact ⟨[],i::w,rfl,by rw [max_eq_right h]; simp⟩
    · obtain ⟨v,z,rfl,hv⟩ := ih
      exact ⟨i::v,z,rfl,by rw [max_eq_left h,hv,a_cons,Nat.add_assoc]⟩

lemma b_plus_M (w : Pattern) : b w + M w = D w := Nat.add_sub_of_le (b_le_D w)

lemma D_snoc (w : Pattern) (i : Bool) :
    D (w++[i]) = max (D w + byv i) (a w + ax i) := by
  induction w with
  | nil => simp [D,max_comm]
  | cons j w ih =>
    rw [List.cons_append,D,ih,D,a_cons,b_app,b_cons,b_nil]
    omega

lemma D_change (w : Pattern) (i : Bool) :
    D w + 1 ≤ D (w++[i]) ∧ D (w++[i]) ≤ D w + 24 := by
  have h := a_le_D w
  rw [D_snoc]
  cases i <;> simp [ax,byv] <;> omega

def good (n : ℕ) (w : Pattern) : Prop := n ≤ D w ∧ D w ≤ n+24 ∧ w.length ≤ n

lemma reach (n k : ℕ) (w : Pattern) (h : w.length + k ≤ n)
    (h' : D w + k ≥ n) (h'' : D w ≤ n+24) (u : Pattern) (hu : k ≤ u.length) :
    ∃ v z : Pattern, u = v++z ∧ good n (w++v) := by
  induction k generalizing u w with
  | zero => exact ⟨[],u,rfl,by simp only [good,List.append_nil]; omega⟩
  | succ k ih =>
    by_cases hh : n ≤ D w
    · exact ⟨[],u,rfl,by simp only [good,List.append_nil]; omega⟩
    cases u with
    | nil => simp at hu
    | cons i u =>
      have hd := D_change w i
      obtain ⟨v,z,rfl,hv⟩ := ih (w++[i]) (by simp; omega) (by omega) (by omega)
        u (by simpa using hu)
      exact ⟨i::v,z,rfl,by simpa using hv⟩

end OscillatingBox
