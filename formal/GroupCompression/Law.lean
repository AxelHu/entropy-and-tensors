import GroupCompression.Optimize

/-! A full binary tree means an outer word: its leaves are independent slots. -/
noncomputable section
namespace GroupCompression

inductive Word
  | slot : Word
  | node : Word → Word → Word

namespace Word
def degree : Word → ℕ
  | slot => 1
  | node e h => e.degree + h.degree

lemma positive (e : Word) : 0 < e.degree := by
  induction e with
  | slot => exact Nat.zero_lt_one
  | node e h ie ih => exact add_pos ie ih

variable {L I : Type*} [Lattice L] {f : L → L → L}

def val (f : L → L → L) (u : L) : Word → L
  | slot => u
  | node e h => f (e.val f u) (h.val f u)

lemma mono (e : Word) (hf : Pairing f) {u v : L} (h : u ≤ v) :
    e.val f u ≤ e.val f v := by
  induction e with
  | slot => exact h
  | node _ _ a b => exact hf.mono a b

variable [Finite L] [Finite I] [Nonempty I] {s : Scale L} {X : I → L} {z u : L} {r : ℝ}
lemma propagate (e : Word) (hf : Pairing f) (hl : ∀ x, f z x = z)
    (hr : ∀ x, f x z = z) (h : Wide s z u X r) :
    Wide s z (e.val f u) (fun i => e.val f (X i)) (r*e.degree - e.degree + 1) := by
  induction e with
  | slot => simpa only [degree,val,Nat.cast_one,mul_one,sub_add_cancel] using h
  | node a b ha hb =>
    have w := pair_wide s hf rfl (hl _) (hr _) (hl _) ha hb
    rw [degree, Nat.cast_add, show r*((a.degree : ℝ)+b.degree) - (a.degree + b.degree : ℝ) + 1 =
      r*a.degree - a.degree + 1 + (r*b.degree - b.degree + 1) - 1 by ring]
    exact w

lemma vanish (e : Word) (hf : Pairing f) (hl : ∀ x, f z x = z)
    (hr : ∀ x, f x z = z) (h : Wide s z u X r)
    (hw : (e.degree : ℝ)-1 < r*e.degree) (hX : ∀ i, e.val f (X i) = z) :
    e.val f u = z := by
  have p := e.propagate hf hl hr h
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : z ≤ e.val f u := (hX i).symm.le.trans (p.1 i).2
  have hx := p.2 z le_rfl he
  simp_rw [hX,inf_idem,sub_self,avg_const] at hx
  exact (he.eq_or_lt.resolve_right (fun u' =>
    hx.not_gt (mul_pos (by linarith) (sub_pos.mpr (s.strict u'))))).symm

lemma optimized (e : Word) (hf : Pairing f) (hl : ∀ x, f z x = z)
    (hr : ∀ x, f x z = z) (hz : z ≤ u) (hx : ∀ i, z ≤ X i)
    (hX : ∀ i, e.val f (X i) = z) (opt : Best (score s X e.degree) u) :
    e.val f u = z := by
  obtain ⟨r,h,p⟩ := Wide.rate hz hx (fun _ _ q => opt.strict q)
  refine e.vanish hf hl hr p h (fun i => ?_)
  exact le_antisymm ((e.mono hf inf_le_right).trans_eq (hX i))
    ((e.propagate hf hl hr p).1 i).1

end Word
end GroupCompression
