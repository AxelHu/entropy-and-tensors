import GroupCompression.Start

/-! The same index is added on both inputs. Only two new inputs cost two grades. -/
noncomputable section
namespace GroupCompression
variable {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
  {a z : L} {b y : M} {c w : N} {f : L → M → N}

structure Pairing (f : L → M → N) : Prop where
  left (x x' : L) (q : M) : f (x ⊔ x') q = f x q ⊔ f x' q
  right (x : L) (q q' : M) : f x (q ⊔ q') = f x q ⊔ f x q'

lemma Pairing.mono (e : Pairing f) {u v : L} {r s : M} (h : u ≤ v) (k : r ≤ s) :
    f u r ≤ f v s := by
  have h1 := e.left u v r
  have h2 := e.right v r s
  rw [sup_eq_right.mpr h] at h1
  rw [sup_eq_right.mpr k] at h2
  exact (sup_eq_right.mp h1.symm).trans (sup_eq_right.mp h2.symm)

def Covers (f : L → M → N) (F : Flag z a) (G : Flag y b) (H : Flag w c) : Prop :=
  ∀ j k, f (F.f j) (G.f k) ≤ H.f (j+k)

lemma covers_init (e : Pairing f) (h₁ : z ≤ a) (h₂ : y ≤ b) (h₃ : w ≤ c)
    (u : f a b = c) (v : f z b = w) (x : f a y = w) :
    Covers f (Flag.init h₁) (Flag.init h₂) (Flag.init h₃) := by
  rintro (_|j) (_|k)
  · exact u.le
  · exact x.le
  · exact v.le
  · exact (e.mono le_rfl h₂).trans_eq v

variable {F : Flag z a} {G : Flag y b} {H : Flag w c}

lemma Covers.step (p : Covers f F G H) (e : Pairing f) (X : L) (Y : M) :
    Covers f (F.add X) (G.add Y) ((H.add (f X Y)).add c) := by
  rintro (_|j) (_|k)
  · exact p 0 0
  · rw [zero_add, Flag.step_top, Flag.step,e.right]
    apply sup_le
    · exact (p 0 (k+1)).trans ((H.anti (by omega : k ≤ 0 + (k+1))).trans (H.equiv _ _))
    · exact (e.mono le_rfl inf_le_left).trans ((p 0 k).trans
        ((H.anti (by omega : k ≤ 0 + k)).trans (H.equiv _ _)))
  · rw [add_zero, Flag.step_top, Flag.step,e.left]
    apply sup_le
    · exact (p (j+1) 0).trans ((H.anti (by omega : j ≤ j+1+0)).trans (H.equiv _ _))
    · exact (e.mono inf_le_left le_rfl).trans ((p j 0).trans (H.equiv _ _))
  · rw [show j+1+(k+1) = j+k+1+1 by omega, Flag.step_top,
      F.step X,G.step Y,e.left,e.right,e.right]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact (p (j+1) (k+1)).trans ((H.anti (by omega : j+k+1 ≤ j+1+(k+1))).trans (H.equiv _ _))
    · exact (e.mono le_rfl inf_le_left).trans ((p (j+1) k).trans
        ((H.anti (by omega : j+k+1 ≤ j+1+k)).trans (H.equiv _ _)))
    · exact (e.mono inf_le_left le_rfl).trans ((p j (k+1)).trans (H.equiv _ _))
    · exact (le_inf ((e.mono inf_le_left inf_le_left).trans (p j k))
        (e.mono inf_le_right inf_le_right)).trans (H.lower _ _)

lemma Covers.start (p : Covers f F G H) (u : f a b = c) {j k : ℕ}
    (h : F.f j = a) (r : G.f k = b) : H.f (j+k) = c := by
  have e := p j k
  rw [h,r,u] at e
  exact le_antisymm (H.hi _) e

lemma pass_cost (H : Flag w c) (s : Scale N) {X : N} (hx : w ≤ X) (hy : X ≤ c) :
    ((H.add X).add c).area s 1 = H.area s 1 + (s.w c - s.w w) + (s.w X - s.w w) := by
  rw [Flag.increment _ _ _ _ H.bounds le_rfl,Flag.increment _ _ _ _ hx hy]
  simp only [Flag.charge, one_pow, one_mul, sub_self, zero_mul, add_zero]
  ring

end GroupCompression
