import BiasSpectrum.Lift

/-! Pullback and descent under finite surjective changes of every input. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section


open scoped Classical
variable {κ A B : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A] [AddCommGroup B]
  {X Y : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
  {s : Slot κ} {f : (∀ i, X i) → A}

theorem law_surjection [Fintype A] [Fintype B] (π : A →+ B) (hπ : Function.Surjective π) :
    law π = independent := by
  funext χ
  by_cases h : χ = 0
  · simp [h,law_zero,independent_apply]
  rw [independent_apply,if_neg h]
  have hn : χ.compAddMonoidHom π ≠ 0 := by
    intro he;apply h;ext x
    obtain ⟨a,rfl⟩ := hπ x
    exact DFunLike.congr_fun he a
  exact AddChar.expect_eq_zero_iff_ne_zero.mpr hn

theorem law_pullback {C : Type} [AddCommGroup C] [Fintype A] [Fintype B]
    (π : A →+ B) (hπ : Function.Surjective π) (g : B → C) :
    law (fun x => g (π x)) = law g := by
  rw [←transport_law,law_surjection π hπ]
  exact transport_law g id

omit [Fintype κ] in
lemma Atom.map (hf : Atom s f) (π : A →+ B) : Atom s (fun x => π (f x)) := by
  constructor
  · intro i hi x y z
    simp only [hf.1 _ hi x y z,map_add]
  · intro i hi x y
    simp only [hf.2 _ hi x y]

def push (d : ∀ i, X i →+ Y i) : (∀ i, X i) →+ (∀ i, Y i) where
  toFun x := fun i => d i (x i)
  map_zero' := by funext i;simp
  map_add' x y := by funext i;simp

variable {d : ∀ i, X i →+ Y i} {g : (∀ i, Y i) → A}

omit [DecidableEq κ] [Fintype κ] in
lemma push_surjective (hd : ∀ i, Function.Surjective (d i)) : Function.Surjective (push d) := by
  intro y
  choose x hx using fun i => hd i (y i)
  exact ⟨x,funext hx⟩

omit [Fintype κ] in
lemma push_input (d : ∀ i, X i →+ Y i) (i : κ) (x y : ∀ i, X i) :
    push d (input i x y) = input i (push d x) (push d y) := by
  funext j
  by_cases h : i = j <;> simp [input,h,push]

omit [Fintype κ] in
lemma Atom.pull (hg : Atom s g) (d : ∀ i, X i →+ Y i) : Atom s (fun x => g (push d x)) := by
  constructor
  · intro i hi x y z
    simp only [push_input,map_add,hg.1 i hi _ _ _]
  · intro i hi x y
    simp only [push_input,hg.2 i hi]

omit [Fintype κ] in
lemma Atom.factor (hf : Atom s f) (hd : ∀ i, Function.Surjective (d i))
    (he : ∀ x y, push d x = push d y → f x = f y) :
    ∃ g : (∀ i, Y i) → A, Atom s g ∧ ∀ x, g (push d x) = f x := by
  let q := Function.surjInv (push_surjective hd)
  let g := fun y => f (q y)
  have hh : ∀ x, g (push d x) = f x := fun x =>
    he _ x (Function.surjInv_eq (push_surjective hd) _)
  refine ⟨g,⟨?_,?_⟩,hh⟩
  · intro i hi x y z
    obtain ⟨x,rfl⟩ := push_surjective hd x
    obtain ⟨y,rfl⟩ := push_surjective hd y
    obtain ⟨z,rfl⟩ := push_surjective hd z
    rw [←map_add,←push_input,←push_input,←push_input,hh,hh,hh,hf.1 i hi]
  · intro i hi x y
    obtain ⟨x,rfl⟩ := push_surjective hd x
    obtain ⟨y,rfl⟩ := push_surjective hd y
    rw [←push_input,hh,hh,hf.2 i hi]

namespace Free
variable {N p : ℕ} {n : κ → ℕ}

def reduce (hp : p ∣ N) (n : κ → ℕ) (i : κ) : Source N n i →+ Source p n i where
  toFun a j := ZMod.castHom hp _ (a j)
  map_zero' := by funext j;simp
  map_add' a b := by funext j;exact map_add (ZMod.castHom hp (ZMod p)) (a j) (b j)

omit [Fintype κ] [DecidableEq κ] in
lemma reduce_surjective (hp : p ∣ N) (n : κ → ℕ) (i : κ) :
    Function.Surjective (reduce hp n i) := by
  intro a
  choose b hb using fun j => ZMod.castHom_surjective hp (a j)
  exact ⟨b,funext hb⟩

lemma same_value_general [NeZero N] (hp : p ∣ N) {t : Finset κ} {u : Data N n → A}
    (ann : ∀ z : A, p • z = 0)
    (hu : Multi t u) {x y : Data N n} (he : push (reduce hp n) x = push (reduce hp n) y) :
    u x = u y := by
  letI := AddCommGroup.zmodModule ann
  have ann' : ∀ z : A, N • z = 0 := by
    intro z
    obtain ⟨k,e⟩ := hp
    rw [e,mul_comm,mul_smul,ann,smul_zero]
  letI := AddCommGroup.zmodModule ann'
  have hs : ∀ (a : ZMod N) (z : A), a • z = ZMod.castHom hp (ZMod p) a • z := by
    intro a z
    conv_lhs => rw [←ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    conv_rhs => rw [←ZMod.natCast_zmod_val a,map_natCast,Nat.cast_smul_eq_nsmul]
  induction t using Finset.induction_on generalizing u with
  | empty => exact (constant hu x).trans (constant hu y).symm
  | @insert i t hi ih =>
    rw [expansion (hu.1 i (Finset.mem_insert_self _ _)) x,
      expansion (hu.1 i (Finset.mem_insert_self _ _)) y]
    apply Finset.sum_congr rfl
    intro j _
    have hj : ZMod.castHom hp (ZMod p) (x i j) = ZMod.castHom hp (ZMod p) (y i j) :=
      congrFun (congrFun he i) j
    rw [hs,hs,hj,ih (freeze hi hu (unit N n i j))]

lemma same_value [NeZero N] (hp : p ∣ N) {t : Finset κ} {u : Data N n → ZMod p}
    (hu : Multi t u) {x y : Data N n} (he : push (reduce hp n) x = push (reduce hp n) y) :
    u x = u y := by
  exact same_value_general hp (ZModModule.char_nsmul_eq_zero p) hu he

end Free
#print axioms Free.same_value

end
end BiasSpectrum
