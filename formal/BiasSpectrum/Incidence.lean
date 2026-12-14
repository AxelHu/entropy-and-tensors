import BiasSpectrum.Model

/-! Incidence-compatible changes of coordinates and singleton images. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

variable {κ : Type*} [DecidableEq κ] {A : Type*} [AddCommGroup A]
  {X : κ → Type*} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type*} [∀ s, AddCommGroup (H s)]

variable {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable {s : Slot κ} {f : (∀ i, X i) → A}
  {J : Slot κ → Type*} [∀ s, AddCommGroup (J s)]

lemma Atom.sub {g : (∀ i, X i) → A} (hf : Atom s f) (hg : Atom s g) :
    Atom s (fun x => f x - g x) := by
  constructor
  · intro i hi x y z
    dsimp only
    rw [hf.1 i hi x y z,hg.1 i hi x y z]
    abel
  · intro i hi x y
    dsimp only
    rw [hf.2 _ hi,hg.2 _ hi]

lemma Atom.pair {B : Type*} [AddCommGroup B] {g : (∀ i, X i) → B}
    (hf : Atom s f) (hg : Atom s g) : Atom s (fun x => (f x,g x)) := by
  exact ⟨fun i hi x y z => Prod.ext (hf.1 i hi x y z) (hg.1 i hi x y z),
    fun i hi x y => Prod.ext (hf.2 _ hi x y) (hg.2 _ hi x y)⟩

lemma Atom.support [Fintype κ] (hf : Atom s f) {x y : ∀ i, X i}
    (h : ∀ i ∈ s.val, x i = y i) : f x = f y := by
  let v := fun (a : Finset κ) (i : κ) => if i ∈ a then y i else x i
  have H : ∀ a : Finset κ, f (v a) = f x := by
    intro a
    induction a using Finset.induction_on with
    | empty => simp [v]
    | @insert i a _ ih =>
      rw [← ih]
      by_cases hi : i ∈ s.val
      · congr 1
        funext j
        by_cases hj : j = i
        · subst j;simp [v,h i hi]
        · simp [v,hj]
      · have e : v (insert i a) = input i (v a) y := by
          funext j
          by_cases hj : i = j
          · subst j;simp [v,input]
          · simp [v,input,hj,Ne.symm hj]
        rw [e,hf.2 i hi]
  have e : v Finset.univ = y := by funext i;simp [v]
  exact (e ▸ H Finset.univ).symm

lemma Atom.singleton [Fintype κ] (hf : Atom s f) (hs : s.val.card = 1) :
    ∀ x y, f (x+y) = f x + f y := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  have h : ∀ x, f (input i 0 x) = f x := by
    intro x
    apply hf.support
    intro j hj
    rw [hi,Finset.mem_singleton] at hj
    subst j
    simp [input]
  intro x y
  simpa only [h] using hf.1 i (by rw [hi];simp) 0 x y

lemma Atom.test_image [Fintype κ] [∀ i, Fintype (X i)] (hf : Atom s f)
    (hs : s.val.card = 1) (hon : Function.Surjective f) (χ : AddChar A ℂ) (hne : χ ≠ 0) :
    bias χ f = 0 := by
  have h : χ.compAddMonoidHom (packHom f (hf.singleton hs)) ≠ 0 := by
    intro e
    apply hne
    ext a
    obtain ⟨x,rfl⟩ := hon a
    exact DFunLike.congr_fun e x
  exact norm_eq_zero.mpr (AddChar.expect_eq_zero_iff_ne_zero.mpr h)

/-- A substitution on atom variables is legitimate if coordinates
incident with i are additive in its new block, and the others ignore it. -/
def Respect (s : Slot κ) (g : (∀ t, J t) → A) : Prop :=
  (∀ i ∈ s.val, LinearAt (incident i) g) ∧
  (∀ i ∉ s.val, ∀ x y, g (incident i x y) = g x)

def Compatible (D : (∀ t, J t) → (∀ s, H s)) : Prop :=
  ∀ s, Respect s (fun x => D x s)

lemma Form.change {D : (∀ t, J t) → (∀ s, H s)} (hp : Form P)
    (hD : Compatible D) : Form (fun x => P (D x)) := by
  intro i x y z
  let a := fun u => D (incident i x u)
  have he : incident i (a y) (a y + a z) = a (y+z) := by
    funext s
    by_cases h : i ∈ s.val
    · exact (if_pos h).trans ((hD s).1 _ h x y z).symm
    · simp only [incident,h,if_false,a,(hD s).2 _ h]
  have h₁ : incident i (a y) (a y) = a y := by funext;simp [incident]
  have h₂ : incident i (a y) (a z) = a z := by
    funext s
    by_cases h : i ∈ s.val
    · exact if_pos h
    · simp only [incident,h,if_false,a,(hD s).2 _ h]
  have hh := hp i (a y) (a y) (a z)
  rw [he,h₁,h₂] at hh
  exact hh

lemma Respect.add {g h : (∀ t, J t) → A} (hg : Respect s g) (hh : Respect s h) :
    Respect s (fun x => g x + h x) := by
  constructor
  · intro i hi x y z
    dsimp only
    rw [hg.1 _ hi x y z,hh.1 _ hi x y z];abel
  · intro i hi x y
    dsimp only
    rw [hg.2 _ hi,hh.2 _ hi]

lemma Respect.proj (s : Slot κ) {B : Type*} [AddCommGroup B] (g : J s →+ B) :
    Respect s (fun x : ∀ t, J t => g (x s)) := by
  constructor
  · intro i hi x y z; simp [incident,hi]
  · intro i hi x y;simp [incident,hi]

lemma Respect.substitute {g : (∀ s, H s) → A} (hg : Respect s g) (hf : Realizes F) :
    Atom s (fun x => g (assemble F x)) := by
  constructor
  · intro i hi
    have h : LinearAt (incident i) g := hg.1 i hi
    intro x y z
    let a := fun u => assemble F (input i x u)
    have he : incident i (a y) (a y + a z) = a (y+z) := by
      funext t
      by_cases h : i ∈ t.val
      · exact (if_pos h).trans ((hf t).1 _ h x y z).symm
      · simp only [incident,h,if_false,a,assemble,(hf t).2 _ h]
    have h₁ : incident i (a y) (a y) = a y := by funext;simp [incident]
    have h₂ : incident i (a y) (a z) = a z := by
      funext t
      by_cases h : i ∈ t.val
      · exact if_pos h
      · simp only [incident,h,if_false,a,assemble,(hf t).2 _ h]
    have hh := h (a y) (a y) (a z)
    rw [he,h₁,h₂] at hh
    exact hh
  · intro i hi x y
    have he : incident i (assemble F x) (assemble F (input i x y)) = assemble F (input i x y) := by
      funext t
      by_cases h : i ∈ t.val
      · exact if_pos h
      · simp only [incident,h,if_false,assemble,(hf t).2 _ h]
    simpa only [he] using hg.2 _ hi (assemble F x) (assemble F (input i x y))

end
end BiasSpectrum
