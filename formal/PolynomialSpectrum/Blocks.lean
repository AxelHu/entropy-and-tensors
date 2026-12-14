import PolynomialSpectrum.Joint

/-! A telescoping argument: multilinear maps have the expected additive degree. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)] {f : (∀ i, X i) → A}

lemma block_sum (h : ∀ i, X i) : ∑ i, input i 0 h = h := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [input]
  · intro i _ hi
    simp [input,hi]
  · simp

lemma telescope (D : ((∀ i, X i) → A) → Prop) (h₀ : D (fun _ => 0))
    (ha : ∀ f g, D f → D g → D (fun x => f x + g x))
    (ht : ∀ f, D f → ∀ a, D (fun x => f (x+a))) (h : ∀ i, X i)
    (hb : ∀ i, D (diff f (input i 0 h))) : D (diff f h) := by
  suffices ∀ s : Finset κ, D (diff f (∑ i ∈ s, input i 0 h)) by
    simpa only [block_sum] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    convert h₀ using 1
    funext x
    simp [diff]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    convert ha _ _ (ht _ ih (input i 0 h)) (hb i) using 1
    funext x
    simp only [diff,add_assoc,sub_add_sub_cancel]

omit [Fintype κ] in
lemma cut_block (i : κ) (h : ∀ i, X i) :
    diff f (input i 0 h) = fun x => f (input i x (x+h)) - f x := by
  funext x
  have he : x + input i 0 h = input i x (x+h) := by
    funext j
    by_cases hj : i = j <;> simp [input,hj]
  rw [diff,he]

lemma by_blocks (s : Finset κ) (hl : ∀ i ∈ s, LinearAt (input i) f)
    (hz : ∀ i ∉ s, ∀ x y, f (input i x y) = f x) : Poly s.card f := by
  induction eqN : s.card generalizing s f with
  | zero =>
    rw [Poly]
    intro x y
    have h : ∀ z, diff f (x-y) z = 0 := by
      apply telescope (D:=fun g => ∀ z, g z = 0) (fun _ => rfl)
        (fun _ _ h k z => by dsimp only at *;rw [h,k,add_zero]) (fun _ h _ z => h _)
      intro i z
      rw [cut_block]
      dsimp only
      rw [hz i (by simp [Finset.card_eq_zero.mp eqN]),sub_self]
    simpa [diff] using sub_eq_zero.mp (h y)
  | succ n ih =>
    apply poly_succ.mpr
    intro h
    apply telescope (D:=Poly n) (poly_const _ _) (fun _ _ ha hb => ha.add hb)
      (fun _ ha a => ha.affine (AddMonoidHom.id _) a)
    intro i
    rw [cut_block]
    by_cases hi : i ∈ s
    · have e : (fun x => f (input i x (x+h)) - f x) = fun x => f (input i x h) := by
        funext x
        rw [hl i hi,show input i x x = x by funext j;simp [input],add_sub_cancel_left]
      rw [e]
      have hs : (s.erase i).card = n := by rw [Finset.card_erase_of_mem hi,‹s.card = n+1›];omega
      have hc (j : κ) (hj : j ≠ i) (x y : ∀ i, X i) :
          input i (input j x y) h = input j (input i x h) y := by
        funext k
        by_cases h' : i = k
        · subst k;simp [input,hj]
        · simp [input,h']
      apply ih (s.erase i) _ _ hs
      · intro j hj x y z
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        dsimp only
        rw [hc j hne,hc j hne,hc j hne,hl j hj]
      · intro j hj x y
        dsimp only
        by_cases hji : j = i
        · subst j;congr 1;funext k;by_cases h' : i = k <;> simp [input,h']
        rw [hc j hji,hz j (by simpa [hji] using hj)]
    · simp only [hz i hi,sub_self]
      exact poly_const _ _

theorem multilinear (h : ∀ i, LinearAt (input i) f) : Poly (Fintype.card κ) f := by
  rw [← Finset.card_univ]
  exact by_blocks _ (fun i _ => h i) (by simp)

end PolynomialSpectrum
