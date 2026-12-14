import PolarSigns.Flag

/-!
Both an arrow and its adjoint preserve the standard flag. The
superdiagonal then ties all diagonal maps, and every higher
coefficient is visible even for rectangular intertwiners.
-/
namespace PolarSigns
variable {n : ℕ} {A D T : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup T]

def Adj (B : A →+ A →+ T) (C : D →+ D →+ T)
    (f : Vec n A →+ Vec n D) (g : Vec n D →+ Vec n A) :=
  ∀ x y, ∑ i, C (f x i) (y i) = ∑ i, B (x i) (g y i)

theorem diag_entry {N : Coeff n A} {M : Coeff n D}
    {f : Vec n A →+ Vec n D} {g : Vec n D →+ Vec n A}
    {B : A →+ A →+ T} {C : D →+ D →+ T} (nd : Function.Injective C)
    (h : Framed N) (k : Framed M) (hf : Inter N M f) (hg : Inter M N g)
    (ad : Adj B C f g) (i j : Fin n) (hne : i ≠ j) (a : A) :
    f (Pi.single j a) i = 0 := by
  rcases lt_or_gt_of_ne hne with lt|gt
  · apply nd
    ext d
    have q := ad (Pi.single j a) (Pi.single i d)
    rw [Finset.sum_eq_single i,Finset.sum_eq_single j] at q
    · simpa [upper_entry k h hg j i lt d] using q
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht,map_zero]; rfl
    · simp
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht,map_zero]
    · simp
  · exact upper_entry h k hf i j gt a

def block (f : Vec n A →+ Vec n D) (i : Fin n) : A →+ D where
  toFun x := f (Pi.single i x) i
  map_zero' := by simp
  map_add' := by intro x y; simp [Pi.single_add]

theorem entrywise {f : Vec n A →+ Vec n D}
    (diag : ∀ i j : Fin n, i ≠ j → ∀ a, f (Pi.single j a) i = 0)
    (x : Vec n A) (i : Fin n) : f x i = block f i (x i) := by
  have eq : x = ∑ j, (Pi.single j (x j) : Vec n A) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [eq,map_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hj; exact diag _ _ (Ne.symm hj) _
  · simp

theorem ties {N : Coeff n A} {M : Coeff n D} {f : Vec n A →+ Vec n D}
    (hf : Inter N M f) (h : ∀ x i, f x i = block f i (x i)) (i j : Fin n) (a : A) :
    block f i (N i j a) = M i j (block f j a) := by
  have aux : f (Pi.single j a) = Pi.single j (block f j a) := by
    funext t
    rw [h]
    by_cases ht : t = j
    · subst t; simp
    · rw [Pi.single_eq_of_ne ht,Pi.single_eq_of_ne ht,map_zero]
  have eq := congrFun (hf (Pi.single j a)) i
  rw [h,act_single,aux,act_single] at eq
  exact eq

theorem recover [NeZero n] {N : Coeff n A} {M : Coeff n D}
    {f : Vec n A →+ Vec n D} {g : Vec n D →+ Vec n A}
    {B : A →+ A →+ T} {C : D →+ D →+ T} (nd : Function.Injective C)
    (h : Framed N) (k : Framed M) (hf : Inter N M f) (hg : Inter M N g)
    (ad : Adj B C f g) :
    ∃ p : A →+ D, (∀ x i, f x i = p (x i)) ∧ ∀ i j x, p (N i j x) = M i j (p x) := by
  have ew := entrywise (diag_entry nd h k hf hg ad)
  have hw := ties hf ew
  have ch (i : Fin n) : block f i = block f 0 := by
    rcases i with ⟨i,hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      have hn : i < n := by omega
      let r : Fin n := ⟨i,hn⟩
      let s : Fin n := ⟨i+1,hi⟩
      refine Eq.trans ?_ (ih hn)
      ext x
      have eq := hw r s x
      rw [h.super _ _ rfl,k.super _ _ rfl] at eq
      exact eq.symm
  refine ⟨block f 0,fun x i => by rw [ew,ch],?_⟩
  exact fun i j x => by simpa only [ch] using hw i j x

theorem encode {N : Coeff n A} {M : Coeff n D} (f : Vec n A →+ Vec n D)
    (p : A →+ D) (eq : ∀ x i, f x i = p (x i))
    (h : ∀ i j x, p (N i j x) = M i j (p x)) : Inter N M f := by
  intro x; funext i
  rw [eq]
  change p (∑ j, N i j (x j)) = ∑ j, M i j (f x j)
  simp only [map_sum,h,eq]

end PolarSigns
