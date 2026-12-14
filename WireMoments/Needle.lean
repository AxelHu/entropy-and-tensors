import FourCopies.Spectrum

/-! Fourier interpolation with homogeneous source and target presentations.
The statement uses an arbitrary additively spanning list at each source vertex. -/
namespace WireMoments
open FourCopies

variable {V A B C I : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def spanAll (x : V → I → A) : Prop :=
  ∀ i, ∀ P : A → Prop, P 0 → (∀ j, P (x i j)) →
    (∀ a b, P a → P b → P (a+b)) → ∀ a, P a

def read (x : V → I → A) (q : V → V → B →+ B →+ C) (f : V → A →+ B) :=
  fun i j u v => q i j (f i (x i u)) (f j (x j v))

def strong (p : V → V → A →+ A →+ C) :=
  ∀ i a, (∀ j b, p i j a b = 0) → a = 0

theorem extend {x : V → I → A} (gen : spanAll x) {p : V → V → A →+ A →+ C}
    {q : V → V → B →+ B →+ C} (f : V → A →+ B)
    (h : read x q f = read x p (fun _ => AddMonoidHom.id A)) (i j : V) (a b : A) :
    q i j (f i a) (f j b) = p i j a b := by
  apply gen i (fun z => q i j (f i z) (f j b) = p i j z b) _ _ _ a
  · simp
  · intro u
    apply gen j (fun z => q i j (f i (x i u)) (f j z) = p i j (x i u) z) _ _ _ b
    · simp
    · exact fun v => congrFun (congrFun (congrFun (congrFun h i) j) u) v
    · intro c d t s
      simp only [map_add,t,s]
  · intro c d t s
    simp only [map_add,AddMonoidHom.add_apply,t,s]

variable [Fintype A] [Fintype B] [Finite C] [Finite V] [Finite I]

theorem needle [Fintype (V → A →+ A)] [Fintype (V → A →+ B)]
    (x : V → I → A) (gen : spanAll x) (p : V → V → A →+ A →+ C)
    (q : V → V → B →+ B →+ C) (h : strong p) (d : Fintype.card A = Fintype.card B)
    (matchMoments : ∀ χ, freq (read x p) χ = freq (read x q) χ) :
    ∃ e : V → A ≃+ B, ∀ i j a b, q i j (e i a) (e j b) = p i j a b := by
  obtain ⟨f,hf⟩ := detect matchMoments (fun _ => AddMonoidHom.id A)
  have eq := extend gen _ hf
  have bij (i : V) : Function.Bijective (f i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,d⟩
    intro a b same
    apply sub_eq_zero.mp
    apply h i
    intro j c
    rw [← eq,map_sub,same,sub_self,map_zero]
    simp
  exact ⟨fun i => AddEquiv.ofBijective (f i) (bij i),eq⟩

end WireMoments
