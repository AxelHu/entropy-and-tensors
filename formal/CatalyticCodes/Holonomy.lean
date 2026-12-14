import CatalyticCodes.OddWalk

/-!
A fully faithful lift of simultaneous intertwining to invertible tuples.
Over a prime field additive homomorphisms already are linear.
-/
namespace CatalyticCodes
variable {A D I : Type*} [AddCommGroup A] [AddCommGroup D]

def upper (g : A →+ A) : (A × A) ≃+ (A × A) where
  toFun x := (x.1 + g x.2, x.2)
  invFun x := (x.1 - g x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp [add_add_add_comm]

def lower (A : Type*) [AddCommGroup A] : (A × A) ≃+ (A × A) where
  toFun x := (x.1, x.2+x.1)
  invFun x := (x.1, x.2-x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp [add_add_add_comm]

def both (p : A →+ D) (x : A × A) := (p x.1,p x.2)

theorem intertwine (f : I → A →+ A) (g : I → D →+ D)
    (T : (A × A) →+ (D × D)) :
    ((∀ x, T (upper (AddMonoidHom.id A) x) = upper (AddMonoidHom.id D) (T x)) ∧
     (∀ x, T (lower A x) = lower D (T x)) ∧
     (∀ i x, T (upper (f i) x) = upper (g i) (T x))) ↔
    ∃ p : A →+ D, (∀ x, T x = both p x) ∧ ∀ i a, p (f i a) = g i (p a) := by
  constructor
  · rintro ⟨u,v,m⟩
    let p := (AddMonoidHom.fst D D).comp (T.comp (AddMonoidHom.inl A A))
    have h (x y : A) : T (x,y) = T (x,0) + T (0,y) :=
      (congrArg T (by simp : (x,y) = (x,0)+(0,y))).trans (T.map_add _ _)
    have h1 (a : A) : (T (a,0)).1 = (T (0,a)).2 ∧ (T (a,0)).2 = 0 := by
      have k := u (0,a)
      change T (0+a,a) = ((T (0,a)).1+(T (0,a)).2,(T (0,a)).2) at k
      rw [zero_add,h,Prod.ext_iff] at k
      rw [add_comm (T (0,a)).1 (T (0,a)).2] at k
      simpa using k
    have h2 (a : A) : (T (0,a)).1 = 0 := by
      have k := v (a,0)
      change T (a,0+a) = ((T (a,0)).1,(T (a,0)).2+(T (a,0)).1) at k
      rw [zero_add,h,Prod.ext_iff] at k
      simpa using k.1
    have e (x : A × A) : T x = both p x := by
      rcases x with ⟨a,b⟩
      change T (a,b) = ((T (a,0)).1,(T (b,0)).1)
      rw [h,Prod.ext_iff]
      simp [(h1 a).2,(h1 b).1,h2 b]
    refine ⟨p,e,fun i a => ?_⟩
    have k := m i (0,a)
    rw [e,e (0,a)] at k
    simpa [both,upper] using congrArg Prod.fst k
  · rintro ⟨p,e,m⟩
    constructor
    · intro x; rw [e,e x]; simp [upper,both]
    constructor
    · intro x; rw [e,e x]; simp [lower,both]
    · intro i x; rw [e,e x]; simp [upper,both,m]

end CatalyticCodes
