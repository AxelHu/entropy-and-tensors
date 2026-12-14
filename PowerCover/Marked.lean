import PowerCover.Wreath
import PowerCover.Lift
import PowerCover.Depth

/-! Marked abelian kernels and their transport through the extension embedding. -/
namespace PowerCover
open RegularWreathProduct

variable {H A T : Type*} [Group H] [Group A] [Group T]

def Quiet (F : H →* A) :=
  ∀ x y : H, F x = 1 → F y = 1 → Commute x y

def restrict (F : H →* A) (q : A →* T) : (q.comp F).ker →* q.ker :=
  MonoidHom.mk' (fun x => ⟨F x.val, x.property⟩) (fun _ _ => Subtype.ext (map_mul F _ _))

lemma restrict_onto (F : H →* A) (q : A →* T) (h : Function.Surjective F) :
    Function.Surjective (restrict F q) := by
  intro a
  obtain ⟨x,hx⟩ := h a.val
  have e : q (F x) = 1 := (congrArg q hx).trans a.property
  exact ⟨⟨x,e⟩, Subtype.ext hx⟩

lemma restrict_quiet (F : H →* A) (q : A →* T) (h : Quiet F) :
    Quiet (restrict F q) := fun x y hx hy =>
  Subtype.ext (h x.val y.val (congrArg Subtype.val hx) (congrArg Subtype.val hy)).eq

theorem marked_embed (F : H →* A) (q : A →* T) (hf : Function.Surjective (q.comp F)) :
    ∃ i : H →* (q.comp F).ker ≀ᵣ T, Function.Injective i ∧
    ∀ x, F x = 1 → (i x).right = 1 ∧ ∀ t, restrict F q ((i x).left t) = 1 := by
  let f := q.comp F
  choose r hr using hf
  let c (x : H) (a : T) : f.ker :=
    ⟨(r a)⁻¹ * x * r ((f x)⁻¹*a), by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show f (r a) = a from hr a,
        show f (r _) = (f x)⁻¹*a from hr _,mul_assoc,mul_inv_cancel_left,inv_mul_cancel]⟩
  let i : H →* f.ker ≀ᵣ T := MonoidHom.mk' (fun x => ⟨c x,f x⟩) (by
    intro x y
    apply RegularWreathProduct.ext _ (map_mul f x y)
    funext a
    apply Subtype.ext
    change (r a)⁻¹ * (x*y) * r ((f (x*y))⁻¹ * a) =
      ((r a)⁻¹ * x * r ((f x)⁻¹ * a)) *
        ((r ((f x)⁻¹*a))⁻¹ * y * r ((f y)⁻¹ * ((f x)⁻¹ * a)))
    rw [map_mul, mul_inv_rev, mul_assoc (f y)⁻¹]
    group)
  refine ⟨i, ?_, ?_⟩
  · intro x y h
    have e : f x = f y := congrArg RegularWreathProduct.right h
    have e' : (r 1)⁻¹ * x * r ((f x)⁻¹ * 1) = (r 1)⁻¹ * y * r ((f y)⁻¹ * 1) :=
      congrArg (fun w : f.ker ≀ᵣ T => (w.left 1).val) h
    rw [e] at e'
    exact mul_left_cancel (mul_right_cancel e')
  · intro x hx
    have e : f x = 1 := (congrArg q hx).trans q.map_one
    refine ⟨e, fun a => Subtype.ext ?_⟩
    change F ((r a)⁻¹ * x * r ((f x)⁻¹*a)) = 1
    simp [e,hx]

end PowerCover
