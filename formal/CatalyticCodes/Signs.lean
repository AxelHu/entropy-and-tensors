import CatalyticCodes.Factors

/-!
From preferred row and column representatives to a hyperbolic splitting.
The star equation is allowed an arbitrary constant from the other neighbours.
-/
namespace CatalyticCodes
variable {A D E R : Type*} [AddCommGroup A] [AddCommGroup D]
  [AddCommGroup E] [AddCommGroup R]

def centered (s : A → A) (x : A) := s x - s 0

theorem star_equation (s : A → A) (r : E → E) (t : D → D)
    (b : A ≃+ D) (c : E ≃+ D) (w : D)
    (star : ∀ x y, t (b x + c y) = b (s x) + c (r y) + w) :
    (∀ x, centered t (b x) = b (centered s x)) ∧
    (∀ x y, centered t (x+y) = centered t x + centered t y) ∧
    (∀ x y, centered s (x+y) = centered s x + centered s y) := by
  have t0 := star 0 0
  simp only [map_zero,add_zero] at t0
  have tx (x : A) : t (b x) = b (s x) + c (r 0) + w := by simpa using star x 0
  have ty (y : E) : t (c y) = b (s 0) + c (r y) + w := by simpa using star 0 y
  have rel (x : A) : centered t (b x) = b (centered s x) := by
    unfold centered; rw [tx,t0,map_sub]; abel
  have add (x y : D) : centered t (x+y) = centered t x + centered t y := by
    obtain ⟨a,rfl⟩ := b.surjective x
    obtain ⟨d,rfl⟩ := c.surjective y
    unfold centered; rw [star,tx,ty,t0]; abel
  refine ⟨rel,add,fun x y => b.injective ?_⟩
  rw [map_add,← rel,← rel,← rel,map_add,add]

def projection (s : A → A)
    (add : ∀ x y, centered s (x+y) = centered s x + centered s y) :
    A →+ A := AddMonoidHom.mk' _ add

theorem idempotent (s : A → A) (sel : ∀ x, s (s x) = s x)
    (add : ∀ x y, centered s (x+y) = centered s x + centered s y) (x : A) :
    projection s add (projection s add x) = projection s add x := by
  change projection s add (s x - s 0) = _
  rw [map_sub]
  change centered s (s x) - centered s (s 0) = centered s x
  simp [centered,sel]

theorem polarization (B : A →+ D →+ R) (s : A → A) (t : D → D)
    (ss : ∀ x, s (s x) = s x) (tt : ∀ x, t (t x) = t x)
    (as : ∀ x y, centered s (x+y) = centered s x + centered s y)
    (at' : ∀ x y, centered t (x+y) = centered t x + centered t y)
    (block : ∀ x y, s x = s 0 → t y = t 0 → B x y = 0)
    (positive : ∀ x y, B (s x - s 0) (t y - t 0) = 0)
    (x : A) (y : D) :
    B (projection s as x) (projection t at' y) = 0 ∧
    B (x - projection s as x) (y - projection t at' y) = 0 := by
  refine ⟨positive x y,block _ _ ?_ ?_⟩
  · apply sub_eq_zero.mp
    change projection s as (x - projection s as x) = 0
    rw [map_sub,idempotent s ss as,sub_self]
  · apply sub_eq_zero.mp
    change projection t at' (y - projection t at' y) = 0
    rw [map_sub,idempotent t tt at',sub_self]

theorem split (p : A →+ A) (h : ∀ x, p (p x) = p x) :
    (∀ x : A, ∃ u ∈ p.range, ∃ v ∈ p.ker, u+v=x) ∧
      ∀ x ∈ p.range, x ∈ p.ker → x = 0 := by
  constructor
  · intro x
    exact ⟨p x, ⟨x,rfl⟩, x - p x,
      show p (x - p x) = 0 by rw [map_sub,h,sub_self], by abel⟩
  · rintro _ ⟨y,rfl⟩ he
    exact (h y).symm.trans he

end CatalyticCodes
