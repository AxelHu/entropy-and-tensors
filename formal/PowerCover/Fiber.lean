import PowerCover.Law

/-! Elementary pullbacks of groups. -/
namespace PowerCover
variable {B C D : Type*} [Group B] [Group C] [Group D]

lemma forward (f : B →* C) (hf : Function.Injective f) (s : List ℕ) (x y : B)
    (h : test s x y) : test s (f x) (f y) := by
  have aux (a b : B) (h : Commute a b) : Commute (f a) (f b) :=
    (f.map_mul _ _).symm.trans ((congrArg f h.eq).trans (f.map_mul _ _))
  induction s with
  | nil => exact aux _ _ h
  | cons e s ih =>
    rw [test] at h ⊢
    rw [← map_mul, ← map_pow, ← map_pow, ← map_pow, h.1, map_mul]
    exact ⟨rfl, aux _ _ h.2.1, fun a b =>
      ih (h.2.2 (hf (a.trans f.map_one.symm)) (hf (b.trans f.map_one.symm)))⟩

variable (f : B →* D) (g : C →* D)

def fiber : Subgroup (B × C) where
  carrier := {x | f x.1 = g x.2}
  one_mem' := f.map_one.trans g.map_one.symm
  mul_mem' := by
    intro x y hx hy
    change f (x.1*y.1) = g (x.2*y.2)
    rw [map_mul, map_mul, show f x.1 = g x.2 from hx, show f y.1 = g y.2 from hy]
  inv_mem' := by
    intro x hx
    change f x.1⁻¹ = g x.2⁻¹
    rw [map_inv, map_inv, show f x.1 = g x.2 from hx]

def left : fiber f g →* B := (MonoidHom.fst _ _).comp (fiber f g).subtype

theorem left_surjective (hg : Function.Surjective g) : Function.Surjective (left f g) := by
  intro b
  obtain ⟨c,hc⟩ := hg (f b)
  exact ⟨⟨(b,c),hc.symm⟩,rfl⟩

theorem fiber_laws (hf : Function.Injective f) {s : List ℕ} (h : Laws s C) :
    Laws s (fiber f g) := by
  apply pull ((MonoidHom.snd _ _).comp (fiber f g).subtype) _ h
  intro x y e
  apply Subtype.ext
  have k : x.val.2 = y.val.2 := e
  exact Prod.ext (hf ((show f x.val.1 = g x.val.2 from x.property).trans
    ((congrArg g k).trans (show f y.val.1 = g y.val.2 from y.property).symm))) k

end PowerCover
