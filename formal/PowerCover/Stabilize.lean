import PowerCover.Central
import PowerCover.Sets

/-! Coset padding of an embedded triple, and the upper comparison under thickening. -/
namespace PowerCover
open Subgroup
variable {G H D : Type*} [Group G] [Group H] [CommGroup D]
    {I J K : Type*}

theorem pad (i : G →* H) (inj : Function.Injective i) (q : H →* D)
    (zero : ∀ a, q (i a) = 1) (s : D → H) (hs : ∀ d, q (s d) = d)
    {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z) :
    UniqueTriple (fun p : I × D => i (x p.1) * s p.2) (i ∘ y) (i ∘ z) := by
  rintro ⟨a,d⟩ ⟨b,e⟩ j j' k k' hh
  have c := congrArg q hh
  simp only [Function.comp_apply,map_mul,map_inv,map_one,hs,zero,one_mul,inv_one,
    mul_one,mul_inv_eq_one] at c
  subst e
  simp only [Function.comp_apply,mul_inv_rev,mul_assoc, mul_inv_cancel_left] at hh
  have f : x a * (x b)⁻¹ * (y j * (y j')⁻¹) * (z k * (z k')⁻¹) = 1 := by
    apply inj
    simpa only [map_mul,map_inv,map_one,mul_assoc] using hh
  obtain ⟨rfl,rfl,rfl⟩ := h _ _ _ _ _ _ f
  exact ⟨rfl,rfl,rfl⟩

variable {A : Type*} [CommGroup A] (f : H →* A) (g : D →* A)

def difference : H × D →* A :=
  MonoidHom.mk' (fun x => g x.2 / f x.1) (by
    intro x y
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,div_eq_mul_inv,mul_inv_rev]
    ac_rfl)

theorem padded (hg : Function.Surjective g) {x : I → fiber f g} {y : J → fiber f g}
    {z : K → fiber f g} (h : UniqueTriple x y z) :
    ∃ (a : I × A → H × D) (b : J → H × D) (c : K → H × D), UniqueTriple a b c := by
  choose s hs using hg
  have hz (u : fiber f g) : difference f g u.val = 1 :=
    div_eq_one.mpr (show f u.val.1 = g u.val.2 from u.property).symm
  have e (a : A) : difference f g (1,s a) = a := by
    change g (s a) / f 1 = a
    rw [hs,map_one,div_one]
  exact ⟨_,_,_,pad _ (fiber f g).subtype_injective _ hz _ e h⟩

theorem padding_size (hg : Function.Surjective g) :
    Nat.card (I × A) * Nat.card J * Nat.card K * Nat.card (fiber f g) =
      Nat.card I * Nat.card J * Nat.card K * Nat.card (H × D) := by
  have hk : (difference f g).ker = fiber f g := by
    ext x
    change g x.2 / f x.1 = 1 ↔ f x.1 = g x.2
    rw [div_eq_one,eq_comm]
  have onto : Function.Surjective (difference f g) := by
    intro a
    obtain ⟨d,h⟩ := hg a
    refine ⟨(1,d),?_⟩
    change g d / f 1 = a
    rw [h,map_one,div_one]
  rw [Nat.card_prod,ClassThree.split (difference f g),
    MonoidHom.range_eq_top.mpr onto,Subgroup.card_top,hk]
  ac_rfl

end PowerCover
