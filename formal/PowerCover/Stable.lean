import PowerCover.Residual

/-! A closure property for the hereditary direct-power version of the subgroup bound. -/
namespace PowerCover
open Subgroup QuadraticTPP
universe u
variable {G H : Type u} [Group G] [Group H]

lemma Stable.of_residual (h : Stable H) (r : Residual G H) : Stable G :=
  fun U _ _ e => h U (e.trans r)

theorem stable_iff [Finite G] : Stable G ↔
    ∀ (ι : Type u) [Finite ι] (U : Subgroup (ι → G)), Trivial U := by
  constructor
  · intro h ι _ U
    exact h U ((residual_of_inj U.subtype U.subtype_injective).trans residual_pi)
  · intro h H _ _ r X Y Z t
    obtain ⟨f,hf⟩ := residual_eval r
    let e := MonoidHom.ofInjective hf
    have u : TPP (X.map e.toMonoidHom) (Y.map e.toMonoidHom) (Z.map e.toMonoidHom) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
      obtain ⟨rfl,rfl,rfl⟩ := t x hx y hy z hz (by
        apply e.injective
        simpa only [map_one,map_mul] using he)
      simp
    have a (S : Subgroup H) : Nat.card (S.map e.toMonoidHom) = Nat.card S :=
      (Nat.card_congr (Subgroup.equivMapOfInjective S e.toMonoidHom e.injective).toEquiv).symm
    rw [← a X,← a Y,← a Z,Nat.card_congr e.toEquiv]
    exact h _ _ u

theorem Stable.residual_subgroup {ι : Type u} [Finite ι] (h : Stable G)
    (U : Subgroup (ι → G)) : Stable U :=
  h.of_residual ((residual_of_inj U.subtype U.subtype_injective).trans residual_pi)

theorem stable_step (f : G →* G) (n : ℕ) (hf : ∀ x, f x = x^n)
    (hc : ∀ x y, Commute (f x) (f y)) (hk : Stable f.ker) : Stable G := by
  intro U _ _ r X Y Z t
  have hi {x y : U} (h : ∀ g : U →* G, g x = g y) : x = y := by
    by_contra ne
    obtain ⟨g,hg⟩ := r (x*y⁻¹) (mt mul_inv_eq_one.mp ne)
    exact hg (by rw [map_mul,map_inv,h g,mul_inv_cancel])
  have m (x y : U) : (x*y)^n = x^n * y^n := by
    apply hi
    intro g
    change g ((x*y)^n) = g (x^n*y^n)
    simp only [map_pow,map_mul,← hf]
  let u : U →* U := MonoidHom.mk' (fun x => x^n) m
  have a (x y : u.range) : Commute x y := by
    obtain ⟨p,ep⟩ := x.property
    obtain ⟨q,eq⟩ := y.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← ep,← eq]
    apply hi
    intro g
    change g (p^n*q^n) = g (q^n*p^n)
    simp only [map_pow,map_mul,← hf]
    exact (hc _ _).eq
  have b : Residual u.ker f.ker := by
    intro x hx
    obtain ⟨g,hg⟩ := r x.val (fun e => hx (Subtype.ext e))
    refine ⟨(g.comp u.ker.subtype).codRestrict f.ker (fun v => ?_),fun e =>
      hg (congrArg Subtype.val e)⟩
    change f (g v.val) = 1
    rw [hf,← map_pow,show v.val^n = 1 from v.property,map_one]
  have head := abelian_bound a (projected u n (fun _ => rfl) t)
  have tail := hk u.ker b (restricted u.ker t)
  rw [image_size u X,image_size u Y,image_size u Z,ClassThree.split u]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul head tail)

end PowerCover
