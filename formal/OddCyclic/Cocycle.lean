import OddCyclic.Affine

/-! # Multiplicative form of the affine-orbit bound -/
namespace OddCyclic
noncomputable section
variable {F W : Type*} [CommGroup F] [CommGroup W] [Finite F] [Finite W]

omit [Finite W] in
lemma cancelSquare (o : Odd (Nat.card W)) : Function.Injective (fun w : W => w*w) := by
  intro a b h
  obtain ⟨n,e⟩ := o.exists_bit1
  have ha := pow_card_eq_one' (x := a)
  have hb := pow_card_eq_one' (x := b)
  rw [e,pow_succ,pow_mul,sq] at ha hb
  dsimp only at h
  rw [h] at ha
  exact mul_left_cancel (ha.trans hb.symm)

theorem cocycleCard (P Q : Subgroup F) (U : Subgroup W)
    (f : ↥(P ⊔ Q : Subgroup F) → W) (odd : Odd (Nat.card F)) (o : Odd (Nat.card W))
    (e : f 1=1) (act : ∀ x, ∃ a : W →* W, ∀ y, f (x*y)=f x*a (f y))
    (hp : ∀ s, s.val ∈ P → f s ∈ U) (hq : ∀ s, s.val ∈ Q → f s ∈ U) :
    Nat.card (Set.range f) ≤ Nat.card U := by
  let L := P ⊔ Q
  have top : P.subgroupOf L ⊔ Q.subgroupOf L = ⊤ := by
    rw [←Subgroup.subgroupOf_sup (show P ≤ L from le_sup_left)
      (show Q ≤ L from le_sup_right)]
    exact L.subgroupOf_self
  have a : ∀ x, ∃ t : Additive W →+ Additive W, ∀ y,
      Additive.ofMul (f (x*y))=Additive.ofMul (f x)+t (Additive.ofMul (f y)) := by
    intro x
    obtain ⟨b,h⟩ := act x
    exact ⟨MonoidHom.toAdditive b,h⟩
  exact affineCard (fun x => Additive.ofMul (f x)) _ _ (Subgroup.toAddSubgroup U)
    top (odd.of_dvd_nat L.card_subgroup_dvd_card) (cancelSquare (W := W) o) e a hp hq

end
end OddCyclic
