import OddCyclic.Costs

/-! # Counting arbitrary fibers by subgroup size -/
namespace OddCyclic
open Subgroup ClassThree
noncomputable section
variable {F W G : Type*} [Group F] [Finite F] [Group W] [Finite W]

theorem fibers {V : Type*} [Finite V] {L H : Subgroup F} (f : L → V)
    (fib : ∀ x y, f x = f y → (x.val)⁻¹*y.val ∈ H) :
    Nat.card L ≤ Nat.card (Set.range f) * Nat.card H := by
  choose g hg using (fun v : Set.range f => v.property)
  let j : L → Set.range f := fun x => ⟨f x,x,rfl⟩
  let t : L → Set.range f × H := fun x =>
    (j x,⟨(g (j x)).val⁻¹*x.val,fib (g (j x)) x (hg (j x))⟩)
  have hinj : Function.Injective t := by
    intro a b e
    have e1 : j a = j b := congrArg Prod.fst e
    have e2 : (g (j a)).val⁻¹*a.val = (g (j b)).val⁻¹*b.val :=
      congrArg (fun r : Set.range f × H => r.2.val) e
    rw [e1] at e2
    exact Subtype.ext (mul_left_cancel e2)
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective t hinj

theorem rangeBound {V : Type*} [Finite V] {L H : Subgroup F} {A B : Subgroup W} [A.Normal]
    (f : L → V) (le : A ≤ B) (fib : ∀ x y, f x = f y → (x.val)⁻¹*y.val ∈ H)
    (size : Nat.card (Set.range f) ≤ Nat.card (B.map (QuotientGroup.mk' A))) :
    wt L - wt H ≤ wt B - wt A := by
  have e := Nat.mul_le_mul_left (Nat.card A)
    ((fibers f fib).trans (Nat.mul_le_mul_right (Nat.card H) size))
  rw [←mul_assoc,mul_comm (Nat.card A),mul_comm (Nat.card A),image_card le] at e
  have b : (Nat.card L:ℝ)*Nat.card A ≤ (Nat.card B:ℝ)*Nat.card H := by exact_mod_cast e
  have h := Real.log_le_log (mul_pos (pos L) (pos A)) b
  rw [Real.log_mul (pos _).ne' (pos _).ne',Real.log_mul (pos _).ne' (pos _).ne'] at h
  unfold wt
  linarith only [h]

variable [Group G] (N : Subgroup G) [N.Normal]

def over (H : Subgroup G) := H.map (QuotientGroup.mk' N)
def under (H : Subgroup G) := H.subgroupOf N

theorem parts [Finite G] (H : Subgroup G) : wt H = wt (over N H) + wt (under N H) := by
  let f := (QuotientGroup.mk' N).comp H.subtype
  have hf : f.range = over N H := by simp [f,over,MonoidHom.range_comp]
  have hk : f.ker = N.subgroupOf H := by
    ext x
    simp only [MonoidHom.mem_ker,f,MonoidHom.comp_apply,QuotientGroup.eq_one_iff,
      QuotientGroup.mk'_apply,mem_subgroupOf,coe_subtype]
  have h := split f
  rw [hf,hk,within,inf_comm N,←within] at h
  unfold wt
  rw [h,Nat.cast_mul,Real.log_mul (pos _).ne' (pos _).ne']
  rfl

lemma over_le {A B : Subgroup G} (le : A ≤ B) : over N A ≤ over N B := map_mono le

omit [N.Normal] in
lemma under_inf (A B : Subgroup G) : under N (A ⊓ B) = under N A ⊓ under N B := rfl

end
end OddCyclic
