import CharacterProfile.Upper
import CharacterProfile.Orthogonal
import CharacterProfile.Choices
import CharacterProfile.Lower

/-! Assemble simultaneous probing, zero-free subset matching, and density transfer. -/
noncomputable section
namespace CharacterProfile
open Pairing QuadraticTPP Subgroup MatchTPP DigitTPP PriceDigits
open scoped Classical commutatorElement
variable {G W E : Type*} [Group G] [AddCommGroup W] [Fintype E]
variable (b : Pairing G W) (s : Layer G)

lemma aggregate (x : E → G) (cx : ∀ i j, x i * x j = x j * x i) :
    ∃ X : (E → ℕ) → G, (∀ u v, X u * X v = X v * X u) ∧
      ∀ r y, b.val (X r) y = ∑ i, r i • b.val (x i) y := by
  let H := closure (Set.range x)
  letI : CommGroup H := closureCommGroupOfComm (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact cx i j)
  let z : E → H := fun i => ⟨x i,subset_closure ⟨i,rfl⟩⟩
  let f (r : E → ℕ) := ∏ i, z i ^ r i
  refine ⟨fun r => (f r).val,fun u v => congrArg Subtype.val (mul_comm (f u) (f v)),?_⟩
  intro r y
  let h : H →* Multiplicative W := MonoidHom.mk'
    (fun t => Multiplicative.ofAdd (b.val t.val y))
    (fun a d => congrArg Multiplicative.ofAdd (b.left a.val d.val y))
  apply Multiplicative.ofAdd.injective
  change h (f r) = _
  unfold f
  rw [map_prod,ofAdd_sum]
  exact Finset.prod_congr rfl (fun i _ => (map_pow h (z i) _).trans (ofAdd_nsmul _ _).symm)

lemma orthogonal_matching {x y : E → G} {g : E → Additive s.W}
    (pair : (bracket s).axes g Finset.univ x y) :
    ∃ X Y : (E → ℕ) → G, (∀ u v, X u * X v = X v * X u) ∧
      (∀ u v, Y u * Y v = Y v * Y u) ∧
      ∀ r t, (bracket s).val (X r) (Y t) = dotN E _ r (fun i => t i • g i) := by
  have e (u v : G) (h : (bracket s).val u v = 0) : u*v = v*u :=
    commutatorElement_eq_one_iff_mul_comm.mp
      (congrArg (fun a : Additive s.W => a.toMul.val) h)
  have off (i j : E) (ne : i ≠ j) := pair.2 i (Finset.mem_univ _) j (Finset.mem_univ _) ne
  obtain ⟨X,cx,hx⟩ := aggregate (bracket s) x (fun i j => by
    by_cases h : i = j; · rw [h]
    exact e _ _ (off i j h).1)
  obtain ⟨Y,cy,hy⟩ := aggregate (bracket s) y (fun i j => by
    by_cases h : i = j; · rw [h]
    exact e _ _ (off i j h).2.2.2)
  refine ⟨X,Y,cx,cy,fun r t => ?_⟩
  rw [hx,eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(bracket s).skew,hy,Finset.sum_eq_single i,(bracket s).skew (y i),pair.1 i
    (Finset.mem_univ i),smul_neg,smul_neg,smul_neg,neg_neg]
  · intro j _ ne; rw [(off j i ne).2.2.1,smul_zero]
  · simp

theorem fromProbes {Q : ℕ} (f : Circle → Fin Q) (pos : 0 < Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    [Finite G] [Fintype (Additive s.W)] (k : ℕ) (budget : 2^k * Nat.card s.W < 3^k)
    (n v m : Additive s.W → ℕ)
    (probes : ∀ c, 0 < n c → (bracket s).persistent c (v c))
    (length : ∀ c, 0 < n c → (Fintype.card (Additive s.W) + 1) *
      (2*((Finset.univ.filter fun i : (j : Additive s.W) × Fin (n j) => v i.1 ≤ v c).card - 1)
        + 2*Fintype.card (Additive s.W)) ≤ v c)
    (free : zeroFree id m) :
    attains G (∏ c, (n c).choose (m c)) (Nat.card s.W * (Q^k)^3) := by
  let E' := (j : Additive s.W) × Fin (n j)
  obtain ⟨x,y,t⟩ := (bracket s).orthogonal (fun i : E' => i.1) (fun i => v i.1) Finset.univ
    (fun i _ => probes _ (Nat.zero_lt_of_lt i.2.isLt))
    (fun i _ => length _ (Nat.zero_lt_of_lt i.2.isLt))
  obtain ⟨X,Y,cx,cy,xy⟩ := orthogonal_matching s t
  have eq (a b : Choice n m) :
      (bracket s).val (X (pick a)) (Y (pick b)) = dotN E' _ (pick a) (showAt id b) := by
    rw [xy]
    congr 1; funext i; simp [pick,showAt,ite_smul]
  rw [← choices,← Nat.card_eq_fintype_card]
  refine lower s f pos close (fun a : Choice n m => X (pick a)) (fun b => Y (pick b))
    (fun _ _ => cx _ _) (fun _ _ => cy _ _) (fun i j ne h => ?_) k budget
  apply ne
  apply (selected id free n i j).mp
  have e : (bracket s).val (X (pick i) * (X (pick j))⁻¹) (Y (pick j)) = 0 :=
    congrArg Additive.ofMul (show s.c _ _ = 1 from Subtype.ext h)
  rw [(bracket s).left,(bracket s).inv,eq,eq,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

end CharacterProfile
