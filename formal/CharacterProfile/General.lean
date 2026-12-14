import CharacterProfile.Sandwich
import CharacterProfile.Shadow
import MatchTPP.Action

/-! Any group: cost on the central part of the derived subgroup,
computed with the commutator pairing of its centralizer. -/
noncomputable section
namespace CharacterProfile
open Finset PriceDigits DigitTPP QuadraticTPP MatchTPP QuotientGroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G]

lemma subgroup (H : Subgroup G) {l d : ℕ} (h : attains H l d) : attains G l d := by
  obtain ⟨I,J,K,fi,fj,fk,x,y,z,t,st⟩ := h
  have h' : UniqueTriple (H.subtype ∘ x) (H.subtype ∘ y) (H.subtype ∘ z) := by
    intro i i' j j' k k' e
    exact t i i' j j' k k' (Subtype.ext e)
  have r := enlarge (H:=H) (fun i => (x i).property) (fun i => (y i).property)
    (fun i => (z i).property) h'
  refine ⟨I × Quotient (rightRel H),J,K,inferInstance,fj,fk,_,_,_,r,?_⟩
  rw [Nat.card_prod,Nat.card_congr (quotientRightRelEquivQuotientLeftRel H),
    ← H.index_mul_card]
  change _ ≤ d * (Nat.card I * H.index * Nat.card J * Nat.card K)
  convert Nat.mul_le_mul_left H.index st using 1 <;> ring

variable [Fintype (Additive (fixed G).W)]

theorem generalUpper {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (ann : ∀ c : Additive (fixed G).W, (p^n) • c = 0)
    (Y : Additive (fixed G).W → Finset (central G))
    (separate : ∀ c, c ≠ 0 → c ∉ (bracket (fixed G)).reach (Y c))
    {I J K : Type*} [Finite I] [Finite J] [Finite K]
    {x : I → G} {y : J → G} {z : K → G} (t : UniqueTriple x y z) :
    ∃ m : Additive (fixed G).W → ℕ, zeroFree id m ∧
      Nat.card I * Nat.card J * Nat.card K ≤ Nat.card G * (central G).index ^ 2 *
        (fee (Fintype.card (Additive (fixed G).W)) (p^n) * value (fun c => (Y c).card) m) := by
  obtain ⟨a₁,h₁⟩ := broad (central G) x
  obtain ⟨a₂,h₂⟩ := broad (central G) y
  obtain ⟨a₃,h₃⟩ := broad (central G) z
  have hs := slice_triple t (central G) a₁ a₂ a₃
  letI : Finite (slice (central G) x a₁) := Subtype.finite
  letI : Finite (slice (central G) y a₂) := Subtype.finite
  letI : Finite (slice (central G) z a₃) := Subtype.finite
  obtain ⟨m,hm,le⟩ := scaleUpper (fixed G) hn ann Y separate hs
  refine ⟨m,hm,(Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans ?_⟩
  rw [← (central G).index_mul_card]
  convert (Nat.mul_le_mul_left ((central G).index ^ 3) le) using 1 <;> ring

theorem generalLower {Q : ℕ} (f : Circle → Fin Q) (pos : 0 < Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    (k : ℕ) (budget : 2^k * Nat.card (fixed G).W < 3^k)
    (d : Additive (fixed G).W → ℕ)
    (deep : ∀ c (T : Finset (central G)), T.card < d c → c ∈ (bracket (fixed G)).reach T)
    (m : Additive (fixed G).W → ℕ) (free : zeroFree id m) :
    attains G (value d m)
      (tax (Fintype.card (Additive (fixed G).W)) * (Nat.card (fixed G).W * (Q^k)^3)) :=
  subgroup (central G) (scaleLower (fixed G) f pos close k budget d deep m free)

end CharacterProfile
