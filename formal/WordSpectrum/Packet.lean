import WordSpectrum.Observations
import WordSpectrum.Pool

/-! Products of m independent word evaluations, without a commutative input assumption. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G H A : Type} [Group G] [Group H] [AddCommGroup A] {n m : ℕ}

def packet (r : Recipe n) (x : Fin m → Fin (n+1) → G) :=
  (List.ofFn fun i => word r (x i)).prod

lemma packet_succ (r : Recipe n) (x : Fin (m+1) → Fin (n+1) → G) :
    packet r x = word r (x 0) * packet r (rest x) := by
  rw [packet,List.ofFn_succ,List.prod_cons];rfl

lemma packet_mem (r : Recipe n) (x : Fin m → Fin (n+1) → G) :
    packet r x ∈ lowerCentralSeries G n := by
  induction m with
  | zero => simp [packet]
  | succ m ih => rw [packet_succ];exact Subgroup.mul_mem _ (word_mem _ _) (ih _)

lemma packet_map (r : Recipe n) (π : G →* H) (x : Fin m → Fin (n+1) → G) :
    π (packet r x) = packet r (spread m (spread (n+1) π) x) := by
  induction m with
  | zero => simp [packet]
  | succ m ih => rw [packet_succ,packet_succ,map_mul,word_map,ih];rfl

variable [Fintype G]

lemma packet_law {φ : G → A} (hs : Sensor n φ) (r : Recipe n) (m : ℕ) :
    law (fun x : Fin m → Fin (n+1) → G => φ (packet r x)) = law (φ ∘ word r)^m := by
  induction m with
  | zero => funext χ;simp [packet,law,mean,hs.one]
  | succ m ih =>
    rw [pow_succ',←ih,←law_product]
    apply law_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Fin (n+1) → G)).symm
    intro x
    rw [packet_succ,hs _ (word_mem _ _) _ (packet_mem _ _)]
    rfl

def probability (G : Type) [Group G] [Fintype G] (r : Recipe n) (m : ℕ) :=
  𝔼 x : Fin m → Fin (n+1) → G, if packet r x = 1 then (1:ℝ) else 0

def groupSpectrum (r : Recipe n) (m : ℕ) : Set ℝ :=
  {a | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    lowerCentralSeries G (n+1) = ⊥ ∧ probability G r m = a}

end WordSpectrum
