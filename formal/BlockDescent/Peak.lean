import BlockDescent.Saturate
import BlockDescent.DualMerge

/-! An image-size min-cut certificate and an array law closed under combination. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {n k p q : ℕ}

def cutCost (F : Probe H A C) (p q : ℕ) (S : Submodule ℤ A) : ℕ :=
  Nat.card (A ⧸ S) ^ p * Nat.card (reach F S) ^ q

theorem rank_upper [Finite A] [Finite C] (F : Probe H A C) (w : Board H p q n)
    (S : Submodule ℤ A) :
    Nat.card (act F w).range ≤ cutCost F p q S ^ n := by
  have h := mass_le _ _ _ (sends F w S)
  rw [mass_quot,mass_block,pow_mul,pow_mul,←mul_pow] at h
  exact h

variable {F : Probe H A C} {S : Submodule ℤ A} {T : Submodule ℤ (Account C)}

def Wins (o : Best (paired F) p q S T) : Law H p q :=
  fun _ w => Solves (contract o.zero) w ∧ Solves (contract o.swap.zero) (flip w)

lemma Wins.value [Finite A] [Finite C] {o : Best (paired F) p q S T}
    {w : Board H p q n} (h : Wins o n w) :
    Nat.card (act F w).range = cutCost F p q S ^ n := by
  have left : Hits (paired F) S T w := contracted_hits (z:=o.zero) (w:=w) h.1
  have right : Hits (swap (paired F)) T S (flip w) :=
    contracted_hits (z:=o.swap.zero) (w:=flip w) h.2
  have e := mass_eq (act F w) (block S (p*n)) (block (reach F S) (q*n))
    (contains_kernel (F:=F) (w:=w) left) (saturates (F:=F) (w:=w) o.zero right)
  rw [mass_quot,mass_block,pow_mul,pow_mul,←mul_pow] at e
  exact e

lemma uniform_and {P Q : Law H p q} (hP : Uniform P) (hQ : Uniform Q) :
    Uniform (H:=H) (p:=p) (q:=q) (fun n w => P n w ∧ Q n w) := by
  constructor
  · intro n r w v hw hv
    exact ⟨hP.add w v hw.1 hv.1,hQ.add w v hw.2 hv.2⟩
  intro n w v h
  obtain ⟨b,hb⟩ := hP.grow w v (h.imp And.left And.left)
  obtain ⟨c,hc⟩ := hQ.grow w v (h.imp And.right And.right)
  exact ⟨b+c,fun B hB L len => ⟨hb B (by omega) L len,hc B (by omega) L len⟩⟩

lemma uniform_wins [Finite A] [Finite C] (o : Best (paired F) p q S T) :
    Uniform (Wins o) := by
  letI : Finite (A ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  letI : Finite (Cash C) := coin_finite Nat.card_pos
  letI : Finite (Account C) := BiasCompression.hom_finite C _
  letI : Finite (Account C ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  exact uniform_and (uniform_solves p q (contract o.zero)) (uniform_flip p q (contract o.swap.zero))

end
end BlockDescent
