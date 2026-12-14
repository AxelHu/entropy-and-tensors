import BlockDescent.Residual
import BlockDescent.Merge

/-! One last row completes the tight case; strict expansion uses the direct count. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

variable [Finite H] [Finite A] [Finite C]

omit [Finite C] in
lemma append {w : Fin k → Fin n → H}
    (full : ∀ x, x ≠ 0 → act F w x = 0 → Full F x w)
    (bound : Nat.card (act F w).ker = Nat.card (Total F)) :
    ∃ v : Fin (k+1) → Fin n → H, Solves F v := by
  let Z := {x : (act F w).ker // x ≠ 0}
  have ne (x : Z) : x.val.val ≠ 0 := fun e => x.property (Subtype.ext e)
  have h : Nat.card Z < Nat.card (Total F) := by
    rw [←bound,←nonzero_count (act F w).ker]
    exact Nat.lt_succ_self _
  let P (x : Z) (_ : Unit) (a : Fin n → H) := readRow F x.val.val a = 0
  have prob (x : Z) (u : Unit) :
      Nat.card {a // P x u a} * Nat.card (Total F) * Nat.card Unit ≤ Nat.card (Fin n → H) := by
    rw [Nat.card_unique (α:=Unit),mul_one,card_linear (readRow F x.val.val),read_range,
        (full x.val.val (ne x) x.val.property).1]
    exact le_rfl
  obtain ⟨a,ha⟩ := avoid (fun _ => Unit) P h prob
  refine ⟨Fin.cons a w,(solves_iff _ _).mpr ?_⟩
  intro x hx
  by_cases hz : x = 0
  · exact congrFun hz
  have hw : act F w x = 0 := by
    ext j
    simpa [act_apply] using hx j.succ
  have t := ha (⟨⟨x,hw⟩,fun e => hz (congrArg Subtype.val e)⟩ : Z) ()
  exact False.elim (t (by simpa [P,read_apply] using hx 0))

lemma slack (hq : 0 < q)
    (gt : ∀ S : Submodule ℤ A, S ≠ ⊥ → Nat.card S^p < Nat.card (reach F S)^q) :
    Attain (H:=H) (p:=p) (q:=q) (fun _ w => Solves F w) := by
  let M := Nat.card (Submodule ℤ A) + 1
  obtain ⟨b,hb⟩ := discount F p hq M
  refine ⟨b,fun r hr => ?_⟩
  obtain ⟨_,h⟩ := hb r hr
  have count (S : Submodule ℤ A) (x : Fin (p*r) → S) :
      Nat.card {w : Board H p q r // Miss F S x w} * M * Nat.card (Fin (p*r) → S) ≤
        Nat.card (Board H p q r) := by
    apply scarce x
    intro ne
    exact (h S (gt S ne)).trans (Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le _ _))
  obtain ⟨w,hw⟩ := avoid (fun S : Submodule ℤ A => Fin (p*r) → S)
    (fun S x w => Miss F S x w) (show Nat.card (Submodule ℤ A) < M from Nat.lt_succ_self _) count
  refine ⟨w,(solves_iff _ _).mpr ?_⟩
  intro x hx
  by_cases hz : x = 0
  · exact congrFun hz
  obtain ⟨y,hy⟩ := span_event (F:=F) (w:=w) hz (funext hx)
  exact False.elim (hw _ y hy)

end
end BlockDescent
