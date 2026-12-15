import NilpotentSystems.Words
import WordSpectrum.Last

/-! Words may use constants and arbitrary homomorphisms from one common input group. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J X G H : Type} [Group X] [Group G] [Group H]

inductive Word : (X → G) → Prop
  | constant (a : G) : Word (fun _ => a)
  | hom (π : X →* G) : Word π
  | mul {f g : X → G} : Word f → Word g → Word (fun x => f x * g x)
  | inv {f : X → G} : Word f → Word (fun x => (f x)⁻¹)

lemma Expr.map {w : J → ℕ} {n : ℕ} {f : Input J → G} (hf : Expr w n f)
    (π : G →* H) : Expr w n (fun z => π (f z)) := by
  induction hf with
  | one n => simp only [Pi.one_apply,map_one];exact one n
  | @letter k d a p ha hp =>
    simp only [map_pow]
    exact letter (lowerCentralSeries.map π _ (mem_map_of_mem π ha)) hp
  | mul _ _ a b => simp only [Pi.mul_apply,map_mul];exact a.mul b
  | inv _ a => simp only [Pi.inv_apply,map_inv];exact a.inv
  | bracket _ _ a b =>
    simp only [commutatorElement_def,Pi.mul_apply,Pi.inv_apply,map_mul,map_inv]
    exact a.bracket b
  | drop _ e a => exact a.drop e

lemma Word.expr {w : J → ℕ} {f : Input J → X} {g : X → G} (hg : Word g)
    (hf : Expr w 0 f) : Expr w 0 (fun z => g (f z)) := by
  induction hg with
  | constant a => exact Expr.constant w a
  | hom π => exact hf.map π
  | mul _ _ a b => exact a.mul b
  | inv _ a => exact a.inv

lemma Word.post {g : X → G} (hg : Word g) (π : G →* H) :
    Word (fun x => π (g x)) := by
  induction hg with
  | constant a => exact constant _
  | hom φ => exact hom (π.comp φ)
  | mul _ _ a b => simp only [map_mul];exact a.mul b
  | inv _ a => simp only [map_inv];exact a.inv

lemma Word.reduce {c : ℕ} (hc : lowerCentralSeries G c = ⊥)
    {g : X → G} (hg : Word g) :
    ∃ f : X ⧸ lowerCentralSeries X c → G, Word f ∧
      ∀ x, f (QuotientGroup.mk' _ x) = g x := by
  induction hg with
  | constant a => exact ⟨_,constant a,fun _ => rfl⟩
  | hom π =>
    have hh : lowerCentralSeries X c ≤ π.ker :=
      (Subgroup.map_eq_bot_iff _).mp (eq_bot_iff.mpr (hc ▸ lowerCentralSeries.map π c))
    exact ⟨_,hom (QuotientGroup.lift _ π hh),fun _ => rfl⟩
  | mul _ _ a b =>
    obtain ⟨f,hf,he⟩ := a
    obtain ⟨g,hg,hk⟩ := b
    exact ⟨_,hf.mul hg,fun x => congrArg₂ (· * ·) (he x) (hk x)⟩
  | inv _ a =>
    obtain ⟨f,hf,he⟩ := a
    exact ⟨_,hf.inv,fun x => congrArg Inv.inv (he x)⟩

end NilpotentSystems
