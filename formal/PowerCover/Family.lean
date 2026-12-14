import PowerCover.Relative
import Mathlib.Algebra.Group.Pi.Lemmas

/-! A single law and a single covering group for a finite family of marked groups. -/
namespace PowerCover.Family
universe u
variable {ι : Type u} {B C : ι → Type u} [∀ i, Group (B i)] [∀ i, Group (C i)]
variable (p : ∀ i, B i →* C i)

def total : (∀ i, B i) →* (∀ i, C i) :=
  MonoidHom.mk' (fun x i => p i (x i)) (fun _ _ => funext (fun _ => map_mul _ _ _))

lemma total_quiet (quiet : ∀ i, Quiet (p i)) : Quiet (total p) := by
  intro x y hx hy
  exact funext (fun i => (quiet i _ _ (congrFun hx i) (congrFun hy i)).eq)

lemma total_onto (onto : ∀ i, Function.Surjective (p i)) : Function.Surjective (total p) := by
  intro y
  choose x hx using fun i => onto i (y i)
  exact ⟨x,funext hx⟩

lemma total_depth {d : ℕ} (h : ∀ i, derivedSeries (C i) d = ⊥) :
    derivedSeries (∀ i, C i) d = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  refine Subgroup.mem_bot.mpr (funext (fun i => ?_))
  have e := map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom C i) d
  rw [h i] at e
  exact Subgroup.mem_bot.mp (e ⟨x,hx,rfl⟩)

theorem common [Finite ι] [∀ i, Finite (B i)] [∀ i, Finite (C i)]
    {d : ℕ} (h : ∀ i, derivedSeries (C i) d = ⊥)
    (onto : ∀ i, Function.Surjective (p i)) (quiet : ∀ i, Quiet (p i)) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (s : List ℕ) (π : G →* (∀ i, B i)),
      s.length = d ∧ Laws s G ∧ Function.Surjective π ∧ Quiet ((total p).comp π) :=
  relative (total_depth h) _ (total_onto p onto) (total_quiet p quiet)

lemma at_mark [DecidableEq ι] (i : ι) (x : B i) (h : p i x = 1) :
    total p (Pi.mulSingle i x) = 1 := by
  funext j
  change p j (Pi.mulSingle i x j) = 1
  by_cases e : j = i
  · subst j; rw [Pi.mulSingle_eq_same,h]
  · rw [Pi.mulSingle_eq_of_ne e,map_one]

/-- The full category of mark-preserving group homomorphisms. -/
abbrev Arrow (i j : ι) := {f : B i →* B j // ∀ x, p i x = 1 → p j (f x) = 1}

def ident (i : ι) : Arrow p i i := ⟨MonoidHom.id _,fun _ h => h⟩

variable {p} {i j k : ι}
def compose (f : Arrow p i j) (g : Arrow p j k) : Arrow p i k :=
  ⟨g.val.comp f.val,fun x h => g.property _ (f.property x h)⟩

variable (p)
abbrev Out (i : ι) := Σ j, Arrow p i j

instance [Finite ι] [∀ i, Finite (B i)] : Finite (Out p i) := by
  haveI (j : ι) : Finite (B i →* B j) :=
    Finite.of_injective (fun f : B i →* B j => (f : B i → B j))
      (fun _ _ e => MonoidHom.ext (congrFun e))
  unfold Out Arrow
  infer_instance

end PowerCover.Family
