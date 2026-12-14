import QuadraticTPP.Layer
import Mathlib.GroupTheory.Rank
import Mathlib.Data.Fintype.BigOperators
import MatchTPP.Axes

/-! Bilinear coordinates of a commutator, without choosing elementary divisors. -/
noncomputable section
namespace MatchTPP
open QuadraticTPP Subgroup
open scoped commutatorElement

variable {W κ : Type*} [AddCommGroup W] [Fintype κ]

def dotN (κ W : Type*) [Fintype κ] [AddCommGroup W] :
    (κ → ℕ) →+ (κ → W) →+ W where
  toFun r := {
    toFun := fun s => ∑ t, r t • s t
    map_zero' := by simp
    map_add' := fun _ _ => by simp [smul_add, Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := fun _ _ => by ext; simp [add_smul,Finset.sum_add_distrib]

@[simp] theorem eval (x : κ → ℕ) (y : κ → W) : dotN κ W x y = ∑ i, x i • y i := rfl

lemma powers {A : Type*} [CommGroup A] [Finite A] (S : Finset A)
    (gen : closure (S : Set A) = ⊤) (x : A) :
    ∃ r : S → ℕ, ∏ t : S, t.val ^ r t = x := by
  classical
  have hx : x ∈ Submonoid.closure (S : Set A) := by
    rw [← closure_toSubmonoid_of_finite,gen]
    exact Subgroup.mem_top _
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
    refine ⟨fun t => if (⟨a,ha⟩ : S) = t then 1 else 0, ?_⟩
    simp [apply_ite]
  | one => exact ⟨fun _ => 0,by simp⟩
  | mul a b _ _ ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨fun t => u t + v t,by simp only [pow_add,Finset.prod_mul_distrib,hu,hv]⟩

variable {G : Type*} [Group G] (s : Layer G)

def full : Layer G := ⟨center G,le_rfl,fun x y => s.hi (s.lo x y)⟩

def coefficient (y : G) : (G ⧸ center G) →* s.W :=
  QuotientGroup.lift (center G)
    (MonoidHom.mk' (fun x => s.c x y) (fun _ _ => s.cLeft _ _ y))
    (fun _ hx => Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
      (ClassThree.toCenter hx y)))

@[simp] lemma coefficient_eval (x y : G) :
    coefficient s y (QuotientGroup.mk' (center G) x) = s.c x y := rfl

theorem coordinates [Finite G] :
    ∃ (S : Finset (G ⧸ center G)) (u : G → S → ℕ) (v : G → S → Additive s.W),
      Fintype.card S = Group.rank (G ⧸ center G) ∧
      ∀ x y, dotN S (Additive s.W) (u x) (v y) = Additive.ofMul (s.c x y) := by
  letI : CommGroup (G ⧸ center G) := inferInstanceAs (CommGroup (G ⧸ (full s).W))
  obtain ⟨S,hs,hg⟩ := Group.rank_spec (G ⧸ center G)
  choose u hu using fun x => powers S hg (QuotientGroup.mk' (center G) x)
  refine ⟨S,u,fun y t => Additive.ofMul (coefficient s y t.val),
    (Fintype.card_coe _).trans hs,fun x y => ?_⟩
  have h := congrArg (coefficient s y) (hu x)
  rw [map_prod,coefficient_eval] at h
  simp only [eval, ← h, ofMul_prod, map_pow,ofMul_pow]

end MatchTPP
