import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

/-! Successive power laws, as two-variable quasi-identities. -/
namespace PowerCover
variable {G H : Type*} [Group G] [Group H]

def test : List ℕ → G → G → Prop
  | [], x, y => Commute x y
  | e :: s, x, y => (x*y)^e = x^e * y^e ∧ Commute (x^e) (y^e) ∧
      (x^e = 1 → y^e = 1 → test s x y)

def Laws (s : List ℕ) (G : Type*) [Group G] := ∀ x y : G, test s x y

lemma reflect (f : G →* H) (hf : Function.Injective f) (s : List ℕ) (x y : G)
    (h : test s (f x) (f y)) : test s x y := by
  induction s with
  | nil =>
    change f x * f y = f y * f x at h
    exact hf (by simpa only [map_mul] using h : f (x*y) = f (y*x))
  | cons e s ih =>
    rw [test] at h ⊢
    refine ⟨hf ?_, hf ?_, fun a b => ih (h.2.2 ?_ ?_)⟩
    · simpa only [map_pow,map_mul] using h.1
    · simpa only [map_pow,map_mul] using h.2.1.eq
    · rw [← map_pow,a,map_one]
    · rw [← map_pow,b,map_one]

lemma pull (f : G →* H) (hf : Function.Injective f)
    {s : List ℕ} (h : Laws s H) : Laws s G :=
  fun x y => reflect f hf s x y (h _ _)

lemma comm_laws (s : List ℕ) (h : ∀ x y : G, Commute x y) : Laws s G := by
  intro x y
  induction s with
  | nil => exact h x y
  | cons e s ih => exact ⟨(h x y).mul_pow _, h _ _, fun _ _ => ih⟩

lemma pair (s : List ℕ) (x y : G × H) (h : test s x.1 y.1) (k : test s x.2 y.2) :
    test s x y := by
  induction s with
  | nil => exact Prod.ext h k
  | cons e s ih =>
    rw [test] at h k ⊢
    exact ⟨Prod.ext h.1 k.1, Prod.ext h.2.1.eq k.2.1.eq, fun a b =>
      ih (h.2.2 (congrArg Prod.fst a) (congrArg Prod.fst b))
        (k.2.2 (congrArg Prod.snd a) (congrArg Prod.snd b))⟩

lemma coord {ι : Type*} (s : List ℕ) (x y : ι → G)
    (h : ∀ i, test s (x i) (y i)) : test s x y := by
  induction s with
  | nil => exact funext (fun i => (h i : x i * y i = y i * x i))
  | cons e s ih =>
    simp only [test] at h ⊢
    exact ⟨funext (fun i => (h i).1), funext (fun i => (h i).2.1.eq), fun a b =>
      ih (fun i => (h i).2.2 (congrFun a i) (congrFun b i))⟩

lemma power {s : List ℕ} (h : Laws s G) (ι : Type*) : Laws s (ι → G) :=
  fun x y => coord s x y fun _ => h _ _

end PowerCover
