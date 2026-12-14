import PowerCover.Split

/-! Trivial subgroup TPP ratio, hereditarily and in every power. -/
namespace PowerCover
open Subgroup QuadraticTPP ClassThree

variable {G : Type*} [Group G] {s : List ℕ} {e : ℕ}

def step (h : Laws (e::s) G) : G →* G :=
  MonoidHom.mk' (fun x => x^e) (fun x y => (h x y).1)

lemma kernel (h : Laws (e::s) G) : Laws s (step h).ker := by
  intro x y
  exact reflect (step h).ker.subtype (step h).ker.subtype_injective s _ _
    ((h x.val y.val).2.2 x.property y.property)

lemma range_comm (h : Laws (e::s) G) (x y : (step h).range) : Commute x y := by
  obtain ⟨a,e₁⟩ := x.property
  obtain ⟨b,e₂⟩ := y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← e₁, ← e₂]
  exact (h a b).2.1.eq

theorem solvable (h : Laws s G) : IsSolvable G := by
  induction s generalizing G with
  | nil => exact isSolvable_of_comm fun x y => h x y
  | cons e s ih =>
    haveI := ih (kernel h)
    haveI := isSolvable_of_comm (fun x y => (range_comm h x y).eq)
    apply solvable_of_ker_le_range (step h).ker.subtype (step h).rangeRestrict
    intro x hx
    exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩

def Trivial (G : Type*) [Group G] :=
  ∀ {X Y Z : Subgroup G}, TPP X Y Z → Nat.card X * Nat.card Y * Nat.card Z ≤ Nat.card G

theorem bound [Finite G] (h : Laws s G) : Trivial G := by
  induction s generalizing G with
  | nil => exact fun {_ _ _} d => abelian_bound h d
  | cons e s ih =>
    intro X Y Z d
    let f := step h
    have a := abelian_bound (range_comm h) (projected f e (fun _ => rfl) d)
    have b := ih (kernel h) (restricted f.ker d)
    rw [image_size f X, image_size f Y, image_size f Z, ClassThree.split f]
    exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul a b)

theorem hereditary [Finite G] (h : Laws s G) (ι : Type*) [Finite ι]
    (U : Subgroup (ι → G)) : Trivial U :=
  bound (pull U.subtype U.subtype_injective (power h ι))

end PowerCover
