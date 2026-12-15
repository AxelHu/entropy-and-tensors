import FactorialThreshold.TicketClass

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


def rad (f : Alt K V 2) := f.curryLeft.ker
def arank (f : Alt K V 2) := cod (rad f)
def restrict2 (S : Submodule K V) := pull S.subtype 2
def residue (S : Submodule K V) (L : Submodule K (Alt K V 2)) :=
  L.map (restrict2 S)
def lost (S : Submodule K V) (L : Submodule K (Alt K V 2)) :=
  finrank K ↥(L ⊓ (restrict2 S).ker)
def Cap (L : Submodule K (Alt K V 2)) (a : ℕ) :=
  ∀ S : Submodule K V, lost S L ≤ a * cod S

lemma lost_eq (S : Submodule K V) (L : Submodule K (Alt K V 2)) :
    finrank K (residue S L) + lost S L = finrank K L :=
  image_cost (restrict2 S) L

omit [FiniteDimensional K V] in
lemma blade (f : Alt K V 2) : f ∈ strip (rad f) 2 := in_strip.mpr le_rfl

omit [FiniteDimensional K V] in
lemma rad_cut (S : Submodule K V) (f : Alt K V 2) :
    cut S (rad f) ≤ rad (restrict2 S f) := in_strip.mp (band_map S (rad f) 1 ⟨f,blade f,rfl⟩)

lemma rank_drop (S : Submodule K V) (f : Alt K V 2) :
    arank (restrict2 S f) + cod (S ⊔ rad f) ≤ arank f := by
  exact (Nat.add_le_add_right (cod_antitone (rad_cut S f)) _).trans (cut_dim S (rad f)).le

omit [FiniteDimensional K V] in
lemma rad_add (f g : Alt K V 2) : rad f ⊓ rad g ≤ rad (f+g) := by
  intro x hx
  change _ = 0
  change f.curryLeft x + g.curryLeft x = 0
  rw [LinearMap.mem_ker.mp hx.1,LinearMap.mem_ker.mp hx.2,zero_add]

lemma rank_sum (f g : Alt K V 2) :
    arank f + arank g ≤ arank (f+g) + 2 * cod (rad f ⊔ rad g) := by
  have hi : (rad (f+g)).map f.curryLeft ≤ strip (rad f ⊔ rad g) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← strip_cap (h := 0)]
    refine ⟨factor (blade f) x,?_⟩
    have he : f.curryLeft x + g.curryLeft x = 0 := hx
    rw [eq_neg_of_add_eq_zero_left he]
    exact Submodule.neg_mem _ (factor (blade g) x)
  have hh := Submodule.finrank_mono hi
  rw [rank_strip,Nat.choose_one_right] at hh
  have he : rad (f+g) ⊓ f.curryLeft.ker = rad f ⊓ rad g := by
    refine le_antisymm ?_ (le_inf (rad_add ..) inf_le_left)
    intro x hx
    refine ⟨hx.2,?_⟩
    have hu : f.curryLeft x + g.curryLeft x = 0 := hx.1
    rwa [LinearMap.mem_ker.mp hx.2,zero_add] at hu
  have ht := image_cost f.curryLeft (rad (f+g))
  rw [he] at ht
  have := cod_add (rad f ⊓ rad g)
  have := cod_add (rad (f+g))
  have := cod_lattice (rad f) (rad g)
  unfold arank
  omega


end FactorialThreshold
end
