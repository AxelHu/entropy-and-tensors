import SecretForcing.Bound

/-!
# An explicit 53-person scheme of maximum cost two bits

Keep the thirty old roles, augmenting each of the fourteen small ones
with a filler. Three selectors and twenty one-bit helpers complete the
construction. The dealer is a separate symbol.
-/

namespace SecretForcing.Amp
open Thirty Thirty.Label Thirty.Form RankGap
abbrev F := ZMod 2
abbrev I := Fin 3
abbrev Leg := Low × Bool
abbrev Pads := (I → F) × (I → F) × (Leg → F)
abbrev Source := Sample × F × Pads
abbrev Letter := R × R

inductive Site
  | old (l : Label)
  | sel (i : I)
  | edge (i : I)
  | leg (l : Leg)
  | last (i : I)
  deriving DecidableEq, Fintype
open Site

theorem count : Fintype.card Site = 54 := by decide +kernel

def τ (d : F) : R := if d = 0 then 0 else 2
@[simp] lemma τ0 : τ 0 = 0 := by decide
@[simp] lemma τ1 : τ 1 = 2 := by decide
lemma τadd (x y : F) : τ (x+y) = τ x + τ y := by revert x y; decide +kernel
lemma τzero (x : F) : τ x = 0 ↔ x = 0 := by revert x; decide +kernel
lemma τtwo (x : F) : 2 * τ x = 0 := by revert x; decide +kernel

def filler (l : Label) (b : Leg → F) : F := match l with
  | plain (lower i) => b (i,false)
  | twist (lower i) => b (i,true)
  | _ => 0

def share (l : Label) (x : Sample) (d : F) : R :=
  value l x + bias l * (if d = 0 then 0 else 1)

def raw (l : Site) (x : Sample) (d : F) (p : Pads) : Letter :=
  let (u,v,b) := p
  match l with
  | old y => (share y x d, τ (filler y b))
  | sel j => (τ (d + u j),τ (v j))
  | edge j => (τ (u j + v (j+1)),0)
  | leg k => (τ (u 0 + b k),0)
  | last j => (τ (u j),0)

lemma share_add (l : Label) (x y : Sample) (d e : F) :
    share l (x+y) (d+e) = share l x d + share l y e := by
  have h : bias l * (if d+e = 0 then 0 else 1) =
      bias l * (if d = 0 then 0 else 1) + bias l * (if e = 0 then 0 else 1) := by
    cases l <;> simp only [bias] <;> revert d e <;> decide +kernel
  simp only [share,vadd,h]
  abel

lemma fill_add (l : Label) (b c : Leg → F) :
    filler l (b+c) = filler l b + filler l c := by
  rcases l with _|(_|_)|(_|_) <;> simp [filler]

lemma raw_add (l : Site) (x y : Sample) (d e : F) (p q : Pads) :
    raw l (x+y) (d+e) (p+q) = raw l x d p + raw l y e q := by
  cases l <;> simp [raw,τadd,share_add,fill_add] <;> abel

def msg (l : Site) : Source →+ Letter where
  toFun z := raw l z.1 z.2.1 z.2.2
  map_zero' := by
    have h := raw_add l 0 0 0 0 0 0
    simp at h
    exact h
  map_add' x y := raw_add _ _ _ _ _ _ _

abbrev K (l : Site) := AddSubgroup.toSubgroup (msg l).ker

def Free53 (S : Set Site) : Prop :=
  ∃ x : Sample, ∃ p : Pads, ∀ l ∈ S, raw l x 1 p = 0

abbrev D : Set Site := {old dealer}

lemma hidden (S : Set Site) : Free53 S ↔ ¬ Coset.ker K S ≤ K (old dealer) := by
  constructor
  · rintro ⟨x,p,h⟩ he
    have ht : Multiplicative.ofAdd (x,1,p) ∈ Coset.ker K S :=
      (Coset.mem _ _).mpr h
    have hz : raw (old dealer) x 1 p = 0 := he ht
    exact (by decide : (2:R) ≠ 0) (by simpa [raw,share,bias,value] using congrArg Prod.fst hz)
  · intro h
    obtain ⟨z,hz,hne⟩ := Set.not_subset.mp h
    let a := Multiplicative.toAdd z
    change ¬ raw (old dealer) a.1 a.2.1 a.2.2 = 0 at hne
    have hn : a.2.1 ≠ 0 := by
      intro hd
      apply hne
      simp [raw,share,bias,value,hd,filler]
    have he := (by decide +kernel : ∀ d : F, d ≠ 0 → d = 1) _ hn
    refine ⟨a.1,a.2.2,fun l hl => ?_⟩
    rw [← he]
    exact (Coset.mem _ _).mp hz l hl

end SecretForcing.Amp
