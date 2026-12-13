import SecretForcing.Cosets
import RankGap.Abelian

/-!
# A one-bit scheme on thirty participants

The independent inputs are a triple of residues mod four and a bit,
represented by the parity of the last residue.
-/
namespace SecretForcing.Thirty
open RankGap RankGap.Point

abbrev R := ZMod 4
abbrev Low := {i : Point // i ≠ H}

inductive Form
  | upper (i : Point)
  | lower (i : Low)
  deriving DecidableEq, Fintype

inductive Label
  | dealer
  | plain (f : Form)
  | twist (f : Form)
  deriving DecidableEq, Fintype

open Form Label

theorem count : Fintype.card Label = 31 := by decide +kernel

def parent (i : Point) : Low :=
  if hi : i = H then ⟨D,by decide⟩ else ⟨i,hi⟩

def scalar (i : Point) (x : Sample) : R := (obs i x).1
def eval : Form → Sample → R
  | upper i, x => scalar i x
  | lower i, x => 2 * scalar i.val x

def value : Label → Sample → R
  | dealer, _ => 0
  | plain f, x | twist f, x => eval f x

def bias : Label → R
  | dealer | twist _ => 2
  | plain _ => 0

lemma ev_add (f : Form) (x y : Sample) : eval f (x+y) = eval f x + eval f y := by
  cases f <;> simp [eval,scalar,obs_add,mul_add]

@[simp] lemma ev_zero (f : Form) : eval f 0 = 0 := by
  have h := ev_add f 0 0
  simp at h
  exact h

lemma vadd (l : Label) (x y : Sample) : value l (x+y) = value l x + value l y := by
  cases l <;> simp [value,ev_add]

lemma doubled (i : Point) (x : Sample) :
    eval (lower (parent i)) x = 2 * eval (upper i) x := by
  cases i <;> simp [eval,parent,scalar,obs]
  revert x
  decide +kernel

lemma key (f : Form) : ∃ x : Sample, eval f x + 2 = 0 := by
  revert f
  decide +kernel

lemma low_zero (i : Low) (x : Sample) : 2 * eval (lower i) x = 0 := by
  rw [eval, ← mul_assoc,show (2:R)*2 = 0 by decide,zero_mul]

abbrev Input := Sample × R
def output (l : Label) : Input →+ R where
  toFun z := value l z.1 + bias l * z.2
  map_zero' := by cases l <;> simp [value]
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,vadd,mul_add]; abel

def N (l : Label) : Subgroup (Multiplicative Input) :=
  AddSubgroup.toSubgroup (output l).ker

abbrev Dlr : Set Label := {dealer}
abbrev Y (f : Form) : Set Label := {plain f}
abbrev T (f : Form) : Set Label := {twist f}

/-- A kernel word at secret one certifies privacy. -/
def Free (S : Set Label) : Prop := ∃ x : Sample, ∀ l ∈ S, value l x + bias l = 0
def Knows (S : Set Label) (f : Form) : Prop :=
  ∀ x : Sample, (∀ l ∈ S, value l x + bias l = 0) → eval f x = 0
def Neutral (S : Set Label) : Prop := ∀ l ∈ S, bias l = 0

lemma plain_neutral (f : Form) : Neutral (Y f) := by simp [Neutral,Y,bias]
lemma Neutral.add {S U : Set Label} (h : Neutral S) (h' : Neutral U) : Neutral (S ∪ U) := by
  exact fun l hl => hl.elim (h l) (h' l)

lemma Neutral.free {S : Set Label} (h : Neutral S) : Free S := by
  refine ⟨0, fun l hl => ?_⟩
  rw [h l hl]
  cases l <;> simp [value]

lemma twist_free (f : Form) : Free (T f) := by
  obtain ⟨x,h⟩ := key f
  exact ⟨x,by simpa [T,value,bias] using h⟩

lemma core (f : Form) : ¬ Free (Y f ∪ T f) := by
  rintro ⟨x,h⟩
  have a : eval f x + 0 = 0 := h (plain f) (by simp [Y])
  have b : eval f x + 2 = 0 := h (twist f) (by simp [T])
  exact (by decide : (0:R) ≠ 2) (add_left_cancel (a.trans b.symm))

lemma hidden_iff (S : Set Label) : Free S ↔ ¬ Coset.ker N S ≤ N dealer := by
  constructor
  · rintro ⟨x,h⟩ hn
    have hz : Multiplicative.ofAdd (x,(1:R)) ∈ Coset.ker N S := by
      apply (Coset.mem _ _).mpr
      intro l hl
      change value l x + bias l * 1 = 0
      rw [mul_one]
      exact h l hl
    exact (show (0:R) + 2 * 1 ≠ 0 by decide) (hn hz)
  · intro h
    obtain ⟨z,hz,hne⟩ := Set.not_subset.mp h
    let x := Multiplicative.toAdd z
    change ¬ (0:R) + 2 * x.2 = 0 at hne
    have h1 : 2 * x.2 = 2 := (by decide +kernel :
      ∀ t : R, ¬ 0 + 2 * t = 0 → 2 * t = 2) x.2 hne
    refine ⟨x.1,fun l hl => ?_⟩
    have h0 := (Coset.mem N S).mp hz l hl
    change value l x.1 + bias l * x.2 = 0 at h0
    have hb : bias l * x.2 = bias l := by cases l <;> simp [bias,h1]
    rwa [hb] at h0

end SecretForcing.Thirty
