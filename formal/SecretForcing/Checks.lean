import SecretForcing.Cost

/-! # The helper tests, witnessed by words in the binary pad space -/
namespace SecretForcing.Amp
open Thirty Thirty.Label Thirty.Form Site RankGap

def role : Leg → Label
  | (j,false) => plain (lower j)
  | (j,true) => twist (lower j)

def flip (l : Leg) : Leg := (l.1,!l.2)

def Sel (i : I) : Set Site := {sel i}
def X (l : Leg) : Set Site := {old (role l)}
def V (l : Leg) : Set Site := X l ∪ X (flip l) ∪ (Sel 0 ∪ (Sel 1 ∪ Sel 2))
def E : Set Site := {s | match s with
  | edge _ | leg _ | last _ => True
  | _ => False}
def Edges : Finset Site := Finset.univ.image edge
def Legs (l : Leg) : Finset Site := {leg l,leg (flip l)}
def Last : Finset Site := Finset.univ.image last

lemma fits_role (l : Leg) (x : Sample) (p : Pads) :
    raw (old (role l)) x 1 p = 0 ↔ value (role l) x + bias (role l) = 0 ∧ p.2.2 l = 0 := by
  rcases l with ⟨j,_|_⟩ <;> simp [raw,share,filler,role,τzero]

lemma role_private (l : Leg) : Free {role l} := by
  rcases l with ⟨j,_|_⟩
  · exact (plain_neutral _).free
  · exact twist_free _

lemma old_free (S : Set Label) :
    Free53 ((old '' S) ∪ E) ↔ Free S := by
  constructor
  · rintro ⟨x,p,h⟩
    refine ⟨x,fun l hl => ?_⟩
    have he := h (old l) (Or.inl ⟨l,hl,rfl⟩)
    simpa [raw,share] using congrArg Prod.fst he
  · rintro ⟨x,h⟩
    refine ⟨x,0,?_⟩
    rintro _ (⟨l,hl,rfl⟩|hl)
    · have f : filler l 0 = 0 := by rcases l with _|(_|_)|(_|_) <;> simp [filler]
      simp [raw,share,h _ hl,f]
    · rename_i i
      cases i <;> simp_all [E,raw]

lemma pair_read (l : Leg) : ¬Free53 (X l ∪ X (flip l)) := by
  rintro ⟨x,p,h⟩
  have ha := ((fits_role _ _ _).mp (h (old (role l)) (Or.inl rfl))).1
  have hb := ((fits_role _ _ _).mp (h (old (role (flip l))) (Or.inr rfl))).1
  rcases l with ⟨j,_|_⟩ <;>
    apply core (lower j) <;> exact ⟨x,by simp [Y,T]; simp [role,flip] at ha hb; tauto⟩

lemma read_edge (i : I) : ¬Free53 ({edge i} ∪ (Sel i ∪ Sel (i+1))) := by
  rintro ⟨x,⟨u,v,b⟩,h⟩
  have hi := h (sel i) (Or.inr (Or.inl rfl))
  have hj := h (sel (i+1)) (Or.inr (Or.inr rfl))
  have he := h (edge i) (Or.inl rfl)
  simp [raw,τzero] at hi hj he
  simp [hj.2] at he
  simp [he] at hi

lemma read_leg (l : Leg) : ¬Free53 ({leg l} ∪ (Sel 0 ∪ X l)) := by
  rintro ⟨x,⟨u,v,b⟩,h⟩
  have hi := h (sel 0) (Or.inr (Or.inl rfl))
  have hb : b l = 0 := ((fits_role l x (u,v,b)).mp
    (h (old (role l)) (Or.inr (Or.inr rfl)))).2
  have he := h (leg l) (Or.inl rfl)
  simp [raw,τzero,hb] at he
  simp [raw,τzero,he,show (2:R) ≠ 0 by decide] at hi

lemma read_last (i : I) : ¬Free53 ({last i} ∪ Sel i) := by
  rintro ⟨x,⟨u,v,b⟩,h⟩
  have he := h (last i) (Or.inl rfl)
  have hi := h (sel i) (Or.inr rfl)
  simp [raw,τzero] at he
  simp [raw,τzero,he,show (2:R) ≠ 0 by decide] at hi

end SecretForcing.Amp
