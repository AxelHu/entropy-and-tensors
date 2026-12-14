import GuardedDuality.Widths

/-! # Raw records, tags and cyclic offsets on actual finite random coins -/

namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

namespace Source
variable {G : Type} [Group G] [Finite G] (b : Source G)

abbrev Coin (t : Ticket) := Fin (b.letters t)
instance (t : Ticket) : Nonempty (b.Coin t) := ⟨⟨0,by unfold letters; positivity⟩⟩

abbrev Sample := G × ((t : Ticket) → b.Coin t)

def flag (i : Point) (x : b.Sample) : b.Coin (.tag i) :=
  (Code.tag (b.label (.tag i) x.1,x.2 (.tag i))).1

def flags (m : Option Point) (x : b.Sample) : (i : Point) → b.Coin (.tag i) :=
  fun i => if i ∈ site m then b.flag i x else ⟨0,by unfold letters; positivity⟩

def record (m : Option Point) (x : b.Sample) : G ⧸ b.face (site m) := x.1

def see (m : Option Point) : Setoid b.Sample :=
  Setoid.ker (fun x => (b.record m x,b.flags m x))

lemma visible {m} {x y : b.Sample} : b.see m x y ↔
    x.1⁻¹ * y.1 ∈ b.face (site m) ∧ ∀ i ∈ site m, b.flag i x = b.flag i y := by
  change (b.record m x,b.flags m x) = (b.record m y,b.flags m y) ↔ _
  rw [Prod.mk.injEq,record,record,QuotientGroup.eq]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa [flags,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ site m
    · simp [flags,hi,h i hi]
    · simp [flags,hi]

def bits (x : b.Sample) (i : Point) : Bool :=
  decide ((b.flag i x).val = b.letters (.tag i) * (b.label (.tag i) x.1).val / b.width (.tag i))

lemma by_bits {m} {x y : b.Sample} (e : b.record m x = b.record m y)
    (p : b.bits x = b.bits y) : b.see m x y := by
  have h := QuotientGroup.eq.mp (show (x.1 : G ⧸ b.face (site m)) = y.1 from e)
  refine (b.visible).mpr ⟨h,?_⟩
  intro i hi
  have l := b.same (t := .tag i) ((b.criterion _ _).mp h i hi)
  have t := congrFun p i
  have u (w : b.Sample) :
      (b.flag i w).val = b.letters (.tag i) * (b.label (.tag i) w.1).val / b.width (.tag i) ∨
      (b.flag i w).val = b.letters (.tag i) * (b.label (.tag i) w.1).val / b.width (.tag i) + 1 :=
    Code.one_flag (b.card_ok _) _ _
  have u₁ := u x
  have u₂ := u y
  simp only [bits,l,decide_eq_decide] at t
  rw [l] at u₁
  exact Fin.ext (by omega)

lemma records_paid (m) : Pay 128 (b.raw m) (b.see m) := by
  letI := Fintype.ofFinite (G ⧸ b.face (site m))
  let f (x : b.Sample) := (b.record m x,b.bits x)
  refine ⟨(G ⧸ b.face (site m)) × (Point → Bool),inferInstance,f,?_,fun _ _ e => b.by_bits (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card,
    Fintype.card_fun,Fintype.card_bool,show Fintype.card Point = 5 by decide +kernel,raw,pow_succ]
  exact Nat.mul_le_mul (room _ (b.positive _)) (by decide)

def offset (t : Ticket) (x : b.Sample) : Fin (b.width t) :=
  b.label t x.1 - Fin.castLE (b.card_ok t) (x.2 t)

def special : Ticket → Prop
  | .tag _ => True
  | _ => False

def aid (t : Ticket) : Setoid b.Sample :=
  if special t then Setoid.ker (fun _ => ()) else Setoid.ker (b.offset t)

lemma labels_paid (t) : Pay 128 (b.marks t) (b.aid t) := by
  cases t with
  | tag i => simpa [aid,special,marks] using
      (paid (q := 128) (k := 0) (fun _ : b.Sample => ()) (by simp))
  | next i S | total S =>
    simp only [aid,special,if_false,marks]
    apply paid
    rw [Fintype.card_fin]
    exact room _ (b.wide _)

variable {K : Type} [Field K] [Fintype K] (q : Fintype.card K = 128)

def decode (q : Fintype.card K = 128) (t : Ticket) : b.Coin t ≃ Code.Word K (b.len t) :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Fin (b.letters t)) = Fintype.card (Fin (b.len t) → K)
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,q];rfl)

def word (q : Fintype.card K = 128) (t : Ticket) (x : b.Sample) : ℕ → K :=
  Code.digits (b.decode q t (if special t then (Code.tag (b.label t x.1,x.2 t)).1 else x.2 t))

lemma tag_word (i : Point) (x : b.Sample) :
    b.word q (.tag i) x = Code.digits (b.decode q (.tag i) (b.flag i x)) := by
  simp only [word,flag,special,if_true]

lemma ordinary_word (t) (s : ¬ special t) (x : b.Sample) :
    b.word q t x = Code.digits (b.decode q t (x.2 t)) := by
  simp only [word,if_neg s]

end Source
end
end GuardedDuality.Channel
