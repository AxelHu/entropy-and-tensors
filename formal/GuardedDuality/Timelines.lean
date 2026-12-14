import GuardedDuality.Registers

/-! # Coupling one ticket while freezing every unused coin -/
namespace GuardedDuality
open scoped Classical
noncomputable section

lemma Shift.extra {Ω Γ K : Type} [Field K] {r : Ω → Ω → Prop} {z : Ω → ℕ → K}
    {j : ℕ} (h : Shift r z j) :
    Shift (fun x y : Ω × Γ => r x.1 y.1 ∧ x.2 = y.2) (fun x => z x.1) j := by
  intro δ
  obtain ⟨π,t⟩ := h δ
  exact ⟨π.prodCongr (Equiv.refl _),fun x => ⟨⟨(t x.1).1,rfl⟩,(t x.1).2⟩⟩

lemma Shift.transfer {Ω K : Type} [Field K] {r s : Ω → Ω → Prop} {z w : Ω → ℕ → K}
    {j : ℕ} (h : Shift r z j) (a : ∀ x y, r x y → s x y)
    (e : ∀ x, w x = z x) : Shift s w j := by
  rw [funext e]
  intro δ
  obtain ⟨π,t⟩ := h δ
  exact ⟨π,fun x => ⟨a x _ (t x).1,(t x).2⟩⟩

namespace Channel.Source
variable {G : Type} [Group G] [Finite G] (b : Source G)

abbrev Others (t : Ticket) := (w : {s : Ticket // s ≠ t}) → b.Coin w.val

def alone (t : Ticket) : b.Sample ≃ (G × b.Coin t) × b.Others t :=
  ((Equiv.refl G).prodCongr (Equiv.piSplitAt t b.Coin)).trans (Equiv.prodAssoc _ _ _).symm

omit [Finite G] in
lemma others_fixed {t : Ticket} {x y : b.Sample}
    (e : (b.alone t x).2 = (b.alone t y).2) (s : Ticket) (h : s ≠ t) :
    x.2 s = y.2 s := congrFun e ⟨s,h⟩

def pairSwap {A B C D : Type} : ((A × B) × C) × D ≃ (B × D) × (A × C) where
  toFun x := ((x.1.1.2,x.2),(x.1.1.1,x.1.2))
  invFun y := (((y.2.1,y.1.1),y.2.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def paired (t : Ticket) :
    (G × b.Coin t) ≃ (Fin (b.width t) × b.Coin t) × ((G ⧸ b.face t.ctx) × b.face t.aim) :=
  ((b.split t).prodCongr (Equiv.refl _)).trans pairSwap

def common (t : Ticket) (x y : b.Sample) :=
  b.aid t x y ∧ ∀ m ∈ t.ctx.image some, b.see m x y

lemma knows_context {t} {x y : b.Sample} (h : b.common t x y) : x.1⁻¹*y.1 ∈ b.face t.ctx :=
  (b.criterion _ _).mpr (fun i hi => (b.visible.mp
    (h.2 (some i) (Finset.mem_image_of_mem _ hi))).1)

lemma knows_target {t} {x y : b.Sample} (h : b.common t x y)
    {m} (p : m ∈ t.can) (v : b.see m x y) : x.1⁻¹*y.1 ∈ b.face t.aim := by
  have a := (b.visible.mp v).1
  have z := b.knows_context h
  suffices t.aim ⊆ t.ctx ∪ site m by
    apply (b.criterion _ _).mpr
    intro i hi
    rcases Finset.mem_union.mp (this hi) with q|q
    · exact (b.criterion _ _).mp z i q
    · exact (b.criterion _ _).mp a i q
  cases t <;> simp [Ticket.can] at p
  · rcases p with rfl|rfl <;> simp [Ticket.ctx,Ticket.aim,site]
  · subst m; simp [Ticket.ctx,Ticket.aim,site]
  · subst m; simp [Ticket.ctx,Ticket.aim,site]

lemma common_of {t} (n : ¬ special t) {x y : b.Sample}
    (a : (x.1 : G ⧸ b.face t.ctx) = y.1)
    (c : b.offset t x = b.offset t y)
    (e : (b.alone t x).2 = (b.alone t y).2) : b.common t x y := by
  refine ⟨by rw [aid,if_neg n]; exact c,?_⟩
  rintro _ h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have w := (b.criterion _ _).mp (QuotientGroup.eq.mp a) i hi
  refine (b.visible).mpr ⟨w,?_⟩
  intro j hj
  have eq : j = i := Finset.mem_singleton.mp hj
  subst j
  have r : Ticket.tag i ≠ t := by rintro rfl; exact n trivial
  unfold flag
  rw [b.same (t := .tag i) w,b.others_fixed e _ r]

variable {K : Type} [Field K] [Fintype K] (q : Fintype.card K = 128)

lemma tag_shift (i : Point) (j) (h : j < b.len (.tag i)) :
    Shift (b.common (.tag i)) (b.word q (.tag i)) j := by
  have u := (Code.tag_moves (r := b.width (.tag i))
    (b.decode q (.tag i)) j h).extra.pull (b.paired (.tag i))
  apply (u.extra.pull (b.alone (.tag i))).transfer
  · intro x y _
    unfold common
    rw [aid,if_pos (show special (.tag i) from trivial)]
    exact ⟨rfl,by simp [Ticket.ctx]⟩
  · exact b.tag_word q i

def enc (q : Fintype.card K = 128) (t : Ticket)
    (w : Code.Word K (b.len t)) : Fin (b.width t) :=
  Fin.castLE (b.card_ok t) ((b.decode q t).symm w)

omit [Field K] in
lemma enc_injective (t) : Function.Injective (b.enc q t) := by
  intro x y e
  have h := congrArg Fin.val e
  exact (b.decode q t).symm.injective (Fin.ext h)

lemma interval_shift (t : Ticket) (n : ¬ special t) (j) (h : j < b.len t) :
    Shift (b.common t) (b.word q t) j := by
  let r := (b.split t).prodCongr (b.decode q t)
  have u := (Code.interval_moves (b.enc q t) j h).pull r
  apply (u.extra.pull (b.alone t)).transfer
  · rintro x y ⟨⟨a,c⟩,e⟩
    apply b.common_of n a _ e
    change b.label t x.1 - b.enc q t (b.decode q t (x.2 t)) =
      b.label t y.1 - b.enc q t (b.decode q t (y.2 t)) at c
    simpa only [offset,enc,Equiv.symm_apply_apply] using c
  · exact b.ordinary_word q t n

lemma shift (t : Ticket) (j) (h : j < b.len t) :
    Shift (b.common t) (b.word q t) j := by
  cases t with
  | tag i => exact b.tag_shift q i j h
  | next _ _ | total _ => exact b.interval_shift q _ (by simp [special]) _ h

lemma recover (t : Ticket) (m) (p : m ∈ t.can) (j) :
    Known (fun x y => b.common t x y ∧ b.see m x y) (b.word q t) j := by
  rintro x y ⟨h,v⟩
  have e := b.same (t := t) (b.knows_target h p v)
  by_cases s : special t
  · obtain ⟨i,rfl⟩ : ∃ i, t = .tag i := by
      cases t with
      | tag i => exact ⟨i,rfl⟩
      | next _ _ | total _ => exact s.elim
    have a : i ∈ site m := by
      simp only [Ticket.can,Set.mem_insert_iff,Set.mem_singleton_iff] at p
      rcases p with rfl|rfl <;> simp [site]
    rw [b.tag_word,b.tag_word,(b.visible.mp v).2 i a]
  · have u : b.offset t x = b.offset t y := by
      have k := h.1
      rw [aid,if_neg s] at k
      exact k
    rw [offset,offset,e] at u
    have a := congrArg Fin.val (sub_right_injective u)
    have w : x.2 t = y.2 t := Fin.ext a
    rw [b.ordinary_word q t s,b.ordinary_word q t s,w]

end Channel.Source
end
end GuardedDuality
