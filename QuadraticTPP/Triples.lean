import QuadraticTPP.Extension

/-! The three canonical subgroups. -/
noncomputable section
namespace QuadraticTPP.Pencil
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] (d : Pencil V W)

def X : Multiplicative V →* d.E :=
  MonoidHom.mk' (fun a => ⟨a.toAdd,0,0⟩) (by
    intro a b
    ext <;> simp)

def Y : Multiplicative V →* d.E :=
  MonoidHom.mk' (fun a => ⟨0,a.toAdd,0⟩) (by
    intro a b
    ext <;> simp)

def Z : Multiplicative V →* d.E :=
  MonoidHom.mk' (fun a => ⟨a.toAdd,a.toAdd,d.q a.toAdd⟩) (by
    intro a b
    ext <;> simp [d.pol])

lemma quotient (x y z : Multiplicative V)
    (h : d.X x * d.Y y * d.Z z = 1) :
    x.toAdd = -z.toAdd ∧ y.toAdd = -z.toAdd ∧ d.q z.toAdd = 0 := by
  have hx := congrArg E.x h
  have hy := congrArg E.y h
  have hz := congrArg E.t h
  simp [X,Y,Z,MonoidHom.mk'] at hx hy hz
  obtain e := eq_neg_of_add_eq_zero_left hx
  obtain e' := eq_neg_of_add_eq_zero_left hy
  refine ⟨e,e',?_⟩
  rw [e', show d.B x.toAdd (-z.toAdd) = -d.B x.toAdd z.toAdd by
        exact eq_neg_of_add_eq_zero_left (by rw [← d.right, neg_add_cancel, zright])] at hz
  simpa [add_right_comm] using hz

lemma tpp (hq : ∀ x : V, d.q x = 0 → x = 0) :
    TPP d.X.range d.Y.range d.Z.range := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ e
  obtain ⟨hx,hy,hz⟩ := d.quotient x y z e
  have ez : z = 1 := hq z.toAdd hz
  have ex : x = 1 := (show x.toAdd = 0 by simp [hx,ez])
  have ey : y = 1 := (show y.toAdd = 0 by simp [hy,ez])
  simp [ez,ex,ey]

lemma triple_size :
    Nat.card d.X.range = Nat.card V ∧ Nat.card d.Y.range = Nat.card V ∧
    Nat.card d.Z.range = Nat.card V := by
  have x : Function.Injective d.X := fun _ _ h => congrArg E.x h
  have y : Function.Injective d.Y := fun _ _ h => congrArg E.y h
  have z : Function.Injective d.Z := fun _ _ h => congrArg E.x h
  exact ⟨Nat.card_congr (MonoidHom.ofInjective x).symm.toEquiv,
    Nat.card_congr (MonoidHom.ofInjective y).symm.toEquiv,
    Nat.card_congr (MonoidHom.ofInjective z).symm.toEquiv⟩

end QuadraticTPP.Pencil
