import PowerCover.Diagram

/-! All arrows lift at once, with composition and identities on the nose. -/
namespace PowerCover.Family
universe u
variable {ι : Type u} {B C : ι → Type u} [∀ i, Group (B i)] [∀ i, Group (C i)]
variable {p : ∀ i, B i →* C i} {G : Type u} [Group G] (π : G →* (∀ i, B i)) {i j k : ι}

def pre (f : Arrow p i j) (a : Out p j) : Out p i := ⟨a.1,compose f a.2⟩

lemma pre_inj (f : Arrow p i j) (h : Function.Surjective f.val) :
    Function.Injective (pre f) := by
  rintro ⟨a,g⟩ ⟨b,k⟩ he
  obtain rfl : a = b := congrArg Sigma.fst he
  have e : compose f g = compose f k := by
    simpa only [pre,Sigma.mk.injEq,heq_eq_eq,true_and] using he
  have : g = k := by
    apply Subtype.ext
    ext x
    obtain ⟨y,rfl⟩ := h x
    exact congrArg (fun t : Arrow p i a => t.val y) e
  rw [this]

variable [DecidableEq ι]

def send (f : Arrow p i j) : Stage p π i →* Stage p π j :=
  MonoidHom.mk' (fun x => ⟨(f.val x.val.1,x.val.2 ∘ pre f),by
    funext a
    exact congrFun x.property (pre f a)⟩)
    (fun x y => Subtype.ext (Prod.ext (f.val.map_mul _ _) rfl))

theorem natural (f : Arrow p i j) :
    (down p π j).comp (send π f) = f.val.comp (down p π i) := rfl

theorem send_ident (p : ∀ i, B i →* C i) (i : ι) :
    send π (ident p i) = MonoidHom.id _ := rfl

theorem send_comp (f : Arrow p i j) (g : Arrow p j k) :
    send π (compose f g) = (send π g).comp (send π f) := rfl

theorem send_onto (h : Function.Surjective π) (f : Arrow p i j)
    (onto : Function.Surjective f.val) : Function.Surjective (send π f) := by
  classical
  intro y
  obtain ⟨x,hx⟩ := onto y.val.1
  choose σ hσ using h
  let w : Out p i → G := Function.extend (pre f) y.val.2 (σ ∘ chart p i x)
  have hw (a : Out p j) : w (pre f a) = y.val.2 a := (pre_inj f onto).extend_apply _ _ _
  have check : chart p i x = grid p π i w := by
    funext a
    change chart p i x a = π (w a)
    by_cases h : ∃ b, pre f b = a
    · obtain ⟨b,rfl⟩ := h
      rw [hw]
      change Pi.mulSingle b.1 (b.2.val (f.val x)) = _
      rw [hx]
      exact congrFun y.property b
    · simp only [w,Function.extend,dif_neg h,Function.comp_apply,hσ]
  exact ⟨⟨(x,w),check⟩,Subtype.ext (Prod.ext hx (funext hw))⟩

end PowerCover.Family
