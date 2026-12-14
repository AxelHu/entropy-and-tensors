import PowerCover.Family

/-! Pull the pointwise cover back along all outgoing evaluations, including the identity. -/
namespace PowerCover.Family
universe u
variable {ι : Type u} {B C : ι → Type u} [∀ i, Group (B i)] [∀ i, Group (C i)]
variable [DecidableEq ι] (p : ∀ i, B i →* C i) {G : Type u} [Group G]
    (π : G →* (∀ i, B i)) (i : ι)

def chart : B i →* (Out p i → ∀ j, B j) :=
  MonoidHom.mk' (fun x a => Pi.mulSingle a.1 (a.2.val x)) (by
    intro x y
    funext a
    exact ((congrArg (Pi.mulSingle a.1) (map_mul a.2.val x y)).trans
      (Pi.mulSingle_mul _ _ _)))

lemma chart_inj : Function.Injective (chart p i) := by
  intro x y h
  exact Pi.mulSingle_injective i (congrFun h ⟨i,ident p i⟩)

omit [DecidableEq ι] in
def grid : (Out p i → G) →* (Out p i → ∀ j, B j) :=
  MonoidHom.mk' (fun w a => π (w a)) (fun _ _ => funext (fun _ => map_mul _ _ _))

def Stage := fiber (chart p i) (grid p π i)

def down : Stage p π i →* B i := left (chart p i) (grid p π i)

theorem down_onto (h : Function.Surjective π) : Function.Surjective (down p π i) := by
  apply left_surjective
  intro y
  choose x hx using fun a => h (y a)
  exact ⟨x,funext hx⟩

theorem stage_laws {s : List ℕ} (h : Laws s G) : Laws s (Stage p π i) :=
  fiber_laws _ _ (chart_inj p i) (power h _)

theorem down_quiet (q : Quiet ((total p).comp π)) : Quiet ((p i).comp (down p π i)) := by
  have per (x : Stage p π i) (hx : p i x.val.1 = 1) (a : Out p i) :
      ((total p).comp π) (x.val.2 a) = 1 := by
    have e : Pi.mulSingle a.1 (a.2.val x.val.1) = π (x.val.2 a) := congrFun x.property a
    rw [MonoidHom.comp_apply,← e]
    exact at_mark p _ _ (a.2.property _ hx)
  intro x y hx hy
  have eq : x.val.2 * y.val.2 = y.val.2 * x.val.2 :=
    funext (fun a => (q _ _ (per x hx a) (per y hy a)).eq)
  refine Subtype.ext (Prod.ext (chart_inj p i ?_) eq)
  change chart p i (x.val.1 * y.val.1) = chart p i (y.val.1 * x.val.1)
  have ex : chart p i x.val.1 = grid p π i x.val.2 := x.property
  have ey : chart p i y.val.1 = grid p π i y.val.2 := y.property
  rw [map_mul,map_mul,ex,ey,← map_mul,← map_mul,eq]

end PowerCover.Family
