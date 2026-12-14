import PowerCover.Functor

/-! The simultaneous marked cover theorem. -/
namespace PowerCover.Family
universe u
variable {ι : Type u} {B C : ι → Type u} [∀ i, Group (B i)] [∀ i, Group (C i)]

theorem natural_cover [Finite ι] [∀ i, Finite (B i)] [∀ i, Finite (C i)]
    (p : ∀ i, B i →* C i) {d : ℕ} (h : ∀ i, derivedSeries (C i) d = ⊥)
    (onto : ∀ i, Function.Surjective (p i)) (quiet : ∀ i, Quiet (p i)) :
    ∃ (s : List ℕ) (T : ι → Type u) (_ : ∀ i, Group (T i)) (_ : ∀ i, Finite (T i))
       (e : ∀ i, T i →* B i) (F : ∀ {i j}, Arrow p i j → (T i →* T j)),
      s.length = d ∧ (∀ i, Laws s (T i)) ∧ (∀ i, Function.Surjective (e i)) ∧
      (∀ i, Quiet ((p i).comp (e i))) ∧
      (∀ i, F (ident p i) = MonoidHom.id _) ∧
      (∀ {i j k} (f : Arrow p i j) (g : Arrow p j k), F (compose f g) = (F g).comp (F f)) ∧
      (∀ {i j} (f : Arrow p i j), (e j).comp (F f) = f.val.comp (e i)) ∧
      (∀ {i j} (f : Arrow p i j), Function.Surjective f.val → Function.Surjective (F f)) := by
  classical
  obtain ⟨G,_,_,s,π,len,law,q,r⟩ := common p h onto quiet
  exact ⟨s,fun i => ↥(Stage p π i),fun _ => inferInstance,fun _ => inferInstance,down p π,
    fun {_ _} f => send π f,len,fun i => stage_laws p π i law,fun i => down_onto p π i q,
    fun i => down_quiet p π i r,send_ident π p,fun f g => send_comp π f g,
    fun f => natural π f,fun f => send_onto π q f⟩

end PowerCover.Family
