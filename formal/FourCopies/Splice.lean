import FourCopies.Pair

/-! Gluing two congruences along a direct product decomposition. -/
namespace FourCopies

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

structure Split (f : R →+* S) (g : R →+* T) : Prop where
  merge : ∀ a b, ∃ x, f x = a ∧ g x = b
  detect : ∀ x y, f x = f y → g x = g y → x = y

variable {f : R →+* S} {g : R →+* T}

theorem Split.block (p : Split f g) :
    Split (f.mapMatrix (m:=Fin 2)) (g.mapMatrix (m:=Fin 2)) where
  merge a b := by
    choose x hx hx' using fun i j => p.merge (a i j) (b i j)
    exact ⟨Matrix.of x,Matrix.ext hx,Matrix.ext hx'⟩
  detect x y h k := by
    ext i j
    exact p.detect _ _ (congrArg (fun a : Two S => a i j) h)
      (congrArg (fun a : Two T => a i j) k)

theorem twin_map (f : R →+* S) (a : R) :
    f.mapMatrix (twin a) = twin (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twin,join]

variable [StarRing R] [StarRing S] [StarRing T]

def Preserves (f : R →+* S) : Prop := ∀ a, f (star a) = star (f a)

theorem Preserves.block (s : Preserves f) :
    Preserves (f.mapMatrix (m:=Fin 2)) := by
  intro a
  ext i j
  exact s (a j i)

theorem Split.combine (p : Split f g) (s : Preserves f) (t : Preserves g)
    {a b : R} (l : Similar (f a) (f b)) (r : Similar (g a) (g b)) :
    Similar a b := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  obtain ⟨z,xz,yz⟩ := p.merge x y
  refine ⟨z,p.detect _ _ ?_ ?_⟩
  · rw [map_mul,map_mul,s,xz,hx]
  · rw [map_mul,map_mul,t,yz,hy]

theorem Split.four (p : Split f g) (s : Preserves f) (t : Preserves g)
    {e : R} (l : Similar 1 (twin (twin (f e)))) (r : Similar 1 (twin (twin (g e)))) :
    Similar 1 (twin (twin e)) := by
  apply p.block.block.combine s.block.block t.block.block
  · rwa [map_one,twin_map,twin_map]
  · rwa [map_one,twin_map,twin_map]

theorem Preserves.ac (s : Preserves f) {a b : R}
    (h : Similar (join a (-a)) (join b (-b))) :
    Similar (join (f a) (-f a)) (join (f b) (-f b)) := by
  obtain ⟨x,hx⟩ := h
  have m (y : R) : f.mapMatrix (join y (-y)) = join (f y) (-f y) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [join]
  have v := congrArg (f.mapMatrix (m:=Fin 2)) hx
  rw [map_mul,map_mul,s.block,m,m] at v
  exact ⟨_,v⟩

end FourCopies
