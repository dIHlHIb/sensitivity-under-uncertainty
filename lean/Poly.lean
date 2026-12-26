import Std

namespace Promise.Grid

abbrev Fn := Int → Int

inductive Poly : Nat → Fn → Prop where
  | const (a : Int) : Poly 0 (fun _ => a)
  | var : Poly 1 (fun x => x)
  | sub {n f g} : Poly n f → Poly n g → Poly n (fun x => f x - g x)
  | mul {m n f g} : Poly m f → Poly n g → Poly (m+n) (fun x => f x * g x)
  | up {m n f} : Poly m f → m ≤ n → Poly n f

variable {m n : Nat} {f g : Fn}

theorem Poly.scale (a : Int) (h : Poly n f) : Poly n (fun x => a*f x) := by
  simpa using (Poly.const a).mul h

theorem Poly.add (h : Poly n f) (t : Poly n g) : Poly n (fun x => f x + g x) := by
  simpa using h.sub (t.scale (-1))

def step (f : Fn) : Fn := fun x => f (x+1) - f x

theorem Poly.shift (h : Poly n f) : Poly n (fun x => f (x+1)) := by
  induction h with
  | const a => exact .const _
  | var => exact Poly.var.add ((Poly.const _).up (by decide))
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | up _ e a => exact a.up e

theorem Poly.constant (h : Poly n f) (a : n = 0) : ∀ x, f x = f 0 := by
  induction h with
  | const _ => simp
  | var => contradiction
  | sub _ _ i j => simp [i a,j a]
  | mul _ _ i j => intro x; dsimp only; rw [i (by omega) x,j (by omega) x]
  | up _ _ i => exact i (by omega)

theorem Poly.lower (h : Poly n f) : Poly (n-1) (step f) := by
  induction h with
  | const a => unfold step; simp; exact Poly.const 0
  | var =>
    have : step (fun x => x) = fun _ => 1 := by funext x; simp [step]; omega
    rw [this]
    exact .const _
  | @sub n f g _ _ i j =>
    have e : step (fun x => f x - g x) = fun x => step f x - step g x := by
      funext x; simp only [step]; omega
    rw [e]; exact i.sub j
  | @mul m n f g a b i j =>
    have e : step (fun x => f x * g x) =
        fun x => step f x * g (x+1) + f x * step g x := by
      funext x; simp only [step,Int.sub_mul,Int.mul_sub]; omega
    rw [e]
    apply Poly.add
    · by_cases u : m = 0
      · have z : step f = fun _ => 0 := by
          funext x; unfold step; rw [a.constant u (x+1),a.constant u x]; simp
        simp [z]; exact (Poly.const 0).up (by omega)
      exact (i.mul b.shift).up (by omega)
    by_cases u : n = 0
    · have z : step g = fun _ => 0 := by
        funext x; unfold step; rw [b.constant u (x+1),b.constant u x]; simp
      simp [z]; exact (Poly.const 0).up (by omega)
    exact (a.mul j).up (by omega)
  | up _ _ i => exact i.up (by omega)

def diff : Nat → Fn → Fn
  | 0, f => f
  | n+1, f => diff n (step f)

theorem vanish (h : Poly m f) (lt : m < n) : ∀ y, diff n f y = 0 := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    rw [diff]
    by_cases a : m = 0
    · have e : step f = fun _ => 0 := by
        funext x; unfold step; rw [h.constant a (x+1),h.constant a x]; simp
      rw [e]
      clear ih
      induction n with
      | zero => simp [diff]
      | succ n ih =>
        have z : step (fun _ => 0) = fun _ => 0 := by funext; simp [step]
        rw [diff,z]; exact ih (by omega)
    exact ih h.lower (by omega)

#print axioms vanish
end Promise.Grid
