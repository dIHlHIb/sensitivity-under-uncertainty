import Amplify
import Mix

namespace Promise.Cube
open Grid

variable {I : Type} [DecidableEq I] {d r : Nat} {R : SetI I} {f : Vec (Total I)}
  {l : List (SetI I)} {p : Grid.Fn}

theorem polyMix (u : List I) (cov : ∀ i, i ∈ u)
    (deg : Degree R d f) (nd : Independent l) (inc : Inside R l)
    (w : Int) (hp : Poly (2*r) p) (x : Total I) :
    Poly (2*(d*r)) (fun t => mix (p t) w l f x) := by
  induction l generalizing R d f with
  | nil => exact (Poly.const (f x)).up (Nat.zero_le _)
  | cons a l ih =>
    have e := (List.pairwise_cons.mp nd).2
    have m := next inc nd
    have left := ih deg e (fun b hb => inc _ (List.mem_cons_of_mem _ hb))
    simp only [mix]
    apply (left.scale w).add
    have h := lowerDegree u cov deg (inc a (by simp))
    cases d with
    | zero =>
      have z : change a f = fun _ => 0 := funext fun y => h [] .nil (by simp) (by simp) y
      have zero (s : List (SetI I)) (t : Int) :
          mix (p t) w s (fun _ => 0) x = 0 := by
        induction s with
        | nil => rfl
        | cons b s j =>
          have e0 : change b (fun _ => 0) = fun _ => 0 := by funext; simp [change]
          simp [mix,e0,j]
      simp only [z,zero,Int.mul_zero]
      exact (Poly.const _).up (Nat.zero_le _)
    | succ d =>
      have low : Degree (Avoid R a) d (change a f) :=
        fun s ds hs ls => h _ ds hs ls
      exact (hp.mul (ih low e m)).up (by rw [Nat.succ_mul d r]; omega)

theorem polySlope (u : List I) (cov : ∀ i, i ∈ u)
    (deg : Degree R (d+1) f) (nd : Independent l) (inc : Inside R l)
    (w : Int) (hp : Poly (2*r) p) (x : Total I) :
    Poly (2*(d*r)) (fun t => slope (p t) w l f x) := by
  induction l with
  | nil => exact (Poly.const 0).up (Nat.zero_le _)
  | cons a l ih =>
    have e := (List.pairwise_cons.mp nd).2
    have left := ih e (fun b hb => inc _ (List.mem_cons_of_mem _ hb))
    have low : Degree (Avoid R a) d (change a f) :=
      fun s ds hs ls => lowerDegree u cov deg (inc a (by simp)) _ ds hs ls
    exact (left.scale w).add (polyMix u cov low e (next inc nd) w hp x)

theorem liftBlocks (u : List I) (cov : ∀ i, i ∈ u)
    (deg : Degree (fun _ => True) (d+1) f) (nd : Independent l)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : Total I)
    (z : f x = 0) (ch : ∀ a ∈ l, f (toggle a x) = 1) :
    Lift (d+1) l.length := by
  intro r w p hr hw hp
  let P := fun t => t*t*p t
  have hP : Poly (2*r) P := ((Poly.var.mul Poly.var).mul hp).up (by omega)
  let q := fun t => p t * slope (P t) w l f x
  have hq := hp.mul (polySlope u cov deg nd (fun _ _ _ _ => trivial) w hP x)
  refine ⟨w^l.length,q,Nat.pow_pos hw,hq.up (by rw [Nat.succ_mul d r]; omega),?_,?_⟩
  · have a := congrArg Int.natAbs (slopeZero w l f x z ch)
    rw [← Int.natCast_pow,Int.natAbs_mul,Int.natAbs_mul] at a
    change w * (slope 0 w l f x).natAbs = l.length * w^l.length at a
    unfold q
    rw [show P 0 = 0 by simp [P],Int.natAbs_mul,Nat.mul_comm (p 0).natAbs,← Nat.mul_assoc,a]
  intro t ht
  have a := avgBound w (P t) ht.1 ht.2 l f hf x
  rw [divides _ _ _ _ _ z] at a
  unfold Admissible q
  rw [Int.natCast_pow,← Int.mul_assoc]
  exact a

theorem fourth (u : List I) (cov : ∀ i, i ∈ u) : FourthPower I := by
  classical
  intro g s sen x l sep h
  obtain ⟨r,nd,len,ch,_⟩ := shrink sep h
  let a := fun y => decide (g y ≠ g x)
  let f := indicator a
  have deg : Degree (fun _ => True) (s*s) f := by
    apply degree sen
    intro y z ne e
    exact ne (by simp [a,e])
  have z : f x = 0 := by simp [f,indicator,a]
  have hit (b) (hb : b ∈ r) : f (toggle b x) = 1 := by simp [f,indicator,a]; exact fun e => ch b hb (propext e)
  have hf (y) : 0 ≤ f y ∧ f y ≤ 1 := by unfold f indicator; split <;> decide
  rw [← len,show s^4 = s*s*(s*s) by simp [Nat.pow_succ,Nat.mul_assoc]]
  generalize e : s*s = d at deg ⊢
  cases d with
  | zero =>
    cases r with
    | nil => simp
    | cons b r =>
      have t := lowerDegree (a:=b) u cov deg (by intros; trivial) [] .nil (by simp) (by simp) x
      simp [alt,change,hit b (by simp),z] at t
  | succ d => exact exactBound (by omega) (liftBlocks u cov deg nd hf x z hit)

#print axioms liftBlocks
#print axioms fourth
end Promise.Cube
