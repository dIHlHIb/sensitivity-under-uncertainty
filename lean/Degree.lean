import Balance

namespace Promise.Cube
variable {I : Type} [DecidableEq I]

def alt : List I → Vec (Total I) → Vec (Total I)
  | [], f, x => f x
  | i::l, f, x => alt l f x - alt l f (flip i x)

def parity : List I → Total I → Bool
  | [], _ => false
  | i::l, x => if x i then !(parity l x) else parity l x

def painted (l : List I) (g : Total I → Bool) (x : Total I) :=
  if parity l x then !(g x) else g x

theorem par_out {i : I} {l : List I} (h : i ∉ l) (x : Total I) :
    parity l (flip i x) = parity l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [parity,flip_other (Ne.symm h.1),ih h.2]

theorem par_in {i : I} {l : List I} (d : l.Nodup) (h : i ∈ l) (x : Total I) :
    parity l (flip i x) = !(parity l x) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp h with rfl|e
    · simp [parity,par_out a]; cases x i <;> simp
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [parity,flip_other ne,ih b e]; cases x j <;> simp

omit [DecidableEq I] in
theorem balance_eq {v : List (Total I)} {c p : Total I → Bool}
    (h : ∀ x ∈ v, c x = p x) : balance v c = balance v p := by
  unfold balance
  rw [List.filter_congr h, List.filter_congr (p:=fun x => !(c x)) (q:=fun x => !(p x))
      (fun x hx => by simp [h x hx])]

def indicator (g : Total I → Bool) : Vec (Total I) := fun x => if g x then 1 else 0

theorem alternating {l : List I} (d : l.Nodup) (g : Total I → Bool) (x : Total I) :
    balance (vertices l x) (painted l g) =
      let a := 2 * alt l (indicator g) x - (if l.isEmpty then 1 else 0)
      if parity l x then -a else a := by
  induction l generalizing x with
  | nil => cases e : g x <;> simp [vertices,balance,painted,parity,alt,indicator,e]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have step (y : Total I) :
        balance (vertices l y) (painted (i::l) g) =
          if !y i then balance (vertices l y) (painted l g)
          else -balance (vertices l y) (painted l g) := by
      cases e : y i
      case true =>
        have u : balance (vertices l y) (painted (i::l) g) =
            balance (vertices l y) (fun t => !(painted l g t)) := by
          apply balance_eq
          intro t ht
          simp [painted,parity,fixed a ht,e]
          cases parity l t <;> simp
        rw [u]
        simp [balance,Int.neg_sub]; try rfl
      simp only [Bool.not_false,if_true]
      apply balance_eq
      intro t ht
      simp [painted,parity,fixed a ht,e]
    rw [vertices,show ∀ u v : List (Total I), ∀ c, balance (u++v) c = balance u c + balance v c
      from by intros; simp [balance,List.filter_append]; omega,step,step,ih b,ih b]
    simp only [parity,par_out a,flip_here,alt,List.isEmpty_cons]
    cases x i <;> cases parity l x <;> simp <;> omega

def Degree (R : SetI I) (d : Nat) (f : Vec (Total I)) :=
  ∀ l : List I, l.Nodup → (∀ i ∈ l, R i) → d < l.length → ∀ x, alt l f x = 0

theorem degree {g : Total I → Prop} {s : Nat}
    (sen : CubeBound g Single s) (a : Total I → Bool)
    (eq : ∀ x y, a x ≠ a y → g x ≠ g y) :
    Degree (fun _ => True) (s*s) (indicator a) := by
  intro l d _ big x
  have sparse (y) : (l.filter (same (painted l a) y)).length ≤ s := by
    let r := l.filter (same (painted l a) y)
    have nd : r.Nodup := d.sublist List.filter_sublist
    have h := sen y (r.map fun i j => j = i) (List.pairwise_map.mpr (nd.imp (by
      intro i j ne z u v; exact ne (u.symm.trans v)))) (by
        intro t ht
        obtain ⟨i,m,rfl⟩ := List.mem_map.mp ht
        obtain ⟨hi,e⟩ := List.mem_filter.mp m
        refine ⟨fun _ _ p q => p.trans q.symm,flip i y,fun j ne => (flip_other ne y).symm,eq _ _ ?_⟩
        intro u
        simp [same,painted,par_in d hi,u] at e
        cases h : parity l y <;> simp [h] at e)
    rw [List.length_map] at h
    exact h
  have t := balanced d x _ sparse big
  rw [alternating d] at t
  have ne : l.isEmpty = false := by cases l <;> simp_all
  cases h : parity l x <;> simp [h,ne] at t <;> omega

#print axioms degree
end Promise.Cube
