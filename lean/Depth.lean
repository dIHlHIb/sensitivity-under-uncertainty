import Certificates
namespace Promise
variable {I α β : Type} {A : Family I} {f : Fn I} {K B : Nat}
abbrev Domain (I : Type) := Word I → Prop
-- Existence of a decision tree of height at most n on a domain P.
inductive Depth (g : Word I → α) : Domain I → Nat → Prop where
  | leaf {P n} : (∀ x y, P x → P y → g x = g y) → Depth g P n
  | ask {P n m} (i : I) : m+1 ≤ n →
      (∀ a, Depth g (fun x => P x ∧ x i = a) m) → Depth g P n

theorem batch {P : Domain I} {g : Word I → α} {n m : Nat} (l : List I)
    (b : m + l.length ≤ n)
    (h : ∀ Q : Domain I, (∀ x, Q x → P x) → (∀ x y, Q x → Q y → Agree l x y) → Depth g Q m) :
    Depth g P n := by
  induction l generalizing P n with
  | nil =>
    have d := h P (fun _ a => a) (by intro x y _ _ i hi; contradiction)
    cases d with
    | leaf e => exact .leaf e
    | ask i c t => exact .ask i (by simp at b; omega) t
  | cons i l ih =>
    rw [List.length_cons] at b
    apply Depth.ask (m:=m+l.length) i (by omega)
    intro a
    apply ih (by omega)
    intro Q sub agree
    apply h Q (fun x hx => (sub x hx).1)
    intro x y hx hy j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (sub x hx).2.trans (sub y hy).2.symm
    exact agree x y hx hy j hj

def Round (A : Family I) (f : Fn I) (b : Bool) (P : Domain I) (past : List (SetI I)) :=
  Independent past ∧ (∀ x, P x → Legal A x) ∧
  (∀ s ∈ past, ∀ i, s i → ∀ x y, P x → P y → x i = y i) ∧
  (∀ y, P y → ¬Stable f y b → ∀ s ∈ past, Change (Legal A) (output f) y s)

theorem color (cert : BC A f K) (blocks : Ternary A f (fun _ => True) B)
    (b : Bool) (P : Domain I) (past : List (SetI I)) (r : Round A f b P past)
    (fuel : Nat) (len : past.length + fuel = B) : Depth (test f b) P (K*fuel) := by
  classical
  by_cases pos : ∃ x, P x ∧ Stable f x b
  · by_cases neg : ∃ y, P y ∧ ¬Stable f y b
    · obtain ⟨x,hx,sx⟩ := pos
      obtain ⟨y,hy,ny⟩ := neg
      obtain ⟨nd,leg,agree,change⟩ := r
      obtain ⟨l,c,force⟩ := positive cert (leg x hx) sx
      let fresh := fun i => i ∈ l ∧ x i ≠ none ∧ ∀ s ∈ past, ¬s i
      have ni : Independent (fresh::past) := List.pairwise_cons.mpr
        ⟨fun s hs i hi => hi.2.2 s hs,nd⟩
      have next (z : Word I) (hz : P z) (nz : ¬ Stable f z b) :
          ∀ s ∈ fresh::past, Change (Legal A) (output f) z s := by
        intro s hs
        rcases List.mem_cons.mp hs with e|h
        · subst s
          let u : Word I := fun i => if fresh i then x i else z i
          have good : Stable f u b := by
            apply force
            intro i hi ne
            unfold u; split
            · rfl
            next no =>
              apply Classical.byContradiction
              intro diff
              exact no ⟨hi,ne,fun s hs g => diff (agree s hs i g x z hx hz)⟩
          refine ⟨u,A.down (leg z hz) ?_,?_,?_⟩
          · intro i h; change u i = none at h; unfold u at h; split at h
            next hi => exact (hi.2.1 h).elim
            exact h
          · intro i h; exact (if_neg h).symm
          intro eq; apply nz
          exact Eq.mp (congrFun eq b) good
        exact change z hz nz s h
      have lim := blocks y (leg y hy) _ ni (fun s hs => ⟨trivial,next y hy ny s hs⟩)
      rw [List.length_cons] at lim
      cases fuel with
      | zero => omega
      | succ j =>
        apply batch (m:=K*j) l (by rw [Nat.mul_succ]; omega)
        intro Q sub same
        refine color cert blocks b Q (fresh::past) ⟨ni,fun z h => leg z (sub z h),?_,
          fun z h => next z (sub z h)⟩ j (by rw [List.length_cons]; omega)
        intro s hs i hi u v hu hv
        rcases List.mem_cons.mp hs with e|e
        · subst s; exact same u v hu hv i hi.1
        exact agree s e i hi u v (sub u hu) (sub v hv)
    apply Depth.leaf
    intro x y hx hy
    apply propext
    exact ⟨fun _ => Classical.byContradiction (fun h => neg ⟨y,hy,h⟩),
      fun _ => Classical.byContradiction (fun h => neg ⟨x,hx,h⟩)⟩
  apply Depth.leaf
  intro x y hx hy
  apply propext
  exact ⟨fun g => (pos ⟨x,hx,g⟩).elim,fun g => (pos ⟨y,hy,g⟩).elim⟩
termination_by fuel

theorem both {P : Domain I} {n m} (d : Depth (test f false) P n)
    (h : ∀ Q : Domain I, (∀ x, Q x → P x) → Depth (test f true) Q m) :
    Depth (output f) P (n+m) := by
  induction d with
  | @leaf P n eq =>
    have d' := h P (fun _ a => a)
    clear h
    induction d' with
    | leaf e =>
      apply Depth.leaf
      intro x y hx hy; funext b; cases b
      · exact eq x y hx hy
      exact e x y hx hy
    | @ask Q v j i b _ ih =>
      apply Depth.ask (m:=n+j) i (by omega)
      intro a; exact ih a (fun x y hx hy => eq x y hx.1 hy.1)
  | @ask P n j i b _ ih =>
    apply Depth.ask (m:=j+m) i (by omega)
    intro a; exact ih a (fun Q s => h Q (fun x hx => (s x hx).1))

theorem depth (cert : BC A f K) (blocks : Ternary A f (fun _ => True) B) :
    Depth (output f) (Legal A) (2*K*B) := by
  have d (b : Bool) (P : Domain I) (leg : ∀ x, P x → Legal A x) :
      Depth (test f b) P (K*B) :=
    color cert blocks b P [] ⟨.nil,leg,by simp,by simp⟩ B (by simp)
  rw [Nat.mul_assoc,Nat.two_mul]
  exact both (d false _ (fun _ h => h)) (d true)
#print axioms color
#print axioms depth
end Promise

-- Reports for the named results.
#print axioms Promise.batch
#print axioms Promise.both
