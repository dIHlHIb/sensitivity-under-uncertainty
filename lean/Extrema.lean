import Depth

namespace Promise
variable {I α : Type} {P : Domain I} {g : Word I → α}
  {x : Word I} {k : Nat} {A : Family I} {f : Fn I}

abbrev AnyBlock {I : Type} : SetI I → Prop := fun _ => True

theorem hit {l : List I} {s : SetI I} (c : Cert P g x l) (h : Change P g x s) :
    ∃ i ∈ l, s i := by
  obtain ⟨y,d,e,u⟩ := h
  exact Classical.byContradiction fun no =>
    u (c y d fun i hi => e i fun a => no ⟨i,hi,a⟩)

theorem packing {l : List I} {r : List (SetI I)} (d : Independent r)
    (h : ∀ s ∈ r, ∃ i ∈ l, s i) : r.length ≤ l.length := by
  classical
  induction r generalizing l with
  | nil => simp
  | cons s r ih =>
    obtain ⟨i,m,e⟩ := h s (by simp)
    obtain ⟨sep,dr⟩ := List.pairwise_cons.mp d
    have bound := ih (l := l.erase i) dr (by
      intro t ht
      obtain ⟨j,mj,v⟩ := h t (List.mem_cons_of_mem _ ht)
      have ne : j ≠ i := by rintro rfl; exact sep t ht _ e v
      exact ⟨j,(List.mem_erase_of_ne ne).mpr mj,v⟩)
    rw [List.length_erase_of_mem m] at bound
    have := List.length_pos_of_mem m
    rw [List.length_cons]
    omega

theorem certPacking {shape : SetI I → Prop} (c : ∃ l, l.length ≤ k ∧ Cert P g x l) :
    AtMost P g x shape k := by
  obtain ⟨l,b,h⟩ := c
  intro r d u
  exact Nat.le_trans (packing d fun s hs => hit h (u s hs).2) b

theorem pathCert (t : Depth g P k) (hx : P x) :
    ∃ l, l.length ≤ k ∧ Cert P g x l := by
  induction t with
  | leaf e => exact ⟨[],Nat.zero_le _,fun y hy _ => e y x hy hx⟩
  | ask i c _ ih =>
    obtain ⟨l,b,h⟩ := ih (x i) ⟨hx,rfl⟩
    refine ⟨i::l,by rw [List.length_cons]; omega,fun y hy a =>
      h y ⟨hy,(a i (by simp)).symm⟩ fun j hj => a j (List.mem_cons_of_mem _ hj)⟩

theorem readAll (g : Word I → α) (P : Domain I) (l : List I) (cover : ∀ i, i ∈ l) :
    Depth g P l.length := by
  apply batch (m:=0) l (by simp)
  intro Q _ same
  apply Depth.leaf
  intro x y hx hy
  exact congrArg g (funext fun i => same x y hx hy i (cover i))

def Least (p : Nat → Prop) (n : Nat) := p n ∧ ∀ k, p k → n ≤ k

theorem least {p : Nat → Prop} (h : p k) : ∃ n, Least p n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases u : ∃ i, i < k ∧ p i
    · obtain ⟨i,b,e⟩ := u
      exact ih i b e
    exact ⟨k,h,fun j a => Nat.le_of_not_lt fun b => u ⟨j,b,a⟩⟩

structure Values (A : Family I) (f : Fn I) (S B K s bs C D : Nat) : Prop where
  tests : Least (Boolean A f Single) S
  packs : Least (Boolean A f AnyBlock) B
  certs : Least (BC A f) K
  singles : Least (Ternary A f Single) s
  blocks : Least (Ternary A f AnyBlock) bs
  costs : Least (TC A f) C
  queries : Least (Depth (output f) (Legal A)) D

theorem attained (A : Family I) (f : Fn I) (l : List I) (cover : ∀ i, i ∈ l) :
    ∃ S B K s bs C D, Values A f S B K s bs C D := by
  have d := readAll (output f) (Legal A) l cover
  have c : TC A f l.length := fun _ h => pathCert d h
  have r (shape : SetI I → Prop) : Ternary A f shape l.length :=
    fun x hx => certPacking (c x hx)
  obtain ⟨S,a⟩ := least (lower (r Single))
  obtain ⟨B,b⟩ := least (lower (r AnyBlock))
  obtain ⟨K,e⟩ := least (certLower c)
  obtain ⟨s,u⟩ := least (r Single)
  obtain ⟨bs,v⟩ := least (r AnyBlock)
  obtain ⟨C,w⟩ := least c
  obtain ⟨D,z⟩ := least d
  exact ⟨S,B,K,s,bs,C,D,a,b,e,u,v,w,z⟩

variable {S B K s bs C D : Nat}

theorem order (v : Values A f S B K s bs C D) :
    S ≤ B ∧ B ≤ K ∧ s ≤ bs ∧ bs ≤ C ∧ C ≤ D := by
  refine ⟨v.tests.2 _ ?_,v.packs.2 _ ?_,v.singles.2 _ ?_,v.blocks.2 _ ?_,v.costs.2 _ ?_⟩
  · intro x hx b r d h
    exact v.packs.1 x hx b r d fun a ha => ⟨trivial,(h a ha).2⟩
  · exact fun x hx b => certPacking (v.certs.1 x hx b)
  · intro x hx r d h
    exact v.blocks.1 x hx r d fun a ha => ⟨trivial,(h a ha).2⟩
  · exact fun x hx => certPacking (v.costs.1 x hx)
  exact fun _ h => pathCert v.queries.1 h

theorem comparison (A : Family I) (f : Fn I) (l : List I) (cover : ∀ i, i ∈ l) :
    ∃ S B K s bs C D, Values A f S B K s bs C D ∧
      S ≤ s ∧ s ≤ 2*S ∧ B ≤ bs ∧ bs ≤ 2*B ∧ K ≤ C ∧ C ≤ 2*K ∧ D ≤ 2*K*bs := by
  obtain ⟨S,B,K,s,bs,C,D,v⟩ := attained A f l cover
  exact ⟨S,B,K,s,bs,C,D,v,v.tests.2 _ (lower v.singles.1),
    v.singles.2 _ (upper v.tests.1),v.packs.2 _ (lower v.blocks.1),
    v.blocks.2 _ (upper v.packs.1),v.certs.2 _ (certLower v.costs.1),
    v.costs.2 _ (certUpper v.certs.1),v.queries.2 _ (depth v.certs.1 v.blocks.1)⟩

#print axioms comparison
#print axioms order
end Promise

namespace Promise

theorem finCover {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val,by simp,by simp [Fin.ext_iff]⟩

theorem finDistinct (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  simp only [List.getElem_finRange, ne_eq, Fin.ext_iff]
  exact Nat.ne_of_lt h

theorem finiteExample :
    ∃ S B K s bs C D, Values
      (I:=Fin 1) ⟨fun _ => True,⟨fun _ => False,trivial⟩,fun _ _ => trivial⟩
      (fun z => z 0) S B K s bs C D ∧
      S ≤ s ∧ s ≤ 2*S ∧ B ≤ bs ∧ bs ≤ 2*B ∧ K ≤ C ∧ C ≤ 2*K ∧ D ≤ 2*K*bs :=
  comparison _ _ (List.finRange 1) finCover

#print axioms finiteExample
end Promise
