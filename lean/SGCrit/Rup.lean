import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Order.Basic

/-!
# A small checker for clausal refutations (reverse unit propagation with hints)

Clauses are lists of nonzero integers (DIMACS literals: `v` for the variable `v`, `-v` for its negation). A
refutation is a list of steps in the LRAT format restricted to RUP steps: each step adds a clause together with the
identifiers of the clauses that unit propagation uses to refute its negation (the hints), or deletes clauses. The
checker `run` ignores deletions (keeping clauses is sound) and succeeds when the empty clause is added. It is defined
by structural recursion, so the kernel evaluates it (`decide +kernel`); `unsat_of_run` shows that a successful run
refutes the starting clause list: no assignment satisfies all its clauses.
-/

namespace SGCrit.RUP

/-- A literal is true under an assignment of the variables. -/
def litTrue (a : ℕ → Bool) (l : ℤ) : Bool := if 0 < l then a l.natAbs else !(a l.natAbs)

/-- A clause is true when one of its literals is true. -/
def clauseTrue (a : ℕ → Bool) (c : List ℤ) : Bool := c.any (litTrue a)

/-- The clause with identifier `h` in a list of identified clauses (the first one). -/
def find : List (ℕ × List ℤ) → ℕ → Option (List ℤ)
  | [], _ => none
  | (i, c) :: db, h => if i = h then some c else find db h

theorem find_mem : ∀ {db : List (ℕ × List ℤ)} {h : ℕ} {c : List ℤ}, find db h = some c → ∃ i, (i, c) ∈ db
  | [], _, _, hf => by simp [find] at hf
  | (i, c') :: db, h, c, hf => by
    simp only [find] at hf
    split_ifs at hf with hi
    · cases hf
      exact ⟨i, List.mem_cons.mpr (Or.inl rfl)⟩
    · obtain ⟨j, hj⟩ := find_mem hf
      exact ⟨j, List.mem_cons.mpr (Or.inr hj)⟩

/-- Unit propagation along the hints: the literals of `tau` are assumed true. From each hint clause the literals
whose negation is assumed are dropped; if none is left, this is a conflict (success); if exactly one is left, it is
assumed in turn; otherwise the check fails. -/
def propagate (db : List (ℕ × List ℤ)) : List ℤ → List ℕ → Bool
  | _, [] => false
  | tau, h :: hs =>
    match find db h with
    | none => false
    | some c =>
      match c.filter (fun l => !(tau.contains (-l))) with
      | [] => true
      | [l] => propagate db (l :: tau) hs
      | _ :: _ :: _ => false

/-- The reverse-unit-propagation check of a clause: propagation from its negation reaches a conflict. -/
def rup (db : List (ℕ × List ℤ)) (c : List ℤ) (hints : List ℕ) : Bool :=
  propagate db (c.map (fun l => -l)) hints

/-- A step of a refutation: add a clause with its identifier and hints, or delete clauses. -/
inductive Step
  | add (id : ℕ) (c : List ℤ) (hints : List ℕ)
  | del

/-- Check the steps; succeed when the empty clause is added. -/
def run : List (ℕ × List ℤ) → List Step → Bool
  | _, [] => false
  | db, Step.add i c hints :: rest => rup db c hints && (c.isEmpty || run ((i, c) :: db) rest)
  | db, Step.del :: rest => run db rest

theorem litTrue_neg (a : ℕ → Bool) (l : ℤ) (hl : l ≠ 0) : litTrue a (-l) = !(litTrue a l) := by
  unfold litTrue
  rw [Int.natAbs_neg]
  rcases Int.lt_or_gt_of_ne hl with h | h
  · rw [ite_eq_left (show (0 : ℤ) < -l by omega), ite_eq_right (show ¬ (0 : ℤ) < l by omega), Bool.not_not]
  · rw [ite_eq_right (show ¬ (0 : ℤ) < -l by omega), ite_eq_left (show (0 : ℤ) < l from h)]

/-- Soundness of propagation: if an assignment satisfies every clause of the database (whose literals are nonzero)
and makes every literal of `tau` true, then propagation does not succeed. -/
theorem propagate_sound (db : List (ℕ × List ℤ)) (a : ℕ → Bool)
    (hdb : ∀ i c, (i, c) ∈ db → clauseTrue a c = true) (hnz : ∀ i c, (i, c) ∈ db → ∀ l ∈ c, l ≠ 0) :
    ∀ (hs : List ℕ) (tau : List ℤ), (∀ l ∈ tau, litTrue a l = true) → propagate db tau hs = true → False
  | [], tau, _, hp => by simp [propagate] at hp
  | h :: hs, tau, htau, hp => by
    simp only [propagate] at hp
    split at hp
    · exact Bool.false_ne_true hp
    · rename_i c hc
      obtain ⟨i, hi⟩ := find_mem hc
      have hcl := hdb i c hi
      have hnzc := hnz i c hi
      -- the literals of `c` whose negation is assumed are false
      have hfalse : ∀ l ∈ c, (tau.contains (-l)) = true → litTrue a l = false := by
        intro l hl ht
        have h1 := htau (-l) (by simpa using ht)
        rw [litTrue_neg a l (hnzc l hl)] at h1
        simpa using h1
      split at hp
      · rename_i hnil
        unfold clauseTrue at hcl
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hcl
        have hnotin : l ∉ c.filter (fun l => !(tau.contains (-l))) := by
          rw [hnil]
          simp
        rw [List.mem_filter] at hnotin
        have ht : (tau.contains (-l)) = true := by
          by_contra hc'
          exact hnotin ⟨hl, by simpa using hc'⟩
        rw [hfalse l hl ht] at hlt
        exact Bool.false_ne_true hlt
      · rename_i l hone
        apply propagate_sound db a hdb hnz hs (l :: tau) _ hp
        intro l' hl'
        rcases List.mem_cons.mp hl' with he | hl'
        · -- the unit literal is true: the true literal of `c` survives the filter, so it is the unit literal
          rw [he]
          unfold clauseTrue at hcl
          obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hcl
          by_cases hmf : (tau.contains (-m)) = true
          · rw [hfalse m hm hmf] at hmt
            exact absurd hmt Bool.false_ne_true
          · have hmin : m ∈ c.filter (fun l => !(tau.contains (-l))) :=
              List.mem_filter.mpr ⟨hm, by simpa using hmf⟩
            rw [hone, List.mem_singleton] at hmin
            rw [← hmin]
            exact hmt
        · exact htau l' hl'
      · exact Bool.false_ne_true hp

theorem rup_sound (db : List (ℕ × List ℤ)) (a : ℕ → Bool)
    (hdb : ∀ i c, (i, c) ∈ db → clauseTrue a c = true) (hnz : ∀ i c, (i, c) ∈ db → ∀ l ∈ c, l ≠ 0)
    (c : List ℤ) (hcnz : ∀ l ∈ c, l ≠ 0) (hints : List ℕ) (h : rup db c hints = true) :
    clauseTrue a c = true := by
  by_contra hc
  apply propagate_sound db a hdb hnz hints (c.map (fun l => -l)) _ h
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  rw [litTrue_neg a m (hcnz m hm)]
  have hf : litTrue a m = false := by
    unfold clauseTrue at hc
    by_contra hm'
    exact hc (List.any_eq_true.mpr ⟨m, hm, by simpa using hm'⟩)
  simp [hf]

/-- Every added clause has nonzero literals. -/
def stepsNZ : List Step → Bool
  | [] => true
  | Step.add _ c _ :: rest => c.all (fun l => l != 0) && stepsNZ rest
  | Step.del :: rest => stepsNZ rest

/-- Soundness of the checker: a successful run from a database with nonzero literals refutes the database. -/
theorem run_sound : ∀ (steps : List Step) (db : List (ℕ × List ℤ)) (a : ℕ → Bool),
    (∀ i c, (i, c) ∈ db → clauseTrue a c = true) → (∀ i c, (i, c) ∈ db → ∀ l ∈ c, l ≠ 0) →
    stepsNZ steps = true → run db steps = true → False
  | [], _, _, _, _, _, hr => by simp [run] at hr
  | Step.add i c hints :: rest, db, a, hdb, hnz, hs, hr => by
    simp only [stepsNZ, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hs
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hr
    obtain ⟨hrup, hrest⟩ := hr
    have hcnz : ∀ l ∈ c, l ≠ 0 := hs.1
    have hct := rup_sound db a hdb hnz c hcnz hints hrup
    rcases hrest with hnil | hrun
    · subst hnil
      simp [clauseTrue] at hct
    · apply run_sound rest ((i, c) :: db) a _ _ hs.2 hrun
      · intro j d hj
        rcases List.mem_cons.mp hj with he | hj
        · rw [Prod.mk.injEq] at he
          rw [he.2]
          exact hct
        · exact hdb j d hj
      · intro j d hj
        rcases List.mem_cons.mp hj with he | hj
        · rw [Prod.mk.injEq] at he
          rw [he.2]
          exact hcnz
        · exact hnz j d hj
  | Step.del :: rest, db, a, hdb, hnz, hs, hr => by
    simp only [stepsNZ] at hs
    simp only [run] at hr
    exact run_sound rest db a hdb hnz hs hr

/-- Number the clauses of a list `1, 2, …` (the DIMACS order). -/
def numbered (cs : List (List ℤ)) : List (ℕ × List ℤ) :=
  ((List.range cs.length).zip cs).map (fun p => (p.1 + 1, p.2))

theorem mem_numbered {cs : List (List ℤ)} {i : ℕ} {c : List ℤ} (h : (i, c) ∈ numbered cs) : c ∈ cs := by
  unfold numbered at h
  obtain ⟨⟨j, d⟩, hjd, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  exact (List.of_mem_zip hjd).2

/-- A refutation of a clause list (with nonzero literals): no assignment satisfies all its clauses. -/
theorem unsat_of_run (cs : List (List ℤ)) (steps : List Step)
    (hnz : cs.all (fun c => c.all (fun l => l != 0)) = true) (hs : stepsNZ steps = true)
    (hr : run (numbered cs) steps = true) (a : ℕ → Bool) : ¬ ∀ c ∈ cs, clauseTrue a c = true := by
  intro hall
  apply run_sound steps (numbered cs) a _ _ hs hr
  · intro i c hic
    exact hall c (mem_numbered hic)
  · intro i c hic l hl
    have h1 := List.all_eq_true.mp hnz c (mem_numbered hic)
    simpa using List.all_eq_true.mp h1 l hl

end SGCrit.RUP
