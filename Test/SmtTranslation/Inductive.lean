import Auto.Tactic

set_option auto.smt.trust true
set_option trace.auto.smt.printCommands true
set_option trace.auto.smt.result true
set_option trace.auto.smt.unsatCore.leanExprs true

set_option auto.smt true

section Enum

  example (x y : Unit) : x = y ∧ x = () := by auto

  example (x y : Empty) : x = y := by auto

  example (_ : ¬ (∀ x y : Empty, False)) : False := by auto

  private inductive Color where
    | red
    | green
    | ultraviolet

  example (x y z t : Color) : x = y ∨ x = z ∨ x = t ∨ y = z ∨ y = t ∨ z = t := by auto

  inductive Zone where
    | Z1 | Z2 | Z3 | Z4
    -- Ask Lean to automatically show that type is not empty, has a representation function, and
    -- equality is decidable
    deriving Inhabited, Repr, DecidableEq

  abbrev Area : Type := Int

  def Zone.MinArea1 : Zone → Area
    | .Z1 => 10000
    | .Z2 => 5000
    | .Z3 => 3500
    | .Z4 => 2500

  def Zone.MinArea2 : Zone → Area
    | .Z1 => 12000
    | .Z2 => 7000
    | .Z3 => 4000
    | .Z4 => 3000

  set_option trace.auto.printLemmas true in
  example (x : Zone) : x.MinArea1 <= x.MinArea2 := by
    cases x <;> auto d[Zone.MinArea1, Zone.MinArea2]

end Enum

section NonRecursive

  example (x y : α) (_ : Option.some x = Option.some y) : x = y := by auto

  -- **TODO**:
  -- Requires higher-order to first-order translation
  set_option trace.auto.printLemmas true in
  example (x : Option α) : Option.orElse x (fun _ => Option.none) = x := by
    fail_if_success auto
    sorry

  set_option trace.auto.lamReif.printResult true
  example (x : α × β) : x = (Prod.fst x, Prod.snd x) := by
    auto

  example (f : α × β → α) (h : f = Prod.fst) : f (a, b) = a := by
    auto

end NonRecursive

section Recursive

  -- SMT solver is now able to recognize inductive types
  set_option auto.lamReif.prep.def false
  set_option trace.auto.lamReif.printResult true
  example (x y : α) : [x] ++ [y] = [x, y] := by
    -- Invoke definition unfolding
    have h : ∀ (x y : List α), x ++ y = x.append y := fun _ _ => rfl
    auto [h] d[List.append]

  -- SMT solver times out on the following problem:
  -- set_option auto.redMode "all" in
  -- example (x y z : List Nat) : (x ++ y) ++ z = x ++ (y ++ z) := by
  --   auto d[List.append]

  mutual

    private inductive tree where
      | leaf : Nat → tree
      | node : treelist → tree

    private inductive treelist where
      | nil : treelist
      | cons : tree → treelist → treelist

  end

  -- **Nat** in inductive datatype constructors not properly treated
  set_option trace.auto.lamReif.printResult true
  example (x : tree) : (∃ (y : treelist), x = .node y) ∨ (∃ y, x = .leaf y) := by
    auto

end Recursive

section Nested

  -- Nested inductive types are declared together with the types nested in them,
  --   e.g. `NTree` and `List NTree`
  private inductive NTree where
    | leaf : Nat → NTree
    | node : List NTree → NTree

  example (x : Nat) (l : List NTree) : NTree.leaf x ≠ NTree.node l := by auto

  example (a b : NTree) (_h : NTree.node [a] = NTree.node [b]) : a = b := by auto

  -- `List NTree` occurs before `NTree`
  example (l : List NTree) (a : NTree) (_h : l = [a]) : NTree.node l ≠ NTree.leaf 0 := by auto

  -- `List (List NTree)` depends on the block of `NTree` and `List NTree`
  example (ll : List (List NTree)) (l : List NTree) (_h : ll = [l]) : ll ≠ [] := by auto

  -- Nested through a structure
  private inductive Rose (α : Type) where
    | node : α → Array (Rose α) → Rose α

  example (x y : Int) (a : Array (Rose Int)) (_h : Rose.node x a = Rose.node y a) : x = y := by auto

  -- Nested through a nested inductive type
  private inductive RTree where
    | leaf
    | mk : Rose RTree → RTree

  example (r₁ r₂ : Rose RTree) (_h : RTree.mk r₁ = RTree.mk r₂) : r₁ = r₂ := by auto

  -- `List Flat` is not nested in `Flat`, so it is declared separately after `Flat`
  private inductive Flat where
    | a
    | b : Nat → Flat

  example (l : List Flat) : Flat.a :: l ≠ [] := by auto

end Nested

section Mixed

  def List.myGet? : (as : List α) → (i : Nat) → Option α
    | a::_,  0   => some a
    | _::as, n+1 => myGet? as n
    | _,     _   => none

  example (x y : α) : List.myGet? [x, y] 1 = .some y := by
    auto d[List.myGet?]

  example (x : α) : List.head? [x] = .some x := by
    have h₁ : List.head? (α := α) [] = .none := rfl
    have h₂ : ∀ (x : α) (ys : _), List.head? (x :: ys) = .some x := fun _ _ => rfl
    auto

  example (x : α) (y : List α) : List.head? (x :: y) = .some x := by
    have h₁ : List.head? (α := α) [] = .none := rfl
    have h₂ : ∀ (x : α) (ys : _), List.head? (x :: ys) = .some x := fun _ _ => rfl
    auto

  example (x : α) : List.head? [x] = .some x := by
    auto d[List.head?]

  inductive IndCtor₁ where
    | ctor : Nat → Bool → IndCtor₁

  -- **TODO:** Inductive types with one constructor and not declared as `structure`
  set_option trace.auto.mono.ciInstDefEq true
  example
    (f : Nat → Nat → Bool → IndCtor₁)
    (h₁ : IndCtor₁.ctor = f 1) (h₂ : IndCtor₁.ctor = f 2) : f 1 = f 2 := by
    fail_if_success auto
    sorry

end Mixed

section Empty

  def Empty' := Empty

  example : (∃ (x : Empty), True) := by
    auto

  -- **TODO:** The translation to smt solver is unsound.
  -- SMT-LIB assume that all types are inhabited, while in DTT it's not.
  example : (∃ (x : Empty'), True) := by
    auto

end Empty

/- Issues to be solved:
  1. Unable to deal with inductive families, like `Vector`
  2. Fails if constructor is dependent/polymorphic after monomorphization,
     for example `Fin`
-/
