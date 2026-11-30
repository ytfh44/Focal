# M-3 — Dissection left/right heterogeneous upgrade

Status: formulation, worked example, and asymmetric law statements complete
(2026-11-30, ahead of trigger). This document is the Done = ①② deliverable
for ROADMAP item M-3: the McBride-style dissection residual is upgraded from
the homogeneous `ListCtx a = ([a],[a])` (`src/Focal/List.hs`) to the
asymmetric residual `([b],[a])` — elements left of the hole already
transformed ("clowns"), elements right of the hole still raw ("jokers") —
together with the type-changing hole focus that walks a list left to right.
The law-ids are registered in `docs/foundation.md` §3 (`L-DIS-HOLE`,
`L-DIS-SHIFT`, `L-DIS-WALK`) and witnessed by the `prop_dis_*` properties in
`test/Spec.hs`. No dissection code ships in `focal-core`'s library
(§0.2/§0.8 — the residual is explicit and the operations are pure structural
decomposition, but no consumer exists; the formulation stays test-side per
the item text).

Reference: C. McBride, "Clowns to the Left of Me, Jokers to the Right
(Pearl): Dissecting Data Structures," POPL '08, pp. 287–295 — already cited
by `Focal.List` and `Focal.Zipper`.

## 1. Setting

`ListCtx a = ([a], [a])` records the elements before and after the hole of
`elementF`, both at the element type `a`. That suffices for in-place element
replacement. It cannot express an *in-progress type-changing traversal*: a
left-to-right `map`-like pass over `[a]` producing `[b]` passes through states
in which the prefix has been transformed to `b` and the suffix is still `a`.
McBride's dissection is exactly the type that names those intermediate
states: the one-hole context of a container functor keeps the two sides of
the hole at different types.

The upgrade is therefore not a new `Focusing` on `[a]` — it is a residual
type and a state type:

```haskell
type DissectCtx b a = ([b], [a])        -- residual: clowns ++ jokers
type DissectState = ([b], hole, [a])    -- clown prefix, hole, joker suffix
```

The hole sits at the boundary between the two residual lists; the residual
itself stores no hole value — the hole is the focus.

## 2. The formulation

Three pieces, all test-side (`test/Spec.hs`):

### 2.1 The type-changing hole focus — `dissectF`

```haskell
dissectF :: Focusing (DissectCtx b a) ([b], a, [a]) ([b], b, [a]) a b
dissectF = Focusing
  { splitF = \(bs, x, as) -> (x, (bs, as))
  , plugF  = \(bs, as) y -> (bs, y, as)
  }
```

`splitF` exposes the hole `x :: a` as the focus and returns the dissection
residual `(bs, as) :: ([b],[a])`; `plugF` reinserts a replacement `y :: b`
at the hole, changing the state's hole type from `a` to `b`. This is the
`ListCtx` upgrade made literal: `ListCtx`'s two homogeneous sides become the
asymmetric `([b],[a])`, and the focus type changes `a → b`.

Note the residual image: every `([b],[a])` arises — for any prefix `bs` and
suffix `as` the state `(bs, x, as)` splits to `(x, (bs, as))` — so the
residual type *is* the residual image here; there is no off-image residual
premise beyond `c ∈ R(f)` itself.

### 2.2 The boundary step — `shiftRight` (not a `Focusing`)

```haskell
shiftRight :: ([b], b, [a]) -> Maybe ([b], a, [a])
shiftRight (bs, bh, a' : as) = Just (bs ++ [bh], a', as)
shiftRight _                  = Nothing
```

After the hole has been transformed (`overF dissectF f` turns the state
`([b],a,[a])` into `([b],b,[a])`), `shiftRight` pushes the transformed hole
into the clown prefix and promotes the next joker `a'` to the hole. It is a
plain function — deliberately **not** a `Focusing` (§3, `L-DIS-SHIFT`).

### 2.3 The walk — `stepOnce` / `walkDissect`

```haskell
stepOnce :: (a -> b) -> ([b], a, [a]) -> Maybe ([b], a, [a])
stepOnce f st = shiftRight (overF dissectF f st)

walkDissect :: (a -> b) -> [a] -> [b]
walkDissect _ [] = []
walkDissect f (x : xs) = plugLast (go [] x xs)
  where
    go bs h []     = (bs, h, [])
    go bs h (y:ys) = case stepOnce f (bs, h, y : ys) of
                       Just (bs', h', ys') -> go bs' h' ys'
                       Nothing             -> go (bs ++ [f h]) y ys
    plugLast (bs, h, _) = bs ++ [f h]
```

The initial state is `([], x, xs)` — first element as hole, rest as jokers.
Each iteration applies `f` to the hole through the lawful `dissectF` (a real
`splitF`/`plugF` round-trip) and shifts the boundary right; when the jokers
run out, the last hole is transformed the same way and appended. Every
element is transformed exactly once, left to right.

## 3. The asymmetric laws

The type-changing clause forms of `docs/foundation.md` §3 (item 33) assign
side conditions per clause: GP needs `t ~ s` and `b ~ a`; PG needs `t ~ s`;
PP needs `t ~ s`. For `dissectF`, `s = ([b],a,[a])` and `t = ([b],b,[a])`
coincide **iff `a ~ b`** — the asymmetry of the residual does not weaken or
strengthen any single clause; all three side conditions collapse to the same
diagonal. The asymmetric content is therefore:

- **On the diagonal `a ~ b`** (`L-DIS-HOLE`): GP, PG and PP hold with the
  standard residual premise `c ∈ R(f)`. The focus is the "middle component"
  of the triple; witnesses `prop_dis_hole_gp`, `prop_dis_hole_pg`,
  `prop_dis_hole_pp` on `a = b = Int`, plus `prop_dis_typechange` pinning
  the decomposition/rebuild equations at `a = Int`, `b = String` where no
  round-trip is statable.
- **Off the diagonal `a ≠ b`**: no clause is statable — `t ≁ s`, so there is
  no operation that re-splits a `plugF` output. This is the item-33
  type-changing fragment applied to the heterogeneous residual; the
  accountable content is the per-instance decomposition and rebuild
  equations (witnessed by `prop_dis_typechange`).

### 3.1 `L-DIS-SHIFT` — the boundary step is not a lawful focus

The walk's step cannot itself be a total, lawful `Focusing` with
residual `DissectCtx b a`. Two independent obstructions:

1. **Types (off-diagonal).** A step
   `([b],b,a':as) → ([b]++[b],a',as)` would be a focus with source hole
   type `b` and target hole type `a`, i.e. `splitF` would have signature
   `([b], b, [a]) → (a, DissectCtx b a)`. On the restricted domain of
   states with non-empty jokers this `splitF` **is** definable as a
   `Focusing` value — e.g.
   `splitF (bs, bh, a' : as) = (a', (bs ++ [bh], as))`,
   `plugF (cs, as) y = (cs, y, as)`, total for any `a`, `b` — but no
   A-LENS clause is statable there (`t ≁ s`), so it carries no laws:
   a different operation, not a failed law. What fails is totality of
   the general step focus: on the state `([], bh, [])` (empty clown
   prefix, hole `bh :: b`, no jokers) the only inputs are `bh` and empty
   lists, and a polymorphic total function cannot produce an `a` from
   them — off the diagonal `a ≠ b` no total `splitF` exists. (Concretely:
at `a := Void`, `b := ()` such a `splitF` applied to `([], (), [])`
would have to return a `Void`, which no total term does.)
2. **GP (diagonal).** When `a = b` the types coincide and the candidate
   (`stepCand` in `test/Spec.hs`) is statable — but its `plugF` advances
   the state, so `plugF f c a ≠ s` for **every** state with non-empty
   jokers, not just one example: `splitF` moves the old hole into the
   clown prefix at split time (`(bs ++ [x], as')`), `plugF` reinserts the
   focus as the new hole, and the rebuilt state
   `(bs ++ [x], y0, rest)` differs from the source `(bs, x, y0 : rest)` —
   the clown prefix grew by one and the hole changed
   (`prop_dis_shift_gp_all`, with the fixed `([1],5,[6,7])` example kept
   as `prop_dis_shift_gp`). A lawful focus's plug can only reinsert at
   the same hole; advancing the boundary is precisely what GP forbids.

The step is therefore a state transition (`shiftRight`) driven around the
lawful hole focus — the same division of labor as `decompose`/`step` in the
redex layer, where the evaluation step is not itself a focus.

### 3.2 `L-DIS-WALK` — traversal reconstructed by split/plug

Iterating `stepOnce f = shiftRight . overF dissectF f` across the jokers and
plugging the final hole yields `map f`: every element passes through one
`dissectF` split/plug round-trip, and `shiftRight` only moves already
computed values between residual slots — it never inspects or transforms
element data. Witnessed by `prop_dis_walk` (`walkDissect = map` at
`Int → Int` with a generated function and at `Int → String` across the type
change) and `prop_dis_step` (the per-step prefix/hole/joker invariant).

## 4. Witnesses

| property | law-id | statement |
|---|---|---|
| `prop_dis_hole_gp` | `L-DIS-HOLE` | diagonal GP: `plugF c a = st` for generated clown prefix, hole, joker suffix |
| `prop_dis_hole_pg` | `L-DIS-HOLE` | diagonal PG: re-split after `plugF c b` returns focus `b` (`c ∈ R(f)` by construction) |
| `prop_dis_hole_pp` | `L-DIS-HOLE` | diagonal PP: the re-derived residual plugs identically |
| `prop_dis_typechange` | `L-DIS-HOLE` | at `a = Int`, `b = String`: `splitF`/`plugF` decomposition and rebuild equations (no round-trip statable) |
| `prop_dis_shift_gp` | `L-DIS-SHIFT` | the step candidate `stepCand` violates GP concretely: `plugF (splitF st) ≠ st` on `([1],5,[6,7])` |
| `prop_dis_shift_gp_all` | `L-DIS-SHIFT` | GP fails universally on the diagonal: generated `(bs, x, y0 : rest)` with non-empty jokers gives `plugF (splitF st) focus ≠ st` |
| `prop_dis_step` | `L-DIS-WALK` | one step grows the clown prefix by exactly `f h` and promotes the joker head to the hole |
| `prop_dis_walk` | `L-DIS-WALK` | `walkDissect f xs = map f xs`, at `Int → Int` (generated `f`) and `Int → String` |

All quantified values are generated independently (`forAll`/`Fun`); the
concrete counterexample pins use `counterexample` rather than vacuous
passes.

## 5. What this does and does not close

- **Closed:** the heterogeneous residual formulation, the type-changing hole
  focus, the asymmetric clause-form analysis, the step impossibility, and a
  worked traversal equal to `map` — Done = ①② of ROADMAP M-3.
- **Not claimed:** that `ListCtx` itself changes — `Focal.List`'s exported
  residual stays `([a],[a])`; the upgrade is test-side because no consumer
  needs heterogeneous residuals yet (the item's trigger). Migrating
  `elementF`/`elementAt`/`elementE` to a `DissectCtx`-shaped residual would
  be a separate item.
- **Not claimed:** dissection for other datatypes (rose trees, syntax).
  [unenforced conjecture / registered gap] the same `([b],[a])` pattern
  should generalize to any list-like spine — left-to-right traversals of
  `Rose` or `BinTree` would need per-child-type residuals, which the
  `Focusing` signature expresses but no instance here witnesses.
- **Not claimed:** right-to-left traversal ("jokers left, clowns right") —
  the mirror image `([a],[b])`; expected to be symmetric, unwitnessed.
- **Not claimed:** effectful/partial dissection rungs (`FocusingE`/
  `FocusingM` over `DissectCtx`) — the failure channel composes mechanically
  (`toPartial`/`toEffectful`) but no law statement is made for them here.
