# M-1 — Multi-focus residual merge semantics

Status: design note, witnesses, and rank/coend re-derivation complete
(2026-11-30, ahead of trigger). This document is the Done = ① deliverable
for ROADMAP item M-1; the law-ids are registered in `docs/foundation.md` §3
(`L-MF-SPLIT`, `L-MF-MERGE`, `L-MF-EDIT`, `L-MF-REPLUG`) and witnessed by the
`prop_mf_*` properties in `test/Spec.hs`. No multi-focus code ships in
`focal-core`'s library (§0.3); the concrete instance and all four operations
live on the test side.

## 1. Setting

The shipped rung is single-focus: a `Focusing c s t a b` splits one source
`s` into one focus `a` and one residual `c`, and `c` is sufficient to
rebuild the whole from a replacement `b`. Composition (`composeF`) nests
focuses *along a path* — the inner split runs on the outer's focus, so the
two focuses are at different depths, never siblings in the same structure.
Multi-focus work (two edits in one pass, a view updated at two positions,
a merge/three-way view of two edits) needs something composition cannot
express: **two disjoint positions of the same source** decomposed together,
and the two residuals **merged** into one residual that rebuilds the whole
once.

This note fixes the semantics for the two-focus case; `n`-focus is the
same construction iterated (`mergeTwo` is associative up to position
normalization — not claimed as a law here; left as an open point, see §7).

## 2. Two-focus decomposition

For lists, the canonical two-focus decomposition at distinct indices
`i ≠ j` is the **interval decomposition**: sorted positions `p < q` and the
list decomposed as

```
xs = xs0 ++ [x_p] ++ xs1 ++ [x_q] ++ xs2
```

where `xs0 = take p xs`, `xs1 = take (q - p - 1) (drop (p + 1) xs)`, and
`xs2 = drop (q + 1) xs`. The residual is the segment tuple
`(xs0, xs1, xs2)` together with the position pair `(p, q)`; the pair of
focuses is `(x_p, x_q)`. Each single focus's own residual — `elementF`'s
`ListCtx a = ([a], [a])` — is a *partition of the list by one hole*; the
two-focus residual is the refinement of two such partitions, which is why
it cannot be obtained by composing the two `elementF`s: `composeF` would
run the second split inside the first focus's *value* (`a`), not on the
sibling position.

The merged residual is canonical: `mergeTwo` sorts the two positions, so
`(i, j)` and `(j, i)` produce the same residual up to the pairing of focus
values — `(x_p, x_q)` follows the sorted order. This is the same
convention `flatten`/`unflatten` fix for composition residuals (§3
`L-ASSOC`/`L-UNIT` are stated modulo reassociation): the laws identify the
canonical representative, not every equal-behavior residual.

### Well-formedness (declared domain)

- `xs` non-empty; `i, j` in `[0, length xs)`; `i ≠ j` for the merged form.
- `mergeTwo` takes the two `(position, ListCtx)` pairs produced by splits
  *of the same source* `xs`. Pairing residuals from different sources —
  or residuals whose shared segments disagree — is outside the domain;
  `mergeTwo` detects it and reports `Left (ResidualMismatch …)` through
  the return channel (same discipline as `c ∈ R(f)` in §3: residuals are
  geometric, and geometry from a different tree does not compose).
- The check `i ≠ j` is performed by `mergeTwo` itself and reported through
  the return channel (`Left (MergeConflict …)`), because position equality
  is decidable; the *validity* of each position is the caller's premise
  (the splits already ran — `elementAt`/`elementE` discharged it).

## 3. Residual merge and the return channel

```haskell
data MergeError
  = MergeConflict    !Int !Int  -- ^ equal positions (as passed)
  | ResidualMismatch !Int !Int  -- ^ inconsistent residuals (as passed)

data MergedCtx a = MergedCtx
  { mcSegs :: ([a], [a], [a])  -- ^ (xs0, xs1, xs2) of §2
  , mcPos  :: (Int, Int)       -- ^ sorted (p, q), p < q
  , mcVals :: (a, a)           -- ^ (x_p, x_q) in sorted order
  }

mergeTwo :: Eq a => (Int, ListCtx a) -> (Int, ListCtx a)
         -> Either MergeError (MergedCtx a)
plugMerged :: MergedCtx a -> (a, a) -> [a]
editAt :: Int -> (a -> a) -> [a] -> [a]          -- the single-focus edit, for comparison
mergeEdit :: MergedCtx a -> (a -> a, a -> a) -> [a]
```

`mergeTwo` takes **no source argument**: a `ListCtx a = ([a], [a])` is the
one-hole context `l ++ [_] ++ r` with `length l == position`, so its
length `length l + length r + 1` is determined — what the residual
lacks is the hole's *value*, and the source itself cannot be recovered
(nor need it be). The merged residual is built entirely from the two
`ListCtx`s. The `Eq a`
constraint is needed because the consistency predicate compares
residual segments element-wise; the properties instantiate `a ~ Int`.

For `i < j` residuals of one source `xs`, the geometry is
`l_i = take i xs`, `l_j = take j xs`, `r_i = drop (i+1) xs`,
`r_j = drop (j+1) xs`: the deeper residual's left segment *extends* the
shallower one's (`l_i` is a prefix of `l_j`), and its right segment is a
*suffix* of the shallower one's (`r_j` is a suffix of `r_i`). These two
overlap conditions, agreement on the implied hole distance
`d = |j - i| = length l_j - length l_i` (in bounds), agreement on the
total length (`length l_i + length r_i == length l_j + length r_j`),
and agreement on the **middle segment as seen by both residuals** —
`drop (p+1) l_q == take (d-1) r_p`, i.e. the part of `l_q` past its
first hole equals the part of `r_p` before its second hole — are
exactly the consistency predicate: they hold iff the two residuals are
splits of one common source at the claimed positions. (Necessity is
immediate from `l_q = take q xs`, `r_p = drop (p+1) xs`. Sufficiency:
given all checks, set `xs := l_p ++ drop p l_q`; then
`drop p l_q = xs1 ++ [x_q] ++ xs2` with `xs1 = take (d-1) r_p` and
`xs2 = drop d r_p` — the
middle check forces `drop (p+1) l_q` to equal
`take (d-1) r_p ++ drop d r_p = drop (p+1) xs` — so `l_q = take q xs`
and `r_p = drop (p+1) xs`; `isSuffixOf r_q r_p` plus
`length r_q = length r_p - d` gives `r_q = drop (q+1) xs`, and
`length l_i + length r_i = n - 1` pins `n = length xs`.) Positions are
sorted (`p < q`), and the merged segments are read off the overlap:
`xs0 = take p l_q`, `xs1 = take (d-1) r_p`, `xs2 = drop d r_p` (which is
`drop (q+1) xs` when the residuals are consistent), with
`x_p` the element at offset `p` of `l_q` and `x_q` the element at offset
`q-p-1` of `r_p`. No partial functions (`head`, `!!`, incomplete
patterns) appear on the merge path: out-of-range offsets are excluded by
the consistency checks before the segments are read.

Two distinct reports go through the return channel, never silent
resolution — the same discipline `Focal.Delta` applies to its
`Clash`/`NoSite` reports and `Focal.Form` applies to duplicate model
keys (D16/D21):

- `Left (MergeConflict i j)` — the two positions are equal: two focuses
  on the *same* element is not a two-focus decomposition.
- `Left (ResidualMismatch i j)` — the residuals are not splits of one
  common source: their lengths or shared segments disagree, so no
  single list plugs both holes. Detected by the overlap checks above;
  witnessed by `prop_mf_merge_residual`.

`plugMerged` rebuilds `xs0 ++ [b_p] ++ xs1 ++ [b_q] ++ xs2` — one plug,
one whole. `mergeEdit` applies one edit per focus in a single pass; it
is the two-focus `overF`.

## 4. Invariants (the laws)

Registered in `docs/foundation.md` §3; witnessed by `prop_mf_*` in
`test/Spec.hs`. All are stated on the declared domain of §2.

- **`L-MF-SPLIT`** (two-focus GP + canonical order). For `i ≠ j` in bounds
  on non-empty `xs` with consistent residuals:
  `mergeTwo (i, c_i) (j, c_j) = Right m` implies
  `plugMerged m (x_p, x_q) == xs` (rebuild), `mcPos m` is sorted
  (`p < q`), and the merged residual agrees with *both* single residuals:
  plugging the single-focus values through either `c_i`/`c_j` rebuilds
  `xs`, and plugging the original pair `(x_i, x_j)` — not merely
  `mcVals m` — through `m` does too. Witness: `prop_mf_split_gp`.
- **`L-MF-MERGE`** (conflict + consistency channel). `mergeTwo` returns
  `Left (MergeConflict i j)` exactly when the two positions are equal,
  `Left (ResidualMismatch i j)` when the residuals are not splits of one
  common source, and `Right` with `p < q` otherwise — overlap and
  inconsistency are reported, disjoint consistent merges always succeed
  on the declared domain. Witnesses: `prop_mf_merge_disjoint`,
  `prop_mf_merge_conflict`, `prop_mf_merge_residual`.
- **`L-MF-EDIT`** (commutation for independent edits). For `i ≠ j` in
  bounds and any `f, g :: Int -> Int` (generated as `Fun Int Int`):
  merging `(i, c_i), (j, c_j)` with edits `(f, g)` equals merging
  `(j, c_j), (i, c_i)` with `(g, f)` — each edit stays attached to its
  own position across the argument swap — and both equal either
  sequential order of single-focus `editAt`; `mergeEdit` agrees with the
  sequential `editAt` pair on the merged result. Disjoint positions
  commute because the interval decomposition keeps them in separate
  segments; there is no shared residual state. Witnesses:
  `prop_mf_edit_commute`, `prop_mf_edit_at`.
- **`L-MF-REPLUG`** (two-focus PP analogue). Plug `(b_p, b_q)` — values
  *different* from the ones being re-merged — through `m`, re-merge the
  plugged list at `(p, q)`, and plug `(b_p, b_q)` again: the re-derived
  residual has `mcVals = (b_p, b_q)` and plugs identically, and plugging
  any other pair through `m'` agrees with plugging it through `m`.
  `plugMerged` is a function of the segments and the two focus slots
  only, so a second plug at the same positions overwrites both slots —
  the two-focus PP. Witness: `prop_mf_replug`.

What is *not* claimed: commutation is only for **disjoint** positions.
Overlapping edits (same position, or a position pair that a consumer
re-uses across different sources) have no silent resolution — they take
the `Left` channel or stay outside the domain. There is no last-writer-wins
anywhere in the merge path.

## 5. Rank / coend re-derivation — why merge is not a product

The shipped composition argument (§5 item 2 of `foundation.md`) reads a
`Focusing` as the coend

```
∫^C  Hom(S, A × C)  ×  Hom(C × B, T)   ≅   S → (A × (B → T))
```

The isomorphism is the co-Yoneda lemma applied to the residual variable
`C`: a decomposition `s ↦ (a, c)` paired with a rebuild `(c, b) ↦ t`
collapses to the Store `s ↦ (a, b ↦ t)` because `c` is *existentially
quantified and consumed once* — the rebuild is the unique morphism out of
the chosen `C`.

For a two-focus merge with ONE merged residual `C` (the `MergedCtx` of
§2–§3), the same collapse applies verbatim:

```
∫^C  Hom(S, A1 × A2 × C)  ×  Hom(C × (B1 × B2), T)
   ≅   S → ((A1 × A2) × ((B1 × B2) → T))
```

The result is a Store onto the *product* focus with a *paired* update
`(B1 × B2) → T` — one rebuild producing one whole `T`, not two
independent Stores `S → (A1 × (B1 → T))` and `S → (A2 × (B2 → T))`.
So the collapse itself is not blocked; what fails is the hoped-for
factorization: **merge is not a product of two single-focus
Focusings**, and no general map

```
Φ :: (S → A1 × (B1 → T)) × (S → A2 × (B2 → T))
   → S → (A1 × A2) × ((B1 × B2) → T)
```

exists that satisfies the two-focus laws. The argument:

Given `s`, a candidate `Φ` must produce an update
`u :: B1 × B2 → T`. The two-focus laws force `u` to restrict correctly
on each axis — plugging only the first focus must agree with the first
single update, and likewise for the second:

```
u (b1, b2₀) = u₁ b1      u (a₁₀, b2) = u₂ b2
```

(where `b2₀`, `a₁₀` are the unchanged focus values). Each single
rebuild `u₁ b1 = plugF f₁ c₁ b1` and `u₂ b2 = plugF f₂ c₂ b2` produces
a *whole* `T`; for `i ≠ j` on a list they differ exactly at the two
focus positions — `u₁ b1` carries the old `x_j` at `j`, `u₂ b2` carries
the old `x_i` at `i`. The pair `(u₁, u₂)` therefore constrains `u` on
the two axes of `B1 × B2` but leaves the diagonal `u (b1, b2)` with
`b1 ≠ b1₀`, `b2 ≠ b2₀` **underdetermined**: any `u` agreeing on the axes
satisfies the axis restrictions. Choosing the diagonal requires the
residual geometry — which positions the two holes occupy and what the
shared segments are — and that geometry is exactly what the opaque
`B → T` closures of the two single Stores hide. Combining the two
wholes into one needs an independence/commutation premise that the
product of stores does not carry; `L-MF-EDIT`'s commutation is a
property of the interval decomposition on disjoint positions, not a
consequence of the representation, and must be witnessed per instance
(it is: `prop_mf_edit_commute`).

The underdetermination is not merely "the pair does not fix the
diagonal" — for a candidate `Φ` that is **natural/generic in `T`**
(no structure on `T` beyond what the inputs carry), no such map
exists at all. Parametricity: `Φ` receives two Stores
`u₁ :: B1 → T`, `u₂ :: B2 → T` and must return a function
`u :: B1 × B2 → T`. With no `T`-structure to combine, every
`T`-value `Φ` can produce is an application of `u₁` or `u₂`; since
`u`'s only inputs are the projections of `(b1, b2)`, for each
`(b1, b2)` the value `u (b1, b2)` must be `u₁ b1` or `u₂ b2` —
a function that "mixes" the two updates is not expressible without
structure on `T`.

On the list instance with `i ≠ j`, `u₁ b1 = [b1, 1, x_j]` keeps the
old `x_j` at position `j` and `u₂ b2 = [x_i, 1, b2]` keeps the old
`x_i` at `i`; when `b1 ≠ x_i` and `b2 ≠ x_j`, neither equals the
required `[b1, 1, b2]`. So no `Φ` natural in `T` satisfies the
two-focus GP/PP on the interval instance — the merged update is
genuinely new information that the product of the two single Stores
cannot supply.

Concrete counterexample (`xs = [0,1,2]`, positions `i = 0`, `j = 2`,
focus values `x_i = 0`, `x_j = 2`): the interval merge gives
`u_A (b1, b2) = [b1, 1, b2]`. But

```
u_B (b1, b2) = [ b1 + (b1 - 0)(b2 - 2),  1,  b2 + (b1 - 0)(b2 - 2) ]
```

also restricts correctly on both axes — the perturbation
`(b1 - x_i)(b2 - x_j)` vanishes whenever `b1 = x_i` or `b2 = x_j`, so
`u_B (b1, 2) = [b1, 1, 2] = u₁ b1` and `u_B (0, b2) = [0, 1, b2] = u₂
b2` — yet `u_B (1, 3) = [2, 1, 4] ≠ [1, 1, 3] = u_A (1, 3)`. Two
updates, same axis behavior, different diagonal: the product of the
two single Stores does not determine the merged update. (The overlap
case `i = j` is the degenerate instance of the same obstruction: one
position cannot serve two masters, which is why `mergeTwo` reports
`MergeConflict` rather than choosing.)

What *does* exist is the merged residual itself: `MergedCtx` is a
*different type* from `ListCtx × ListCtx` — the interval tuple of §2 —
and `mergeTwo` builds it from the two residuals (no source
re-split: a `ListCtx` determines the source length
`length l + length r + 1` but not the hole's value). With `C =
MergedCtx`, the coend above collapses legitimately to the paired Store,
and `plugMerged`/`mergeEdit` are its update morphisms. Rank is
preserved — `MergedCtx` is still a single existential residual — but
the operations are new constructors, not derived combinators of
`splitF`/`plugF`, which is precisely why §0.3 keeps them out of
`focal-core` and why the witnesses live test-side.

The single-focus coend argument therefore does not transfer to a
*product of two Focusings*: merge is not a product, not a composition
(`composeF` nests along a path, it does not sibling two positions of
one structure), and its correct residual type is not `C1 × C2`. What
does transfer is the *discipline*: residuals stay first-class and
geometric, overlap and inconsistency are return-channel reports (§4),
and every law is per-instance witnessed — the merged list instance's
witnesses are the `prop_mf_*` properties.

## 6. Witnesses

`test/Spec.hs`, group `"Multi-focus merge (ROADMAP M-1)"`, seven
properties:

| property | law-id | statement |
|---|---|---|
| `prop_mf_split_gp` | `L-MF-SPLIT` | `mergeTwo` on two in-domain splits rebuilds `xs`, positions sorted, and the merged residual agrees with both single residuals (each single plug rebuilds `xs`; plugging the original pair through `m` does too) |
| `prop_mf_merge_disjoint` | `L-MF-MERGE` | distinct in-domain positions always merge `Right` with `p < q` |
| `prop_mf_merge_conflict` | `L-MF-MERGE` | equal positions report `Left (MergeConflict …)` |
| `prop_mf_merge_residual` | `L-MF-MERGE` | residuals that are not splits of one common source report `Left (ResidualMismatch …)` — two deterministic counterexamples plus a generated mismatched pair |
| `prop_mf_edit_commute` | `L-MF-EDIT` | merging `(i,cᵢ),(j,cⱼ)` with edits `(f,g)` equals merging `(j,cⱼ),(i,cᵢ)` with `(g,f)` (edits stay attached to their positions) and both equal either sequential `editAt` order; `f`,`g` are `Fun Int Int` |
| `prop_mf_edit_at` | `L-MF-EDIT` | `mergeEdit` agrees with the two `editAt`s on the merged residual |
| `prop_mf_replug` | `L-MF-REPLUG` | plug new values, re-merge the plugged list at the same positions, plug again — the re-derived residual has the plugged values and plugs identically for any replacement pair (two-focus PP) |

## 7. Open points (registered gaps)

- **`n`-focus iteration.** `mergeTwo` is not claimed associative;
  left-nested merges renormalize positions each step. An `n`-focus law
  family is future work, gated on a scheduled multi-focus item.
- **Non-list instances.** The interval decomposition is list-specific.
  The generic form — "the common refinement of `k` one-hole contexts of
  the same source" — is the `Focal.Generic`/derivative territory and is
  not developed here.
- **Residual identity.** As in §5 of `foundation.md`, residuals are
  compared by putback behavior; `MergedCtx`'s canonical segment tuple is
  the representative the laws are stated on, and no residual minimization
  is claimed.
