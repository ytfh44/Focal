# Focal — Foundation

Normative classification of every law, contract, and claim in this repository.
This file is the authority for what counts as an **axiom**; the README summarizes
it, and [`ROADMAP.md`](../ROADMAP.md) §0 carries engineering constraints.

Working tree: `focal-core-0.2.0.0` (released 2026-10-20). Code is ground truth: where
this document and the code disagree, the code wins and this document is fixed.

## 1. Terms and hierarchy

- **Declared domain** — the inputs for which a constructor promises to behave
  (e.g. `0 <= n < length xs` for `elementF`). Outside it, a registered failure
  mode applies instead.
- **Lawful instance** — a `Focusing` opted into **A-LENS** (§2) with per-instance
  witnesses registered in [`conformance.md`](conformance.md).
- **Residual image** — `image (snd . splitF)` for a given instance.
- **Failure channel** — `FocusingE e c s t a b` (`Focal.Partial`): failures travel
  in `Either e` return values; laws are the success-premise variants (§3). The
  **success domain** of a `FocusingE` is the set of sources whose `splitE`
  returns `Right`; residuals are taken from successful splits.
- **Optional focus** — 'FocusingO', 'composeO', 'overO', 'toOptional' (`Focal.Optional`):
  zero-or-one foci; a miss is absence with pass-through update, distinct from
  the failure channel (§3). The evaluation layer ('Focal.Redex') registers
  against it: 'redexF' focuses whole-root call-by-value redexes ('CBVRedex', a
  lambda applied to a 'Value') with the unit as residual — the unit is the
  whole residual image, so the rung's laws hold over the entire plug domain
  with no premise — and the wider 'decompose' ('Decomp') reports the value
  side, the argument-slot redexes ('EAppR') and the function-slot redexes
  ('EAppL') beyond the rung's fixed focus sort; every redex it builds is
  call-by-value (its argument slot holds a value term), although the 'Redex'
  GADT itself admits an arbitrary argument term. The refactoring layer
  ('Focal.Refactor') builds
  on the de Bruijn core: a top-down one-hole stack ('RCtx') addresses
  positions, and sort facts, scope snapshots, and layout spans are carried
  as facts alongside it. The domain layers build on the same core with the
  same failure-channel discipline: the patch layer ('Focal.Delta') reports
  zero- and two-candidate conflicts, the incremental layer
  ('Focal.Incremental') drives invalidation from claimed-vs-read variables,
  and the form layer ('Focal.Form') gates edits with validate-then-apply
  (error provenance is the widget path, carried by the field residual);
  the parser layer ('Focal.Parser') keeps choice provenance in its
  frame-list residual, the query layer ('Focal.Query') reports candidate
  repairs as an ordered ambiguity, and the workflow layer
  ('Focal.Workflow') validates transition replacements through its gate.
- **Effectful rung** — `FocusingM m c s t a b` (`Focal.Effectful`): failures,
  validation, logging, and state live in the monad `m`; `FocusingE` is the
  `m = Either e` case, and a pure `Focusing` embeds by purity.
- **Generic derivation** — 'Derivative1' / 'genericFocus' (`Focal.Generic`):
  one-hole contexts of the leftmost *direct* type-parameter occurrence,
  derived from `Generic1` representations (metadata wrappers delegate; sums
  delegate; products are left-biased; constants, `U1`, `V1`, and recursive
  children have no direct occurrence). Holes under recursive children remain
  the zipper's frame-stack territory.
- **Typed syntax** — 'Ty' / 'Tm' ('Focal.Syntax'): a sort-indexed example
  language (sorts as a data kind; terms as a sort-indexed GADT); the
  sort-indexed context rung is 'Stack i j' ('Focal.Syntax.Stack'), whose
  split requires the target sort's 'TyRep'.

| Level | Name | What it is | Enforced by | Violation consequence |
|---|---|---|---|---|
| **L0** | Structure definitions | `Focusing c s t a b` with `splitF :: s -> (a, c)`, `plugF :: c -> b -> t`; **type facts**: no `Env`/`IO`/state slot (locality), and the constructor is public, so forgery cannot be prevented at the type level; the failure-channel rung is `FocusingE e c s t a b` with `splitE :: s -> Either e (a, c)` and `plugE :: c -> b -> Either e t` (`Focal.Partial`); the effectful rung is `FocusingM m c s t a b` with `splitM :: s -> m (a, c)` and `plugM :: c -> b -> m t` (`Focal.Effectful`); the typed-syntax rung is `FocusingO (Stack i j) (Tm j) (Tm j) (Tm i) (Tm i)` built by `stackO` with `splitStack`/`plugStack` (`Focal.Syntax.Stack`) | The type system | Cannot be prevented (registered per instance in `conformance.md`) |
| **L1** | Axiom | **A-LENS** (the only axiom): a lawful instance satisfies GP, PG, and PP on its declared domain (§2) | Assumption (assume–guarantee) + per-instance witness tests | Not in the lawful subclass; its behavior is protected by no law |
| **L2** | Definitional identities | `idF` behavior (`splitF idF s == (s, ())`, `plugF idF () b == b`); the `composeF` plug law (true by unfolding); composition associativity and unit laws (`L-ASSOC`, `L-UNIT`) modulo residual reassociation `((c1,c2),c3) ≅ (c1,(c2,c3))` | Definition | None (no failure mode) |
| **L3** | Corollaries | Occurrence ≠ value (fixed-instance corollary of GP: `splitF f` is injective; the shipped `prop_occ_*` tests are positional-encoding checks); `L-OVF` (from `L-PG` ∧ `L-PP`) | Derivation (§3) | None |
| **L4** | Representation theorems | `withFocal` CPS form; the coend / co-Yoneda characterization; the Van Laarhoven form (§5) | Cited proofs + premises | Citing past the premises is unsound |
| **L5** | Contracts | Constructor domains, codomains, failure modes, input invariance, claim discipline (§4) | Documentation + conformance matrix (+ later tests) | An unregistered exemption is a defect |
| **L6** | Engineering constraints | Scope boundaries and process — single home: `ROADMAP.md` §0 | Review / CI | Design defect |

A statement is an axiom iff it is *assumed* rather than derived or definitional,
and violations are not excluded by the types. Exactly one statement qualifies:
**A-LENS**.

## 2. The axiom: A-LENS

For the mono form (`s = t`, `a = b`), a lawful instance `f` satisfies, on its
declared domain:

- **GP (rebuild)** — `plugF f (snd (splitF f s)) (fst (splitF f s)) == s`
- **PG (retrieve)** — for every `c` in the residual image and every `b`:
  `fst (splitF f (plugF f c b)) == b`. The re-hit is part of clause 2: the
  re-split of a plug output must find `b` again (§3 `L-PG`).
- **PP (overwrite)** — for every such `c` and all `b1`, `b2`, with
  `(_, c') = splitF f (plugF f c b1)`:
  `plugF f c' b2 == plugF f c b2`

Well-formedness: GP and PG require `s ~ t` and `a ~ b`; PP requires `s ~ t`.
Where a shape does not satisfy this (e.g. the type-changing instance
`fstF :: Focusing b (a, b) (x, b) a x`), the clause is marked **N/A** for that
instance; it would need a type-changing lens-law system, which this library does
not provide.

### A-LENS is an assume–guarantee obligation

The `Focusing` constructor is public and `plugF` receives no `s`; nothing in the
types forces a residual to have come from `splitF`. GP/PG/PP can therefore be
assumed only for instances that declare themselves lawful and exhibit witnesses
(`conformance.md`). Violations are caught per instance, never per type.

**Law commitment is an assume–guarantee obligation (decision M-6).** Whether
law commitment travels in types (a certificate wrapper around `Focusing`) or
stays a documented obligation is decided for the 0.x line: it stays an
assume–guarantee obligation. No in-repo consumer accepts a `Focusing` (or a
`FocusingE`/`FocusingM`/`FocusingO` instance) from an untrusted source and
relies on its laws — the domain layers accept concrete run/step/field
replacements, not focusings, and every `Focusing` a package's public surface
produces is constructed and witnessed by that package's own suite. The laws
are extensional properties of residuals, which the types cannot certify:
`Focusing`'s constructor is public and `plugF` receives no `s`, so a wrapper
cannot certify the laws statically without proof-carrying residuals; a
smart-constructor wrapper would certify only what the law tests already
certify, and admission would still reduce to running those witnesses. Commitment is
therefore discharged by the law-id-tagged witness suite and the conformance
matrix (§1, `conformance.md`): an instance claims a law-id only where a
witness is registered or a gap is named. Reopens only on the trigger: a
consumer must accept only law-committed instances. If a wrapper is then
adopted, it ships a trusted constructor and admission tests as ROADMAP M-6's
Done ② requires.

### Independence witnesses

Each clause can fail while the other two hold.

**E1 — violates only PG** (`s = a = b = Int`):

```haskell
splitE1 :: Int -> (Int, Int)
splitE1 s = (0, s)

plugE1 :: Int -> Int -> Int
plugE1 c _ = c

-- check:
--   ( plugE1 (snd (splitE1 5)) (fst (splitE1 5)) == 5   -- GP holds
--   , fst (splitE1 (plugE1 0 9)) /= (9 :: Int) )        -- PG fails
-- == (True, True)
-- PP holds: the residual is the source itself, so re-deriving it is idempotent.
```

**E2 — violates only GP** (same-shape witness: `s = Maybe Int`, `a = b = Int`):

```haskell
splitE2 :: Maybe Int -> (Int, ())
splitE2 (Just n) = (n, ())
splitE2 Nothing  = (0, ())

plugE2 :: () -> Int -> Maybe Int
plugE2 () b = Just b

-- check:
--   ( plugE2 (snd (splitE2 Nothing)) (fst (splitE2 Nothing)) /= (Nothing :: Maybe Int)  -- GP fails
--   , fst (splitE2 (plugE2 () (3 :: Int))) == 3 )                                      -- PG holds
-- == (True, True)
-- PP holds: the residual is always ().
```

**E3 — violates only PP** (finite model; `a = b = B`):

```haskell
data S = T1 | X | Y
data C = C0 | C1
data B = B0 | B1

split3 :: S -> (B, C)
split3 T1 = (B0, C0)
split3 X  = (B1, C0)
split3 Y  = (B1, C1)

plug3 :: C -> B -> S
plug3 C0 B0 = T1
plug3 C0 B1 = X
plug3 C1 B0 = T1
plug3 C1 B1 = Y

-- GP holds for all of S; PG holds for all c and b.
-- PP fails at c = C1, b1 = B0, b2 = B1:
--   (_, c') = split3 (plug3 C1 B0) = split3 T1 = (B0, C0)   =>  c' = C0
--   plug3 C0 B1 = X   but   plug3 C1 B1 = Y   (X /= Y)
```

### Explicit negations

- Locality (`plugF` has no `Env`/`IO`) is an **L0** type fact — not an axiom,
  and no property can witness it.
- "Occurrence ≠ value" is an **L3** corollary of GP in its fixed-instance
  form: for fixed `f`, `splitF f` is injective (`splitF f s1 = splitF f s2`
  implies `s1 = s2`, by applying GP to both sides), so equal values with
  different sources force different residuals. The shipped `prop_occ_*`
  tests compare two positions of one instance (a positional-encoding
  check), not the general statement across distinct instances.
- The `idF` and `composeF` equations are **L2** definitional identities.
- Structural enforcement does **not** hold for A-LENS: the constructor is
  public and `plugF` receives no `s`.

## 3. Law vocabulary

Every law or contract claim in this repository cites one of the identifiers
below. "Witness" names existing tests (`../test/Spec.hs`); a **gap** is
scheduled in `ROADMAP.md`.

| law-id | Statement | Well-formed (mono) conditions | Obligation bearer | Witness |
|---|---|---|---|---|
| `L-GP` | `split f s ⟶ (a, c) ⇒ plug f c a ⟶ s` | `s ~ t`, `a ~ b` | Lawful instances (A-LENS clause 1) | 15 of 162: `prop_lgp_*` (8), partial `prop_lgpE_*` (3), effectful `prop_lgpM_*` (4); typed `prop_tm_gp` (in the `focal-syntax` suite); redex `prop_rd_plug`, `prop_rd_redexF_plug` (in the `focal-redex` suite) |
| `L-PG` | `c ∈ R(f), plug f c b ⟶ t ⇒ split f t ⟶ (b, _)` | `s ~ t`, `a ~ b` | Lawful instances (clause 2) | 13 of 162: `prop_lpg_*` (7), partial `prop_lpgE_*` (2), effectful `prop_lpgM_*` (4); typed `prop_tm_path` (in the `focal-syntax` suite); redex `prop_rd_redexF_pg` (in the `focal-redex` suite); parser `prop_ps_rehit` (in the `focal-parser` suite) |
| `L-PP` | `c ∈ R(f), plug f c b₁ ⟶ t, split f t ⟶ (_, c') ⇒ ∀b₂. plug f c' b₂ ⟶ plug f c b₂` | `s ~ t` | Lawful instances (clause 3) | 9 of 162: `prop_lpp_*` (5), partial `prop_lppE_*` (2), effectful `prop_lppM_*` (2) (one trivially-satisfied snapshot case, `prop_lpp_fromZip`); typed `prop_tm_pp` (in the `focal-syntax` suite); redex `prop_rd_redexF_pp` (in the `focal-redex` suite) |
| `L-OVF` | `over f (g ∘ h) ⟶ over f g (over f h)`; derived from `L-PG` + `L-PP` (`L-GP` is not used) | — | Corollary (L3) | 6 of 162: `prop_lovf_*` (five instances — including the embedded lens pair — plus the partial success-prefix case) |
| `L-NORM` | `fromVL ∘ toVL = normalize` (extensional); definitional, with content `toVL ∘ normalize = toVL` | `Focal`-level (residual hidden) | `Focal.Interop` (shipped) | 2 of 162: `prop_lnorm_*` |
| `L-TVL` | `toVL (composeFocal f g) ≅ toVL f ∘ toVL g` (the interpretation functor's composition law, at the `Focal` level) | `Focal`-level | `Focal.Interop` (shipped) | 2 of 162: `prop_ltvl_*` |
| definitional (L2) | `plugF (composeF f g) (c1,c2) x == plugF f c1 (plugF g c2 x)`; `idF`'s equations; `L-ASSOC`/`L-UNIT`: both sides expand to `plugF f c1 (plugF g c2 (plugF h c3 a))`, with `((c1,c2),c3) ≅ (c1,(c2,c3))` implemented as `flatten`/`unflatten` | — | `composeF`'s definition; no instance obligation | 9 of 162: `prop_lassoc_residual` pins the reassociation and the chain drivers `prop_lassoc_*`/`prop_lunit_*` pin the behaviour of the two chains — definitional, so they pin the definition rather than an instance obligation |
| `L-MF-SPLIT` | two-focus GP + canonical order: `mergeTwo (i,cᵢ) (j,cⱼ) = Right m` (with `i ≠ j`, `cᵢ`,`cⱼ` consistent residuals of one source) ⇒ `plugMerged m (x_p,x_q) = xs`, `mcPos m` sorted `p < q`, and the `(xs0,xs1,xs2)` decomposition agrees with the single splits — the merged residual is checked against both single residuals (each single plug rebuilds `xs`, and plugging the original pair through `m` does too) | non-empty `xs`; `0 ≤ i,j < length xs`; `i ≠ j`; residuals consistent with one source | test-side merge constructor (`MergedCtx`, ROADMAP M-1; not shipped in `focal-core`, §0.3) | 1 of 162: `prop_mf_split_gp` |
| `L-MF-MERGE` | conflict + consistency channel: `mergeTwo` returns `Left (MergeConflict i j)` exactly when the two positions are equal, `Left (ResidualMismatch …)` when the residuals are not splits of one common source, and `Right` with sorted `p < q` otherwise — overlap and inconsistency are reported, never silent last-writer-wins | same domain as `L-MF-SPLIT` | test-side merge constructor (ROADMAP M-1) | 3 of 162: `prop_mf_merge_disjoint`, `prop_mf_merge_conflict`, `prop_mf_merge_residual` |
| `L-MF-EDIT` | commutation for independent edits: for `i ≠ j` in bounds, disjoint edits commute — merging `(i,cᵢ),(j,cⱼ)` with edits `(f,g)` equals merging `(j,cⱼ),(i,cᵢ)` with `(g,f)`, and both equal either sequential order of single-focus `editAt`; `mergeEdit` agrees with the sequential `editAt` pair | non-empty `xs`; `0 ≤ i,j < length xs`; `i ≠ j` | test-side merge constructor (ROADMAP M-1) | 2 of 162: `prop_mf_edit_commute`, `prop_mf_edit_at` |
| `L-MF-REPLUG` | two-focus PP analogue: plugging `(b_p,b_q)` through `m`, re-merging the plugged list at `(p,q)`, and plugging `(b_p,b_q)` again re-derives a residual that plugs identically for any replacement pair — the merged plug is a function of the segments and the two focus slots only | `m ∈ image (mergeTwo)` (merged residuals come from `mergeTwo`) | test-side merge constructor (ROADMAP M-1) | 1 of 162: `prop_mf_replug` |
| `L-XE-OCC` | occurrence residuals of one vertex are distinct and lawful: on a shared-subterm structure, two occurrence paths `p1 ≠ p2` of one vertex split to the same focus `a` with different residuals `c1 ≠ c2`, and each residual GP-rebuilds the source — occurrence focus is an ordinary `focusAt` instance, path-sensitive by construction | paths valid in the source (`focusAt` domain); vertex = structurally equal subtrees (value-tree encoding) | test-side occurrence operations on `BinTree` (`occSplit`/`occPlug`/`occPathsTo`/`plugAll`, ROADMAP M-2; not shipped in `focal-core`) | 2 of 162: `prop_xe_occ_split`, `prop_xe_occ_gp` |
| `L-XE-VERTEX` | the vertex-quotient residual does not exist under A-LENS: the occurrence residuals of one vertex are pairwise not putback-equivalent (each rebuilds only its own occurrence, and the occurrence paths are incomparable, so the untouched occurrence differs), hence the putback-equivalence quotient of occurrence residuals has one class per occurrence path, never one class per vertex; witnessed by the three pairwise-distinct plugs through `p1`, `p2`, and `plugAll` for a fresh `b` — registered impossibility (`docs/research/M-2-dag-quotient.md` §3) | occurrence-sensitive source (a vertex with ≥ 2 occurrence paths); `b ≠` vertex value | test-side vertex operations (ROADMAP M-2) | 1 of 162: `prop_xe_vertex_diverges` |
| `L-XE-DIAG` | the vertex-global focus exists as a *different* `Focusing`, not as a quotient: on the diagonal domain `D = { Node u u }` the diagonal focus `diagFocus` splits to the shared focus `u` with residual `(source, path set)` and plugs by writing the replacement at every path of the set — GP, PG and PP hold on `D`, and the diagonal residual is not putback-equivalent to either occurrence residual (`prop_xe_diag_notputback`); off `D` only GP is claimed | `D = { Node u u }` (value trees whose two children are equal); `b`, `b2` arbitrary | test-side diagonal focus `diagFocus` (ROADMAP M-2; not shipped in `focal-core`) | 4 of 162: `prop_xe_diag_notputback`, `prop_xe_diag_gp`, `prop_xe_diag_pg`, `prop_xe_diag_pp` |
| `L-DIS-HOLE` | heterogeneous dissection hole focus: for `dissectF` with residual `([b],[a])` (clowns left of the hole already transformed, jokers right still raw — the `ListCtx` upgrade), the A-LENS clauses are statable exactly on the coherent diagonal `a ~ b`: GP needs `t ~ s` ∧ `b ~ a`, PG needs `t ~ s`, PP needs `t ~ s`, and `s = ([b],a,[a])`, `t = ([b],b,[a])` coincide iff `a ~ b`; off the diagonal only the decomposition (`splitF (bs,x,as) = (x,(bs,as))`) and rebuild (`plugF (bs,as) y = (bs,y,as)`) equations are statable — the item-33 type-changing fragment applied to the asymmetric residual | coherent diagonal `a ~ b` for GP/PG/PP; `c ∈ R(f)` for PG/PP | test-side `dissectF`/`DissectCtx` (ROADMAP M-3; not shipped in `focal-core`) | 4 of 162: `prop_dis_hole_gp`, `prop_dis_hole_pg`, `prop_dis_hole_pp`, `prop_dis_typechange` |
| `L-DIS-SHIFT` | the boundary step is not a lawful focus: no total, lawful `Focusing` with residual `([b],[a])` expresses "push the transformed hole right" — off the diagonal no total `splitF` exists (parametricity: on `([], bh, [])` the only inputs are `bh :: b` and empty lists, and a polymorphic total function cannot produce an `a`; on non-empty jokers a `splitF` is definable but no A-LENS clause is statable there, `t ≁ s`), and on the diagonal GP fails for every state with non-empty jokers (`plugF f c a ≠ s`: `splitF` moves the old hole into the clown prefix at split time, so the plug advances the boundary and GP requires in-place replacement); the walk's step is a state transition (`shiftRight`) driven around `dissectF` — registered impossibility (`docs/research/M-3-dissection.md` §3.1) | jokers nonempty for a successor to exist | test-side `shiftRight`/`stepOnce`/`stepCand` (ROADMAP M-3) | 2 of 162: `prop_dis_shift_gp`, `prop_dis_shift_gp_all` |
| `L-DIS-WALK` | left-to-right traversal reconstructed by repeated split/plug: iterating `stepOnce f = shiftRight . overF dissectF f` over the jokers and plugging the final hole yields `map f` — each element passes through one `dissectF` round-trip and `shiftRight` only moves computed values between residual slots | input list arbitrary (empty maps to `[]`) | test-side `walkDissect`/`stepOnce` (ROADMAP M-3) | 2 of 162: `prop_dis_step`, `prop_dis_walk` |

`⟶` is the rung's arrow: `=` for `Focusing`, `Maybe` for `FocusingO`, `Either e`
for `FocusingE`, `m` for `FocusingM`. `R(f)` is the residual image —
`{c | ∃ s, a. split f s ⟶ (a, c)}` (§1). The `⟶ (b, _)` conjunct of `L-PG` is
the **re-hit clause**: for the total rung (`Focusing`) it is free, because
`split` always returns; for a rung with a miss or a failure case it is an
obligation, and it is exactly what fails when a plug accepts residuals outside
`R(f)`.

Derived: `L-PG` ∧ `L-PP` ⇒ `L-OVF`, on the premise `c ∈ R(f)` (`L-GP` is not
used). The derivation plugs `b1 = g1 a` (PG gives the re-split focus `a' = g1 a`,
using `(a, c) = split f s`), then applies PP with `b2 = g2 a'` to move from the
re-derived residual back to `c`.

`L-NORM` and `L-TVL` are extensional by necessity: `Focal` hides `c`, and an
existential in Haskell is not a quotient (§5). Any law needing the residual must
be stated on `Focusing`.

**Multi-focus merge (`L-MF-*`, ROADMAP M-1).** The four `L-MF-*` rows are the
two-focus merge vocabulary for the list interval decomposition of
`docs/research/M-1-multi-focus.md`: `mergeTwo` merges two single-focus
residuals `(position, ListCtx)` — built from the residuals themselves,
with no source re-split — into a canonical `MergedCtx` (sorted positions,
three segments, two focus slots), reporting position overlap through
`Left (MergeConflict …)` and residuals inconsistent with one source
through `Left (ResidualMismatch …)`, rather than resolving either
silently. The obligations are per-instance like A-LENS: the shipped
witnesses cover the `elementF`/`elementAt` list residuals; the
constructor is test-side (§0.3) and no `focal-core` API carries it.
Commutation (`L-MF-EDIT`) is claimed only for disjoint positions — the
independent-edits invariant — and merge is not a product of two
`Focusing`s: the two-focus coend with one merged residual does collapse
to a paired Store, but no map from a pair of single-focus Stores to it
satisfies the two-focus laws (the re-derivation and a concrete
counterexample are in the research note §5).

**DAG boundary (`L-XE-*`, ROADMAP M-2).** The `XE` boundary — occurrence
focus ≠ vertex focus for shared-subterm structures — is resolved as a
registered impossibility, not a construction
(`docs/research/M-2-dag-quotient.md`). On an occurrence-sensitive
structure the occurrence residuals of one vertex are pairwise not
putback-equivalent (`plugF f c1 · ≠ plugF f c2 ·`: the occurrence paths
are incomparable — an occurrence of `u` cannot lie inside another — so
each plug leaves the other occurrence untouched and the results differ
there), hence no vertex residual can be putback-equivalent to both;
the putback-equivalence quotient of occurrence residuals has one class
per occurrence path, never one class per vertex. What exists is the
putback-function quotient of §5 on one side and, on the other, the
diagonal focus (`L-XE-DIAG`): a *separate* `Focusing` lawful on the
sharing-preserving domain `D = { Node u u }` whose residual is the
occurrence path set — GP, PG and PP hold there, and its residual is not
putback-equivalent to any occurrence residual, so it is not obtained
as a quotient of them. The positive half is unchanged: occurrence
focus is lawful and path-sensitive (`L-XE-OCC`, the `focusAt`
instance). The impossibility is scoped: a DAG type with explicit
vertex identity is *expected* to carry a lawful vertex-indexed
`Focusing` whose residual is not a quotient of occurrence residuals —
an unwitnessed conjecture, since no such type ships in-repo (registered
gap in the note §5).

**Heterogeneous dissection (`L-DIS-*`, ROADMAP M-3).** The `ListCtx`
upgrade is the asymmetric residual `([b],[a])` — clowns (already
transformed) left of the hole, jokers (still raw) right — carried by the
test-side hole focus `dissectF` on dissection states `([b],a,[a])`
(`docs/research/M-3-dissection.md`). Because the state's source and
target differ only in the hole's type, every clause's side condition
reduces to the same diagonal `a ~ b`: GP/PG/PP hold there
(`L-DIS-HOLE`, witnessed on `Int`), and off it only the decomposition
and rebuild equations are statable — the item-33 type-changing fragment
with no round-trip. The boundary step is *not* a lawful focus
(`L-DIS-SHIFT`, a registered impossibility with two independent
obstructions — `plugF` cannot be total off the diagonal, and on it GP
fails because the plug advances the state): the left-to-right walk is a
state transition (`shiftRight`) around `dissectF`, and reconstructing it
by repeated split/plug yields `map` (`L-DIS-WALK`).

**Rung instantiations.** The table is the only statement of the law shapes; each
rung substitutes its arrow and adds one trait. `FocusingE e`: the laws are read
on the success domain, and failure order is the trait (`composeE` propagates the
first `Left`). `FocusingM m`: the equations are Kleisli equations ordered by the
monad (no commutativity premise). `FocusingO`: a miss is absence with defined
behavior — `splitO f s = Nothing ⇒ overO f h s = s` for every `h` — and on the
hit domain the table's clauses hold **with `c ∈ R(f)`**: absence carries no
payload and needs no *success* premise, but it removes no *residual* premise. The
premise is load-bearing and pinned by discriminators: `prop_discO_offImage`,
`prop_discE_offImage`, `prop_discM_offImage`, `prop_tm_offImage`,
`prop_rf_commute_needsPremise`, `prop_wf_pg_name`.

**Failure channel (`FocusingE`).** With failures in return values, the clauses
read with explicit success premises (success domain as in §1) and the table's
residual premise: **GP** — if `splitE f s = Right (a, c)` then
`plugE f c a = Right s`; **PG** — if `c ∈ R(f)` and `plugE f c b = Right t` then
`splitE f t = Right (b, c')` (the re-hit clause is a conjunct here: `t` is in the
success domain by hypothesis, so the re-split must succeed); **PP** — for
`c ∈ R(f)`, under the same success premise, `plugE f c' b2 = plugE f c b2` for
all `b2` (outcomes compared including `Left`); **OVF** — if
`overE f h s = Right t` then `overE f (g . h) s = overE f g t`. The
unconditional forms are false (a failed write leaves no `c'`): pinned by
`prop_discE_ppNeedsSuccess`, `prop_discE_uncondOVF`, and the wiring group
`prop_scE_*`; the residual premise is pinned by `prop_discE_offImage`.

**Mono error channel (`FocusingE`).** `composeE` requires both operands at the
same `e`: heterogeneous error composition is outside its signature, and this
single-`e` policy is final for the 0.x line (decision recorded 2026-11-30 in
ROADMAP M-5). A caller that needs a wider channel unifies the errors itself by
mapping each `FocusingE` onto a sum error type before composing — both legs
are ordinary `Either e` values, so the mapping needs no library support, and a
dedicated `mapErrorE` combinator is deliberately not shipped (no in-repo
consumer). The policy reopens only on the M-5 trigger: an in-repo
composition spanning two distinct error types that cannot be unified at a sum
type by the caller.

**Effectful rung (`FocusingM`).** With both legs in a monad `m`, the clauses
read as Kleisli equations, with the table's residual premise: **GP** — on the
success domain (when `splitM f s` succeeds), `splitM f s >>= \ (a, c) ->
plugM f c a = return s` (a failed split leaves no residual to plug, so the
unconditional form is false); **PG** — for `c ∈ R(f)` and all
continuations `k`,
`plugM f c b >>= \ t -> splitM f t >>= \ (a', c') -> k t (a', c') a'` equals
the same with the pair's observation `a'` replaced by `b` (the effects of the
plug and of the re-split appear on both sides; the bare form demanding
`return b` is false with effects — `prop_discM_barePg`); **PP** — for `c ∈ R(f)`,
the replay-prefix equation:
`plugM f c b1 >>= \_ -> plugM f c b2` equals `plugM f c b1 >>= \ t ->
splitM f t >>= \ (_, c') -> plugM f c' b2` (the first write is shared, so
failures short-circuit together and no success premise is needed). It is
**not universal** — it fails for logging (`prop_discM_ppReplayLog`) and for
sign-flipping residuals (`prop_discM_ppReplayAbs`) — and holds per instance
(`prop_lppM_checked`, `prop_lppM_restore`); the stronger prefix-less form
(`… = plugM f c b2`) is false with effects (`prop_discM_ppLog`) and for
partial plugs (`prop_discM_ppPartial`). The residual premise of PG and PP is
pinned by `prop_discM_offImage` — the `Either` lift of a residual outside
`R(f)` re-splits to a different focus.
**Composition closure:** GP and PG are preserved under 'composeM' for every
monad — bind associativity plus the component laws, no commutativity needed —
witnessed by `prop_compM_*` and an exhaustive small-universe sweep.

**Type-changing fragment.** The clauses above hold at *coherent* instantiations — exactly those where the equation is well-typed; the side conditions are: GP needs `t ~ s` and `b ~ a` (the round-trip returns the source type, and the replacement is the extracted focus); PG needs `t ~ s` (the re-split consumes a source) and `b ~ a`; PP needs `t ~ s` only (the re-split of a plug output requires the source type; `b1` and `b2` stay at the focus type). Where `t ≁ s` the interface remains usable — `splitF` decomposes any source, `plugF` rebuilds any target — but no round-trip is *statable*: no operation re-splits a target. The accountable content of that fragment is per-instance: the decomposition equation (each instance's `splitF f s` definition) and the rebuild equation (`plugF f c b` definition), plus composition typing — `composeF` residuals carry the polymorphism through. Witnesses: `prop_tc_fstF_*` and `prop_tc_sndF_*` (product components at `s ≠ t`, `a ≠ b`) and `prop_tc_composed` (a two-stage chain changing both).

**Optional fragment (`FocusingO`).** A split may find no focus: on a hit, the
clauses are GP/PG/PP on the hit domain `{s | splitO f s = Just _}` **with
`c ∈ R(f)`** — here the re-hit clause of `L-PG` is an obligation, not a free
conjunct, and it is exactly what an off-image residual falsifies; on a miss, the
observable behavior is fixed instead of derived — `overO f h s == s` for every
`h` (the whole is fixed: `overO` is mono in the whole type, since a miss has no
data to build a different target from). `composeO` short-circuits on the first
miss, and the over-law `overO f (g . h) s == overO f g (overO f h s)` holds on
the hit domain. This is distinct from the failure channel: absence carries no
error payload, and the miss laws need no success premise because the miss
itself has defined behavior — but a miss removes no residual premise on the hit
domain. Witnesses: `prop_opt_*`, the off-image discriminator
`prop_discO_offImage`, and the over-law witnesses `prop_cs_lovf_hit` and
`prop_cs_lovf_hom` (in the `focal-consistency` suite).

## 4. Contracts

### 4.1 Totality policy

Safe constructors must not throw on their declared domains. Partiality is
permitted only as:

1. a **deferred `error`** — for checks that cannot run at construction time
   (`Focusing` has no failure channel); or
2. a **return channel** (`FocusingE`, `Focal.Partial`).

Every throw site is registered below and in `conformance.md`:

| Throw site | Domain | Behavior |
|---|---|---|
| `elementF`'s `splitF` | outside `0 <= n < length xs` | delayed `error` ("precondition violated") |
| `unsafeElementF`, construction | `n < 0` | immediate `error` |
| `unsafeElementF`'s `splitF` | `n >= length xs` | delayed `error` |
| `focusAt`'s `splitF` | path absent in the supplied tree (the construction tree is checked separately, returning `Nothing`) | delayed `error` |
| `genericFocus`'s `splitF` | a value whose parameter has no reachable direct occurrence | delayed `error` ("genericFocus: no reachable direct parameter occurrence") |

The registered `error` sites are kept unchanged; for new code the channel variant is the interface (`Focal.Partial`, `Focal.Effectful`; `Focal.List.elementE` for the list focus); the `focusAt` counterpart `focusAtE` is total at construction and reports the first missing path step in the return channel (`Left (PathError i)`) — no deferred `error`.

### 4.2 Input invariance

`splitF f s` may depend on `s` and on nothing else — not on external state, not
on a residual or focus captured at construction time.

**Exemption (must be named):** the snapshot constructor `fromZip` ignores its
argument by construction. It is exempt and is marked as such in
`conformance.md`. Consequences: for this instance GP holds only for the tree
the snapshot was taken from, and PG fails in general.

### 4.3 Claim discipline

Every guarantee-style statement in the README or in haddock must map to an
L0–L6 level and cite either a witness or an explicit not-enforced marker.
Claims that cannot be so mapped are defects, not documentation. A law's
residual premise must be stated at every claim site that restates it (haddock,
conformance row, README table); a restatement that drops a premise is a defect
of the same kind as an unmapped claim.

## 5. Representation ladder and caveats

Equivalent readings of `Focusing` (items 1–4), `FocusingE` (item 5), and `FocusingM` (item 6), each with its own premise:

1. **CPS closure.** Packing the residual as an existential is the CPS form:
   `∃C. P(C) ≅ ∀R. (∀C. P(C) → R) → R` — exposed as `mkFocal` / `withFocal`
   (shipped).
2. **Coend / co-Yoneda.** The existential pair of a decomposition and a rebuild
   is a coend:
   `∫^C Hom(S, A×C) × Hom(C×B, T) ≅ S → (A × (B → T))` — the `Focal` packaging
   is extensionally a Store; the residual is not recoverable from `Focal`.
3. **Van Laarhoven form.** For the mono lawful case, the same data is
   `≅ ∀F. Functor F ⇒ (A → F B) → S → F T`; the interpretation formula is
   `\k s -> fmap (plugF f c) (k a)` where `(a, c) = splitF f s`. This is what
   `overFM` implements (and `Focal.Interop.toVL`), and why only `Functor` is
   required.
4. **Extensional-only laws.** Laws stated on `Focal` (`L-NORM`, `L-TVL`) hold
   only extensionally, because of item 1.
5. **Either reading (failure channel).** With failures in return values, a
   `FocusingE e c s t a b` is characterized extensionally as
   `S → E + (A × (B → E + T))` — the Kleisli pair of `splitE`/`plugE` modulo
   residual change-of-representation. Component-wise currying as in item 2
   fails at `E + (A×C)` (no distributivity); the canonical residual is
   `B → E + T`. Residuals are not recoverable and laws do not transport
   (item 4 applies unchanged). Rank: the `Focal.Partial` exports are rank ≤ 1;
   a nominal `FocalE` seal, if added, costs exactly one rank-2 eliminator
   (the item-1 sealing induction).
6. **Effectful reading.** For any functor `m`, the `FocusingM` coend
   `∫^C Hom(S, m(A×C)) × Hom(C, B→mT)` collapses unconditionally to
   `Hom(S, m(A×(B→mT)))` (Yoneda reduction in the second variable; no
   distributivity or commutativity premises) — the Store form is
   `s -> m (a, b -> m t)` with canonical residual `b -> m t`. Residuals are
   not recoverable and laws do not transport (item 4 applies unchanged).
   Rank: every `Focal.Effectful` export is rank ≤ 1 (no new quantifiers).

Caveats:

- **An existential in Haskell is not a quotient.** Distinct residual
  representations with equal behavior are not identified; equations on `Focal`
  are extensional.
- **Parametricity assumptions.** The isomorphisms above hold for the total,
  parametric fragment. Bottom, `seq`, and `unsafeCoerce` can break the
  implication from representation to behavior — the known limitation of
  Van Laarhoven-style representations.
- References: Jaskelioff & O'Connor, *A representation theorem for second-order
  functionals*, JFP 2015, [doi:10.1017/S0956796815000088](https://doi.org/10.1017/S0956796815000088);
  McBride, *Clowns to the Left of Me, Jokers to the Right*, POPL '08;
  Huet, *Functional Pearl: The Zipper*, JFP 1997.

**Residual representation-equivalence rules.** Two residuals of the same
instance are *putback-equivalent* when they rebuild identically:

@
c1 ~ c2  ⇔  ∀ b. plugF f c1 b == plugF f c2 b
@

Putback-equivalence is the residual identity the law layer uses between
*independently chosen* residuals — residuals are functions into the target, and
function equality is not decidable in Haskell, so no general residual *value*
comparison is sound. Beyond it, the laws fix only the library's own definitional
pairing conventions — the product `(c1, c2)`, the unit `()`, and the
reassociation `((c1,c2),c3) ≅ (c1,(c2,c3))` that `L-ASSOC` and `L-UNIT` are
stated modulo — never the identity of an arbitrary residual representation.
Two residuals may be
putback-equivalent while carrying different geometry (position, provenance,
debug information): *residual as geometry* and *residual as putback function*
are distinct, and the second is the quotient by `~`. Re-representations
(`normalize`, `toStoreLike`, the Van Laarhoven conversions) may discard residual
structure exactly up to `~`; their accounting is extensional (`L-NORM`,
`L-TVL`), and any law that needs residual identity rather than putback behavior
must be stated on `Focusing`. Boundary (registered gap): there is no total
residual minimization — `normalize` canonicalizes extensional behavior, it does
not minimize, and the undecidability of function equality is why.

## 6. Defect log

"Before" paraphrases the old wording instead of quoting it, so that the retired
phrases do not survive anywhere in this repository (see the audit note below).

| ID | Where | Before | After |
|---|---|---|---|
| D1 | README, former axiom chapter | The A1–A6 list was presented as a set of axioms, mixing one (unstated) axiom with definitional identities, instance obligations, and a corollary | README "Law status" + §1 here: A-LENS is the only axiom; the rest is classified L0–L6 |
| D2 | README axiom-status column | A1/A2/A4/A6 were marked as structurally enforced although the constructor is public and `plugF` receives no `s` | "Enforced by" columns state assumption + per-instance witnesses (§2) |
| D3 | README "What's in scope", item 1 | Asserted both functions to be total and deterministic | "Total on their declared domains"; partiality policy §4.1 + conformance registry |
| D4 | README, old axiom chapter opening | Called the interface lawful without stating any law | "Interface with explicit law obligations": obligations enumerated as law-ids (§3) |
| D5 | README, Lens-like section | Claimed a general interop surface with `lens`/`optics`, including conversions that are not shipped | Limited to the shipped `toStoreLike` projection; `toVL`/`fromVL` ship in `Focal.Interop` — extensional only (§5) |
| D6 | README boundary sentence, demo comment, `overFM` haddock | Framed the bridge as monadic, implying a `Monad` requirement | Functor-level wording: only `Functor` is required; Van Laarhoven interpretation formula |
| D7 | README, A5 row | Locality was listed as an axiom with test coverage | L0 structure fact (signature-level); no law or witness claimed (conformance) |
| D8 | README quick start + `fromZip` haddock | Snapshot builders were presented as general path focus; the demo comment did not match the operation | Snapshot semantics documented (input-invariance exemption §4.2); demo comment matches `(*10)` |
| D9 | `Focal.Core`, `overFM` haddock | Contained a typo in the phrase describing effect externalization and assigned sequencing to `Monad` | Rewritten paragraph (typo removed; `Functor` only) |
| D10 | `test/Spec.hs`, headers | Group titles asserted an "Axiom 1–6" scheme, and a comment claimed residuals cannot be forged | Law-id group titles; the forgery claim replaced by a conformance pointer |
| D11 | README, coverage summary | Implied the property suite covered each listed axiom, including a residual-legality claim | Honest statement: property count kept; per-law witnesses and classification in conformance |
| D12 | README, specialization tables | Rows needing extended rungs were listed alongside core-supportable ones; the zipper row lacked the snapshot note | Table footnotes: extended rungs (`FocusingE`/`FocusingM`); snapshot semantics |
| D13 | README, related work | Claimed strong representation results while omitting the representation-theorem references | Jaskelioff–O'Connor 2015 and the coend/co-Yoneda reference added (§5) |
| D14 | `docs/foundation.md` §3, `Focal.Partial`/`Focal.Effectful`/`Focal.Optional` haddock, conformance rows 18/19/21/22/23/28/31 | The rung restatements of `L-PG`/`L-PP` and those rows dropped the residual premise, and the optional paragraph presented absence as if it removed every premise | The premise is stated once in §3 (the notation paragraph plus one premise-bearing paragraph per rung) and cited at every restatement; pinned by `prop_discO_offImage`, `prop_discE_offImage`, `prop_discM_offImage`, `prop_tm_offImage` |
| D15 | `focal-redex/src/Focal/Redex.hs` (`redexF`), conformance row 32 | The optional-rung focus was `Redex` — its argument slot held an arbitrary term — with an evaluation context as residual, so a plug could rebuild a term whose re-split reports no redex | The focus is `CBVRedex` (the argument slot holds a `Value`) and the residual is the unit, which is its own image: `L-GP`, `L-PG` and `L-PP` hold over the whole plug domain, with no premise |
| D16 | `focal-form/src/Focal/Form.hs` (`validateForm`) | Two fields whose widget paths shared a leaf collided on one model key and the last writer won silently, under a haddock that promised one value per key | A collision is a validation failure reported once per colliding field, in field order (`FormError (fieldPath f) "duplicate model key: <key>"`), and the snapshot is not built; witness `prop_fm_duplicate_key` |
| D17 | `docs/foundation.md` §1/§3, `ROADMAP.md` items 5③ and 0b①, `focal-syntax/negative/SortMismatch.hs` | `L-ASSOC`/`L-UNIT` were filed as L3 instance obligations whose three drivers could not fail, and the ill-sorted-replacement witness was a file in no build target | `L-ASSOC`/`L-UNIT` are L2 definitional, pinned by `prop_lassoc_residual`; the witness is `prop_neg_sortMismatch` inside the `focal-syntax` suite (`test/Negative.hs`, `-fdefer-type-errors`) |
| D18 | `focal-parser/src/Focal/Parser.hs` (`Residual`), conformance row 37 | The forest focus's residual was exported with its constructor, so a consumer could build a residual whose frames disagreed with its coordinate; `plugForest` then rebuilt a tree the coordinate did not re-select, and the re-hit clause failed over the whole plug domain | The residual's constructor is not exported: a residual comes only from `focusForest`, so its frames agree with its coordinate by construction and the replacement laws hold over the whole plug domain; witness `prop_ps_rehit` |
| D19 | `focal-parser/src/Focal/Parser.hs` (`parse`, `parseAll`) | A cyclic grammar made the derivation recurse without bound — the registered precondition was never checked, and the zero-consumption prune bounds only the enumerating family | The derivation carries the expansion path: re-entering a kind at the same input position fails (no progress is possible) and a re-entry at a later position stays legal, so a cyclic grammar reports no parse; witnesses `prop_ps_cycle_terminates`, `prop_ps_recursive_grammar` |
| D20 | `focal-workflow/src/Focal/Workflow.hs` (`workflowPlug`) | The validated route accepted a replacement that did not carry the focused transition's name, so the re-split of the plugged run found no transition and the re-hit clause failed | `workflowPlug` checks the name premise before the gate and reports the focus's index with the offered replacement; witness `prop_wf_plug_name_premise` |
| D21 | `focal-form/src/Focal/Form.hs` (`validateForm`, `residuals`) | A form carrying both an invalid field and a duplicate model key reported only the invalid field, and `residuals` preserved no input for a collision | Both failure kinds are reported — the validation failures first, then the duplicate model-key collisions — and every failure's residual preserves the raw input; witnesses `prop_fm_validate_form_every_failure`, `prop_fm_residuals_duplicate` |
| D22 | `test/Spec.hs` (`prop_gen_rose_pg`), `focal-refactor/test/Spec.hs` (`prop_rf_commute`), `focal-workflow/test/Spec.hs` (`prop_wf_pg_name`), `focal-consistency/test/Consistency.hs` (`prop_cs_rt_query`, `prop_cs_pp_incremental`) | The registered witnesses compared a value with itself or with a value derived from it, so they could not fail | The witnesses exercise the re-hit clause with a fresh replacement, the commutation premise on a content-bearing frame, the workflow's name premise, a non-zero row provenance, and a memo re-key that differs from the pre-update cell |
| D23 | `docs/conformance.md`, `README.md`, `docs/foundation.md` §3 | The matrix dropped the residual premise at the rows whose rung haddock states it, quoted the pre-`CBVRedex` redex shape, named witnesses that do not exist, and its coverage totals did not match the suites; the effectful rung's GP restatement carried no success premise, and `L-TVL` named the `Focusing`-level operator | Every restatement carries its premise, the matrix and the README describe the shipped shapes and the real witness names, the effectful GP is read on the success domain, `L-TVL` is stated at the `Focal` level with `composeFocal`, and the totals match the suites |

Audit: no file under `README.md`, `ROADMAP.md`, `src/`, `test/`, or `docs/`
contains the retired phrases paraphrased in the "Before" column.
