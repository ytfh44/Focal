{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Main (main) where

import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad.State (State, get, put, runState)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import Data.Maybe (isNothing)
import GHC.Generics (Rep1)
import Test.Tasty
import Test.Tasty.QuickCheck

import Focal.Core
import Focal.Tuple
import Focal.List
import Focal.Zipper
import Focal.Interop
import Focal.Partial
import Focal.Optional
import Focal.Effectful
import Focal.Generic (Derivative1(..), genericFocus, genericPlug1, genericSplit1)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Focal — Law & Contract Coverage (see docs/conformance.md)"
  [ testGroup "L-GP — Split-plug reconstruction"
      [ testProperty "idF: plug (splitF s) = s" prop_lgp_idF
      , testProperty "fstF: plug (splitF pair) = pair" prop_lgp_fstF
      , testProperty "sndF: plug (splitF pair) = pair" prop_lgp_sndF
      , testProperty "elementF: plug (splitF xs) = xs" prop_lgp_list
      , testProperty "Rose fromZip: plug (splitF t) = t" prop_lgp_roseZip
      , testProperty "BinTree fromZip: plug (splitF t) = t" prop_lgp_binZip
      , testProperty "pureF lawful pair: plug (splitF s) = s" prop_lgp_pureF
      , testProperty "composed: plug (splitF pair) = pair" prop_lgp_composed
      ]
  , testGroup "L-PG — Retrieve"
      [ testProperty "idF: re-split after plug recovers b" prop_lpg_idF
      , testProperty "fstF: re-split after plug recovers b" prop_lpg_fstF
      , testProperty "sndF: re-split after plug recovers b" prop_lpg_sndF
      , testProperty "userLens: re-split after plug recovers b" prop_lpg_userLens
      , testProperty "elementF: re-split after plug recovers b" prop_lpg_elementF
      , testProperty "unsafeElementF: re-split after plug recovers b" prop_lpg_unsafeElementF
      , testProperty "composed: re-split after plug recovers b" prop_lpg_composed
      ]
  , testGroup "L-PP — Overwrite stability"
      [ testProperty "idF: plug c' b2 = plug c b2" prop_lpp_idF
      , testProperty "fstF: plug c' b2 = plug c b2" prop_lpp_fstF
      , testProperty "userLens: plug c' b2 = plug c b2" prop_lpp_userLens
      , testProperty "elementF: plug c' b2 = plug c b2" prop_lpp_list
      , testProperty "fromZip: trivially stable (constant residual)" prop_lpp_fromZip
      ]
  , testGroup "L-OVF — overF homomorphism"
      [ testProperty "fstF: overF (g . h) = overF g . overF h" prop_lovf_fstF
      , testProperty "sndF: overF (g . h) = overF g . overF h" prop_lovf_sndF
      , testProperty "userLens (fromLensLike): overF (g . h) = overF g . overF h" prop_lovf_userLens
      , testProperty "elementF: overF (g . h) = overF g . overF h" prop_lovf_list
      , testProperty "composed: overF (g . h) = overF g . overF h" prop_lovf_composed
      ]
  , testGroup "L-ASSOC — Composition associativity"
      [ testProperty "tuple chain: mixed focus type" prop_lassoc_tupleChain
      , testProperty "list into tuple composition" prop_lassoc_listTupleChain
      , testProperty "residual reassociation: flatten (left-nested) = right-nested" prop_lassoc_residual
      ]
  , testGroup "L-UNIT — Identity"
      [ testProperty "idF >>> fstF = fstF" prop_lunit_left_fst
      , testProperty "idF >>> elementF = elementF" prop_lunit_left_list
      , testProperty "idF >>> fromZip = fromZip" prop_lunit_left_zipper
      , testProperty "fstF >>> idF = fstF" prop_lunit_right_fst
      , testProperty "elementF >>> idF = elementF" prop_lunit_right_list
      , testProperty "fromZip >>> idF = fromZip" prop_lunit_right_zipper
      ]
  , testGroup "Occurrence ≠ value — positional-encoding checks"
      [ testProperty "list: equal values at different indices" prop_occ_list
      , testProperty "Rose: equal subtrees at different paths" prop_occ_rose
      , testProperty "BinTree: equal leaves at different paths" prop_occ_binTree
      ]
  , testGroup "ZipTree law & navigation"
      [ testProperty "Rose: ascend frame (descend c t) = t" prop_zip_roseRoundtrip
      , testProperty "BinTree: ascend frame (descend c t) = t" prop_zip_binRoundtrip
      , testProperty "Rose: up (down c z) preserves current" prop_zip_updown
      , testProperty "Rose: up (rootZip t) = Nothing" prop_zip_rootUp
      , testProperty "Rose: multi-level navigation preserves context" prop_zip_multilevel
      ]
  , testGroup "Snapshot contracts (fromZip)"
      [ testProperty "fromZip: splitF ignores the input tree" prop_contract_zip_ignoresInput
      , testProperty "fromZip: re-split returns the captured focus" prop_contract_zip_pgCaptured
      ]
  , testGroup "Law discriminators — unlawful pureF pairs"
      [ testProperty "unlawful view: GP fails" prop_disc_pureF_gp
      , testProperty "unlawful set: PG fails" prop_disc_pureF_pg
      ]
  , testGroup "Law discriminators — residual-image premise"
      [ testProperty "optional: an off-image residual is a miss, not a hit"
          prop_discO_offImage
      , testProperty "partial: an off-image residual re-splits to another focus"
          prop_discE_offImage
      , testProperty "effectful: the same shape through the Either lift"
          prop_discM_offImage
      ]
  , testGroup "focusAt — dynamic zipper focus"
      [ testProperty "valid path extracts the child" prop_focusat_valid
      , testProperty "input-invariant: focus follows the supplied tree" prop_focusat_inputInvariant
      , testProperty "GP on the declared domain" prop_focusat_gp
      , testProperty "PG on the declared domain" prop_focusat_pg
      , testProperty "PP on the declared domain" prop_focusat_pp
      , testProperty "missing selector: Nothing" prop_focusat_missingSelector
      , testProperty "no children: Nothing" prop_focusat_noChildren
      , testProperty "path absent in a later tree: deferred error" prop_focusat_deferredError
      ]
  , testGroup "elementAt — checked list focus"
      [ testProperty "total on its domain: update at the index" prop_elementat_total
      , testProperty "out of domain: Nothing" prop_elementat_outOfDomain
      , testProperty "matches elementF" prop_elementat_matchesElementF
      ]
  , testGroup "elementE — failure-channel list focus"
      [ testProperty "negative index: Left (NegativeIndex n)" prop_elementE_negative
      , testProperty "index past the end: Left (PastEnd n)" prop_elementE_pastEnd
      , testProperty "in bounds: split returns the segments" prop_elementE_inBounds
      , testProperty "GP on the success domain" prop_elementE_lgp
      , testProperty "PG after a successful write" prop_elementE_lpg
      , testProperty "PP after a successful write" prop_elementE_lpp
      , testProperty "agrees with elementF on its domain" prop_elementE_matchesElementF
      ]
  , testGroup "L-NORM — canonical form (ROADMAP 0e)"
      [ testProperty "toVL (normalize f) = toVL f" prop_lnorm_toVL
      , testProperty "overFocal (normalize c) = overFocal c" prop_lnorm_overFocal
      ]
  , testGroup "L-TVL — toVL composition (ROADMAP 0e)"
      [ testProperty "composed list focus" prop_ltvl_composedList
      , testProperty "composed fst/fst focus" prop_ltvl_fstFst
      ]
  , testGroup "Concrete examples (regression)"
      [ testProperty "overF fstF show (42, \"hello\")" prop_concrete_tuple
      , testProperty "overF (unsafeElementF 1) (*10) [1,2,3]" prop_concrete_list
      ]
  , testGroup "elementF contract"
      [ testProperty "negative index: Nothing" prop_elementf_negative
      ]
  , testGroup "Edit independence (observation)"
      [ testProperty "independent foci commute" prop_obs_independentFoci
      ]
  , testGroup "L-GP — partial success domain (FocusingE)"
      [ testProperty "idE: plug (splitE s) = s" prop_lgpE_idE
      , testProperty "limitedE: plug (splitE s) = s on the domain" prop_lgpE_limited
      , testProperty "embedded fstF: plug (splitE pair) = pair" prop_lgpE_embedFstF
      ]
  , testGroup "L-PG — partial retrieve (FocusingE)"
      [ testProperty "limitedE: re-split after plug recovers b" prop_lpgE_limited
      , testProperty "embedded fstF: re-split after plug recovers b" prop_lpgE_embed
      ]
  , testGroup "L-PP — partial overwrite stability (FocusingE)"
      [ testProperty "limitedE: plug c' b2 = plug c b2 after a successful write" prop_lppE_limited
      , testProperty "composed limitedE: plug c' b2 = plug c b2 after a successful write" prop_lppE_composed
      ]
  , testGroup "L-OVF — partial homomorphism (FocusingE)"
      [ testProperty "limitedE: overE (g . h) = overE g . overE h on the success prefix" prop_lovfE_prefix
      ]
  , testGroup "FocusingE — failure channel (wiring)"
      [ testProperty "split failure skips the inner stage" prop_scE_splitShortCircuit
      , testProperty "plug runs inner-to-outer (outer plug skipped on inner failure)" prop_scE_plugOrder
      , testProperty "toPartial commutes with composeE" prop_embE_compose
      , testProperty "fromStoreE (toStoreE p) observes like p" prop_storeE_roundtrip
      ]
  , testGroup "Law discriminators — partial (FocusingE)"
      [ testProperty "unconditional PP needs the success premise" prop_discE_ppNeedsSuccess
      , testProperty "unconditional OVF is false" prop_discE_uncondOVF
      ]
  , testGroup "FocusingM — effectful laws (success / effect conditions)"
      [ testProperty "logM: GP (no-op update is pure)" prop_lgpM_log
      , testProperty "absM: GP" prop_lgpM_abs
      , testProperty "checkedM: GP on the domain (s >= 0)" prop_lgpM_checkedDomain
      , testProperty "restoreM: GP at every initial state" prop_lgpM_restore
      , testProperty "logM: PG (continuation form)" prop_lpgM_log
      , testProperty "absM: PG (continuation form)" prop_lpgM_abs
      , testProperty "checkedM: PG (continuation form)" prop_lpgM_checked
      , testProperty "restoreM: PG (continuation form, all states)" prop_lpgM_restore
      , testProperty "restoreM: PP (replay-prefix form)" prop_lppM_restore
      , testProperty "checkedM: PP (replay-prefix form)" prop_lppM_checked
      ]
  , testGroup "FocusingM — composition, unit, embedding, store"
      [ testProperty "GP preserved: composeM logM logM" prop_compM_gp_log
      , testProperty "GP preserved: composeM restoreM restoreM" prop_compM_gp_restore
      , testProperty "idM >>> logM observes like logM" prop_lunitM_log
      , testProperty "associativity: (logM >>> logM) >>> logM" prop_lassocM_log
      , testProperty "storeM/fromStoreM roundtrip (logM)" prop_storeM_roundtrip_log
      , testProperty "toEffectful embedding: fstF no-op rebuild" prop_embM_pure
      , testProperty "toEffectfulE agrees with overE (elementE)" prop_embME_agree
      ]
  , testGroup "Law discriminators — effectful (FocusingM)"
      [ testProperty "bare PG (effects must vanish) is false" prop_discM_barePg
      , testProperty "prefix-less PP is false with effects (logM)" prop_discM_ppLog
      , testProperty "prefix-less PP is false for partial plugs" prop_discM_ppPartial
      , testProperty "replay-prefix PP is false for logging" prop_discM_ppReplayLog
      , testProperty "replay-prefix PP is false for sign-flipping residuals" prop_discM_ppReplayAbs
      ]
  , testGroup "Residual shape — reassociation (ROADMAP 7a)"
      [ testProperty "unflatten (flatten ((a,b),c)) = ((a,b),c)" prop_flatten_inverse
      , testProperty "flatten (unflatten (a,(b,c))) = (a,(b,c))" prop_unflatten_inverse
      ]
  , testGroup "Type-changing fragment (ROADMAP 33)"
      [ testProperty "fstF: split form at s ≠ t, a ≠ b" prop_tc_fstF_split
      , testProperty "fstF: plug form" prop_tc_fstF_plug
      , testProperty "sndF: split form" prop_tc_sndF_split
      , testProperty "sndF: plug form" prop_tc_sndF_plug
      , testProperty "composed chain: overF show" prop_tc_composed
      ]
  , testGroup "focusAtE — failure-channel dynamic focus (ROADMAP 34)"
      [ testProperty "valid path extracts the child" prop_focusatE_validPath
      , testProperty "path not takeable: Left (PathError i)" prop_focusatE_offTree
      , testProperty "path absent in a later tree: Left (PathError i)" prop_focusatE_laterMissing
      , testProperty "GP on the success domain" prop_focusatE_gp
      , testProperty "plugE ctx b = Right (rebuild b ctx)" prop_focusatE_plug
      ]
  , testGroup "Navigation algebra (ROADMAP 37)"
      [ testProperty "Rose: pathOf (safeNavigate p t) = p" prop_nav_pathOf_rose
      , testProperty "BinTree: pathOf (safeNavigate p t) = p" prop_nav_pathOf_bintree
      , testProperty "Rose: framesAt (p ++ q) concatenates q-then-p stacks" prop_nav_compose_rose
      , testProperty "lcaPath is a prefix of both paths" prop_nav_lca_prefix
      , testProperty "lcaPath is maximal (no longer common prefix)" prop_nav_lca_maximal
      , testProperty "Rose: childOf recovers the descent selector" prop_nav_childOf_rose
      , testProperty "BinTree: childOf recovers the descent selector" prop_nav_childOf_bintree
      ]
  , testGroup "Generic derivation (ROADMAP 36)"
      [ testProperty "Rose: genericSplit1/genericPlug1 roundtrip" prop_gen_split_plug
      , testProperty "roseGeneric: GP (overF id = id)" prop_gen_rose_gp
      , testProperty "roseGeneric: PG (re-split recovers b)" prop_gen_rose_pg
      , testProperty "roseGeneric: PP (plug c' b2 = plug c b2)" prop_gen_rose_pp
      ]
  , testGroup "Optional focus — zero-or-one (ROADMAP 38)"
      [ testProperty "miss: overO is pass-through (miss short-circuits)" prop_opt_miss
      , testProperty "hit: overO updates the head" prop_opt_hit
      , testProperty "GP on the hit domain" prop_opt_gp
      , testProperty "PG after a hit split" prop_opt_pg
      , testProperty "PP after a hit split" prop_opt_pp
      , testProperty "composed with an always-hit stage" prop_opt_compose
      ]
  , testGroup "Multi-focus merge — two-focus residuals (ROADMAP M-1)"
      [ testProperty "L-MF-SPLIT: mergeTwo rebuilds xs with sorted positions" prop_mf_split_gp
      , testProperty "L-MF-MERGE: distinct positions merge Right (p < q)" prop_mf_merge_disjoint
      , testProperty "L-MF-MERGE: equal positions report MergeConflict" prop_mf_merge_conflict
      , testProperty "L-MF-MERGE: inconsistent residuals report ResidualMismatch" prop_mf_merge_residual
      , testProperty "L-MF-EDIT: disjoint edits commute through the merge" prop_mf_edit_commute
      , testProperty "L-MF-EDIT: mergeEdit agrees with sequential editAt" prop_mf_edit_at
      , testProperty "L-MF-REPLUG: re-merge after a plug plugs identically" prop_mf_replug
      ]
  , testGroup "DAG occurrence→vertex quotient — XE boundary (ROADMAP M-2)"
      [ testProperty "L-XE-OCC: two occurrence paths of one vertex split equal focus, distinct residuals" prop_xe_occ_split
      , testProperty "L-XE-OCC: occurrence GP rebuilds through either residual" prop_xe_occ_gp
      , testProperty "L-XE-VERTEX: occurrence plugs and the vertex-global plug are pairwise distinct" prop_xe_vertex_diverges
      , testProperty "L-XE-DIAG: the diagonal residual is not putback-equivalent to an occurrence residual" prop_xe_diag_notputback
      , testProperty "L-XE-DIAG: diagonal GP rebuilds the source" prop_xe_diag_gp
      , testProperty "L-XE-DIAG: diagonal PG re-splits to the replacement" prop_xe_diag_pg
      , testProperty "L-XE-DIAG: diagonal PP re-derives an equivalent residual" prop_xe_diag_pp
      ]
  , testGroup "Heterogeneous dissection — type-changing residuals (ROADMAP M-3)"
      [ testProperty "L-DIS-HOLE: diagonal GP (plug (split st) = st)" prop_dis_hole_gp
      , testProperty "L-DIS-HOLE: diagonal PG (re-split recovers b)" prop_dis_hole_pg
      , testProperty "L-DIS-HOLE: diagonal PP (plug c' b2 = plug c b2)" prop_dis_hole_pp
      , testProperty "type-changing fragment: split/plug at a ≠ b" prop_dis_typechange
      , testProperty "L-DIS-SHIFT: the step candidate violates GP" prop_dis_shift_gp
      , testProperty "L-DIS-SHIFT: GP fails for every nonempty-joker state" prop_dis_shift_gp_all
      , testProperty "L-DIS-WALK: stepOnce moves the hole right" prop_dis_step
      , testProperty "L-DIS-WALK: walkDissect = map" prop_dis_walk
      ]
  ]

--------------------------------------------------------------------
-- Shared definitions
--------------------------------------------------------------------

data User = User { userFirst :: String, userLast :: String }
  deriving (Eq, Show)

-- | Non-trivial lawful lens (record update), for the conditional-obligation tests.
userLens :: Focusing User User User String String
userLens = fromLensLike userFirst (\u v -> u { userFirst = v })

-- | Unlawful pairs (deliberate), used by the discriminator tests.
badSetLens :: Focusing User User User String String
badSetLens = fromLensLike userFirst (\u _ -> u)

badViewLens :: Focusing User User User String String
badViewLens = fromLensLike (const "") (\u v -> u { userFirst = v })

-- | Index into a non-empty list, drawn from a generated @NonNegative@.
listIndex :: [Int] -> NonNegative Int -> Int
listIndex xs (NonNegative n) = n `mod` length xs

--------------------------------------------------------------------
-- FocusingE fixtures (failure channel)
--------------------------------------------------------------------

-- | Lawful on its success domain: split and plug reject values outside
--   @0 <= _ <= cap@.
limitedE :: Int -> FocusingE String Int Int Int Int Int
limitedE cap = FocusingE
  { splitE = \s -> if s < 0 || s > cap
                    then Left "split out of range"
                    else Right (s, s)
  , plugE  = \_ b -> if b < 0 || b > cap
                      then Left "plug out of range"
                      else Right b
  }

-- | Behavioural observation of a partial focus: focus and putback outcome.
observeE :: FocusingE e c s t a b -> s -> b -> Either e (a, Either e t)
observeE p s b = fmap (\(a, k) -> (a, k b)) (toStoreE p s)

-- | Failure-wiring fixtures. The @explode*E@ legs crash if evaluated, so the
--   short-circuit tests fail loudly when the ordering is wrong.
splitFailE :: FocusingE String () Int Int Int Int
splitFailE = FocusingE
  { splitE = \_ -> Left "split-first"
  , plugE  = \() b -> Right b
  }

explodeSplitE :: FocusingE String () Int Int Int Int
explodeSplitE = FocusingE
  { splitE = \_ -> error "split must not run"
  , plugE  = \_ _ -> error "plug must not run"
  }

explodePlugE :: FocusingE String () Int Int Int Int
explodePlugE = FocusingE
  { splitE = \s -> Right (s, ())
  , plugE  = \_ _ -> error "outer plug must not run"
  }

-- | Inner leg whose plug always fails.
plugFailE :: FocusingE String () Int Int Int Int
plugFailE = FocusingE
  { splitE = \s -> Right (s, ())
  , plugE  = \() _ -> Left "plug-first"
  }

--------------------------------------------------------------------
-- Optional fixtures (zero-or-one)
--------------------------------------------------------------------

-- | List-head optional focus: the miss case is the empty list.
headO :: FocusingO [Int] [Int] [Int] Int Int
headO = FocusingO
  { splitO = \xs -> case xs of { (x:_) -> Just (x, xs); _ -> Nothing }
  , plugO  = \xs y -> case xs of { (_:rest) -> y : rest; [] -> [] }
  }

-- | Two-stage composition with a always-hit stage.
headCompO :: FocusingO ([Int], ()) [Int] [Int] Int Int
headCompO = composeO headO (toOptional (idF :: Focusing () Int Int Int Int))

--------------------------------------------------------------------
-- FocusingM fixtures (effectful rebuild)
--------------------------------------------------------------------

type Log = (,) [String]

-- | Logging lens: the log records every actual change of the focused value
--   (a non-commutative monoid, so replay order is observable).
logM :: FocusingM Log Int Int Int Int Int
logM = FocusingM
  { splitM = \s -> ([], (s, s))
  , plugM  = \c b -> (if c /= b then ["changed " ++ show c ++ "->" ++ show b] else [], b)
  }

-- | Partial absolute-value lens (Maybe): fails on a negative replacement.
absM :: FocusingM Maybe Int Int Int Int Int
absM = FocusingM
  { splitM = \s -> Just (abs s, s)
  , plugM  = \c b -> if b < 0 then Nothing else Just (if c < 0 then negate b else b)
  }

-- | Checked lens (Either): declared domain @s >= 0@ for split and @b >= 0@
--   for plug; plug ignores the residual, so PP holds on successful writes.
checkedM :: FocusingM (Either String) Int Int Int Int Int
checkedM = FocusingM
  { splitM = \s -> if s < 0 then Left "split: negative" else Right (s, s)
  , plugM  = \_ b -> if b < 0 then Left "plug: negative" else Right b
  }

-- | Stateful restore lens: the residual snapshots the state; a successful
--   write restores the snapshot, so a replay cannot be observed.
restoreM :: FocusingM (State Bool) Bool Int Int Int Int
restoreM = FocusingM
  { splitM = \s -> do
      st <- get
      pure (s, st)
  , plugM = \c b -> do
      st <- get
      if st /= c then put c else pure ()
      pure b
  }

-- | Run a state action from both initial states and compare.
stEqM :: Eq x => State Bool x -> State Bool x -> Bool
stEqM a b = and [runState a st == runState b st | st <- [True, False]]

--------------------------------------------------------------------
-- L-GP — Split-plug reconstruction
--   let (a, c) = splitF f s in plugF f c a == s
--------------------------------------------------------------------

prop_lgp_idF :: Int -> Bool
prop_lgp_idF s =
  let (focus, ctx) = splitF idF s
  in plugF idF ctx focus == s

prop_lgp_fstF :: (Int, Int) -> Bool
prop_lgp_fstF pair =
  let (focus, ctx) = splitF fstF pair
  in plugF fstF ctx focus == pair

prop_lgp_sndF :: (Int, Int) -> Bool
prop_lgp_sndF pair =
  let (focus, ctx) = splitF sndF pair
  in plugF sndF ctx focus == pair

prop_lgp_list :: [Int] -> NonNegative Int -> Property
prop_lgp_list xs (NonNegative n) =
  not (null xs) ==> do
    let i = n `mod` length xs
        f = unsafeElementF i
        (focus, ctx) = splitF f xs
    plugF f ctx focus === xs

prop_lgp_roseZip :: Rose Int -> Property
prop_lgp_roseZip t@(Rose _ kids) =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        let f = fromZip z
            (focus, ctx) = splitF f t
        in plugF f ctx focus === t

prop_lgp_binZip :: BinTree Int -> Property
prop_lgp_binZip t@(Node _ _) =
  case down GoLeft (rootZip t) of
    Nothing -> property False
    Just z ->
      let f = fromZip z
          (focus, ctx) = splitF f t
      in plugF f ctx focus === t
prop_lgp_binZip Leaf{} = property True

prop_lgp_pureF :: Int -> Bool
prop_lgp_pureF s =
  let f = pureF id (\_ b -> b)
      (focus, ctx) = splitF f s
  in plugF f ctx focus == s

prop_lgp_composed :: ([Int], String) -> Property
prop_lgp_composed pair =
  not (null (fst pair)) ==> do
    let f = fstF >>> unsafeElementF 0
        (focus, ctx) = splitF f pair
    plugF f ctx focus === pair

--------------------------------------------------------------------
-- L-PG — Retrieve
--   let c = snd (splitF f s) in fst (splitF f (plugF f c b)) == b
--------------------------------------------------------------------

prop_lpg_idF :: Int -> Int -> Bool
prop_lpg_idF s b =
  let c = snd (splitF idF s)
  in fst (splitF idF (plugF idF c b)) == b

prop_lpg_fstF :: (Int, Int) -> Int -> Bool
prop_lpg_fstF p x =
  let c = snd (splitF fstF p)
  in fst (splitF fstF (plugF fstF c x)) == x

prop_lpg_sndF :: (Int, Int) -> Int -> Bool
prop_lpg_sndF p x =
  let c = snd (splitF sndF p)
  in fst (splitF sndF (plugF sndF c x)) == x

prop_lpg_userLens :: String -> String -> String -> Bool
prop_lpg_userLens f0 l0 b =
  let u = User f0 l0
      c = snd (splitF userLens u)
  in fst (splitF userLens (plugF userLens c b)) == b

prop_lpg_elementF :: [Int] -> NonNegative Int -> Int -> Property
prop_lpg_elementF xs nn b =
  not (null xs) ==>
    case elementF (listIndex xs nn) of
      Nothing -> property False
      Just f ->
        let c = snd (splitF f xs)
        in fst (splitF f (plugF f c b)) === b

prop_lpg_unsafeElementF :: [Int] -> NonNegative Int -> Int -> Property
prop_lpg_unsafeElementF xs nn b =
  not (null xs) ==>
    let f = unsafeElementF (listIndex xs nn)
        c = snd (splitF f xs)
    in fst (splitF f (plugF f c b)) === b

prop_lpg_composed :: ([Int], String) -> Int -> Property
prop_lpg_composed pair b =
  not (null (fst pair)) ==>
    let f = fstF >>> unsafeElementF 0
        c = snd (splitF f pair)
    in fst (splitF f (plugF f c b)) === b

--------------------------------------------------------------------
-- L-PP — Overwrite stability
--   plugF f (snd (splitF f (plugF f c b1))) b2 == plugF f c b2
--------------------------------------------------------------------

prop_lpp_idF :: Int -> Int -> Int -> Bool
prop_lpp_idF s b1 b2 =
  let c = snd (splitF idF s)
      (_, c') = splitF idF (plugF idF c b1)
  in plugF idF c' b2 == plugF idF c b2

prop_lpp_fstF :: (Int, Int) -> Int -> Int -> Bool
prop_lpp_fstF p b1 b2 =
  let c = snd (splitF fstF p)
      (_, c') = splitF fstF (plugF fstF c b1)
  in plugF fstF c' b2 == plugF fstF c b2

prop_lpp_userLens :: String -> String -> String -> String -> Bool
prop_lpp_userLens f0 l0 b1 b2 =
  let u = User f0 l0
      c = snd (splitF userLens u)
      (_, c') = splitF userLens (plugF userLens c b1)
  in plugF userLens c' b2 == plugF userLens c b2

prop_lpp_list :: [Int] -> NonNegative Int -> Int -> Int -> Property
prop_lpp_list xs nn b1 b2 =
  not (null xs) ==>
    let f = unsafeElementF (listIndex xs nn)
        c = snd (splitF f xs)
        (_, c') = splitF f (plugF f c b1)
    in plugF f c' b2 === plugF f c b2

prop_lpp_fromZip :: Rose Int -> Rose Int -> Rose Int -> Property
prop_lpp_fromZip t@(Rose _ kids) b1 b2 =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        -- Trivial here: the snapshot residual is constant, so a re-split
        -- after plugging returns the same captured context (docs/conformance.md).
        let f = fromZip z
            c = snd (splitF f t)
            (_, c') = splitF f (plugF f c b1)
        in plugF f c' b2 === plugF f c b2

--------------------------------------------------------------------
-- L-OVF — overF homomorphism
--   overF f (g . h) s == overF f g (overF f h s)
--------------------------------------------------------------------

prop_lovf_fstF :: (Int, Int) -> Fun Int Int -> Fun Int Int -> Property
prop_lovf_fstF pair g h =
  overF fstF (applyFun g . applyFun h) pair
    === overF fstF (applyFun g) (overF fstF (applyFun h) pair)

prop_lovf_sndF :: (Int, Int) -> Fun Int Int -> Fun Int Int -> Property
prop_lovf_sndF pair g h =
  overF sndF (applyFun g . applyFun h) pair
    === overF sndF (applyFun g) (overF sndF (applyFun h) pair)

prop_lovf_list :: [Int] -> NonNegative Int -> Fun Int Int -> Fun Int Int -> Property
prop_lovf_list xs nn g h =
  not (null xs) ==>
    let f = unsafeElementF (listIndex xs nn)
    in overF f (applyFun g . applyFun h) xs
         === overF f (applyFun g) (overF f (applyFun h) xs)

prop_lovf_composed :: ([Int], String) -> Fun Int Int -> Fun Int Int -> Property
prop_lovf_composed pair g h =
  not (null (fst pair)) ==>
    let f = fstF >>> unsafeElementF 0
    in overF f (applyFun g . applyFun h) pair
         === overF f (applyFun g) (overF f (applyFun h) pair)

-- | L-OVF for the embedded lens pair ('userLens', the lawful
--   @fromLensLike@ instance used by the L-PG and L-PP witnesses): the
--   update function composes through 'overF'.
--
--   The generated pair covers arbitrary updates; the fixed pair is
--   non-constant, so the witness does not degenerate when the generated
--   functions are.
prop_lovf_userLens :: String -> String -> Fun String String -> Fun String String -> Property
prop_lovf_userLens f0 l0 g h =
  let u      = User f0 l0
      g'     = applyFun g
      h'     = applyFun h
      fixedG x = reverse x ++ "!"
      fixedH x = x ++ "#"
  in conjoin
       [ overF userLens (g' . h') u
           === overF userLens g' (overF userLens h' u)
       , overF userLens (fixedG . fixedH) u
           === overF userLens fixedG (overF userLens fixedH u)
       ]

--------------------------------------------------------------------
-- L-ASSOC — Composition associativity
--------------------------------------------------------------------

prop_lassoc_tupleChain :: (((Int, Int), String), Bool) -> Bool
prop_lassoc_tupleChain v =
  let f = fstF
      bump (x, y) = (x + 1, y * 2)
      left  = (idF >>> f) >>> fstF
      right = idF >>> (f >>> fstF)
  in overF left bump v == overF right bump v

prop_lassoc_listTupleChain :: ([Int], String) -> Property
prop_lassoc_listTupleChain pair =
  not (null (fst pair)) ==> do
    let f = fstF
        g = unsafeElementF 0
        left  = (f >>> g) >>> idF
        right = f >>> (g >>> idF)
    overF left (+ 1) pair === overF right (+ 1) pair

-- | The reassociation the definitional L-ASSOC/L-UNIT clauses name: the
--   left-nested residual of a three-stage chain flattens to the
--   right-nested one — the components are the same three residuals, so
--   the two chains are the same decomposition, re-paired.  The chains
--   themselves are one function, so the equality is definitional (see
--   the L2 row of docs/foundation.md §3); this witness pins the pairing
--   convention the reassociation identifies.
prop_lassoc_residual :: ((Int, Bool), Char) -> Property
prop_lassoc_residual s =
  let f = fstF :: Focusing Char ((Int, Bool), Char) ((Int, Bool), Char) (Int, Bool) (Int, Bool)
      g = fstF :: Focusing Bool (Int, Bool) (Int, Bool) Int Int
      h = idF  :: Focusing () Int Int Int Int
      left  = (f >>> g) >>> h
      right = f >>> (g >>> h)
  in flatten (snd (splitF left s)) === snd (splitF right s)

--------------------------------------------------------------------
-- L-UNIT — Identity
--------------------------------------------------------------------

prop_lunit_left_fst :: (Int, Int) -> Bool
prop_lunit_left_fst pair =
  let f = fstF
  in overF (idF >>> f) (+ 1) pair == overF f (+ 1) pair

prop_lunit_left_list :: [Int] -> NonNegative Int -> Property
prop_lunit_left_list xs (NonNegative n) =
  not (null xs) ==> do
    let i = n `mod` length xs
        f = unsafeElementF i
    overF (idF >>> f) (* 10) xs === overF f (* 10) xs

prop_lunit_left_zipper :: Rose Int -> Property
prop_lunit_left_zipper t@(Rose _ kids) =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        let f = fromZip z
            bump (Rose x ks) = Rose (x + 1) ks
        in overF (idF >>> f) bump t === overF f bump t

prop_lunit_right_fst :: (Int, Int) -> Bool
prop_lunit_right_fst pair =
  let f = fstF
  in overF (f >>> idF) (+ 1) pair == overF f (+ 1) pair

prop_lunit_right_list :: [Int] -> NonNegative Int -> Property
prop_lunit_right_list xs (NonNegative n) =
  not (null xs) ==> do
    let i = n `mod` length xs
        f = unsafeElementF i
    overF (f >>> idF) (* 10) xs === overF f (* 10) xs

prop_lunit_right_zipper :: Rose Int -> Property
prop_lunit_right_zipper t@(Rose _ kids) =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        let f = fromZip z
            bump (Rose x ks) = Rose (x + 1) ks
        in overF (f >>> idF) bump t === overF f bump t

--------------------------------------------------------------------
-- Occurrence ≠ value — positional-encoding checks
--   Fixed-instance corollary of L-GP: two positions of one instance
--   whose values coincide carry different residuals.
--------------------------------------------------------------------

prop_occ_list :: [Int] -> Property
prop_occ_list xs =
  length xs >= 2 ==> do
    let f0 = unsafeElementF 0
        f1 = unsafeElementF 1
        (a0, c0) = splitF f0 xs
        (a1, c1) = splitF f1 xs
    property $ if a0 == a1 then c0 /= c1 else True

prop_occ_rose :: Property
prop_occ_rose =
  forAll genRoseWithDup $ \t ->
    case safeNavigate [0] t of
      Just z0 ->
        case safeNavigate [1] t of
          Just z1 ->
            let f0 = fromZip z0
                f1 = fromZip z1
                (a0, c0) = splitF f0 t
                (a1, c1) = splitF f1 t
            in property $ if a0 == a1 then c0 /= c1 else True
          Nothing -> property True
      Nothing -> property True

prop_occ_binTree :: Property
prop_occ_binTree =
  forAll genBinWithDup $ \t ->
    case safeNavigate [GoLeft] t of
      Just zL ->
        case safeNavigate [GoRight] t of
          Just zR ->
            let fL = fromZip zL
                fR = fromZip zR
                (aL, cL) = splitF fL t
                (aR, cR) = splitF fR t
            in property $ if aL == aR then cL /= cR else True
          Nothing -> property True
      Nothing -> property True

--------------------------------------------------------------------
-- ZipTree law & navigation
--------------------------------------------------------------------

prop_zip_roseRoundtrip :: Rose Int -> Property
prop_zip_roseRoundtrip t@(Rose _ kids) =
  not (null kids) ==>
    case descend (0 :: Int) t of
      Nothing -> property False
      Just (child, frame) -> ascend frame child === t

prop_zip_binRoundtrip :: BinTree Int -> Property
prop_zip_binRoundtrip t@(Node _ _) =
  case descend GoLeft t of
    Nothing -> property False
    Just (child, frame) -> ascend frame child === t
prop_zip_binRoundtrip Leaf{} = property True

prop_zip_updown :: Rose Int -> Property
prop_zip_updown t@(Rose _ kids) =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z' ->
        case up z' of
          Nothing -> property False
          Just z'' -> current z'' === current (rootZip t)

prop_zip_rootUp :: Rose Int -> Bool
prop_zip_rootUp t =
  case up (rootZip t) of
    Nothing -> True
    _       -> False

prop_zip_multilevel :: Rose Int -> Property
prop_zip_multilevel t@(Rose _ kids) =
  length kids >= 2 ==>
    case safeNavigate [0] t of
      Just (Zip (Rose _ grandKids) _) ->
        if not (null grandKids)
          then
            case safeNavigate [0, 0] t of
              Just z2 ->
                let f0 = fromZip (rootZip t)
                    f2 = fromZip z2
                    (_, c0) = splitF f0 t
                    (_, c2) = splitF f2 t
                in length c2 === length c0 + 2
              Nothing -> property True
          else property True
      _ -> property True

--------------------------------------------------------------------
-- Snapshot contracts (fromZip)
--------------------------------------------------------------------

prop_contract_zip_ignoresInput :: Rose Int -> Rose Int -> Property
prop_contract_zip_ignoresInput t@(Rose _ kids) t' =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        let f = fromZip z
        in conjoin
             [ fst (splitF f t') === current z
             , snd (splitF f t') === context z
             ]

prop_contract_zip_pgCaptured :: Rose Int -> Rose Int -> Property
prop_contract_zip_pgCaptured t@(Rose _ kids) b =
  not (null kids) ==>
    case down (0 :: Int) (rootZip t) of
      Nothing -> property False
      Just z ->
        let f = fromZip z
            a = fst (splitF f t)
            c = snd (splitF f t)
        in fst (splitF f (plugF f c b)) === a

--------------------------------------------------------------------
-- Law discriminators — unlawful pureF pairs
--------------------------------------------------------------------

prop_disc_pureF_gp :: Bool
prop_disc_pureF_gp =
  let u0 = User "alice" "smith"
      a = fst (splitF badViewLens u0)
      c = snd (splitF badViewLens u0)
  in plugF badViewLens c a /= u0

prop_disc_pureF_pg :: Bool
prop_disc_pureF_pg =
  let u0 = User "alice" "smith"
      c = snd (splitF badSetLens u0)
  in fst (splitF badSetLens (plugF badSetLens c "bob")) /= "bob"

--------------------------------------------------------------------
-- Law discriminators — the residual-image premise
--------------------------------------------------------------------

-- | The optional rung: the empty list is not in @headO@'s residual image
--   (@splitO@ reports a miss there), and an off-image residual filled
--   into an optional focus is exactly that miss — observable
--   pass-through, not a hit whose re-split would recover the plugged
--   value.  So the premise @c ∈ R(f)@ is load-bearing on this rung too.
prop_discO_offImage :: Property
prop_discO_offImage = conjoin
  [ splitO headO ([] :: [Int]) === Nothing
  , overO headO (+ 1) [] === []
  ]

-- | The failure-channel rung: the residual @([1,2],[])@ describes index
--   2, so plugging through it at @9@ succeeds — and the re-split of the
--   result then reports index 0's element, not the plugged @9@.  The
--   premise, not the type, is what excludes the case.
prop_discE_offImage :: Property
prop_discE_offImage = conjoin
  [ plugE (elementE 0) ([1, 2], []) 9
      === (Right [1, 2, 9] :: Either ListError [Int])
  , fmap fst (splitE (elementE 0) [1, 2, 9])
      === (Right 1 :: Either ListError Int)
  ]

-- | The same shape through the effectful lift: @toEffectfulE@ of the
--   failure channel re-splits to index 0's element, so the effectful
--   statement carries the residual premise as well.
prop_discM_offImage :: Property
prop_discM_offImage =
  splitM (toEffectfulE (elementE 0)) [1, 2, 9]
    === (Right (1, ([], [2, 9]))
          :: Either ListError (Int, ([Int], [Int])))

--------------------------------------------------------------------
-- focusAt — dynamic zipper focus
--------------------------------------------------------------------

prop_focusat_valid :: Rose Int -> Property
prop_focusat_valid t@(Rose _ kids) =
  not (null kids) ==>
    case focusAt [0 :: Int] t of
      Nothing -> property False
      Just f ->
        case kids of
          (k0:_) -> fst (splitF f t) === k0
          []     -> property False

prop_focusat_inputInvariant :: Rose Int -> Rose Int -> Property
prop_focusat_inputInvariant t1@(Rose _ kids1) t2@(Rose _ kids2) =
  (not (null kids1) && not (null kids2)) ==>
    case focusAt [0 :: Int] t1 of
      Nothing -> property False
      Just f ->
        case kids2 of
          (k2:_) -> fst (splitF f t2) === k2
          []     -> property False

prop_focusat_gp :: Rose Int -> Rose Int -> Property
prop_focusat_gp t0@(Rose _ kids0) t1@(Rose _ kids1) =
  (not (null kids0) && not (null kids1)) ==>
    case focusAt [0 :: Int] t0 of
      Nothing -> property False
      Just f -> plugF f (snd (splitF f t1)) (fst (splitF f t1)) === t1

prop_focusat_pg :: Rose Int -> Rose Int -> Property
prop_focusat_pg t@(Rose _ kids) b =
  not (null kids) ==>
    case focusAt [0 :: Int] t of
      Nothing -> property False
      Just f ->
        let c = snd (splitF f t)
        in fst (splitF f (plugF f c b)) === b

prop_focusat_pp :: Rose Int -> Rose Int -> Rose Int -> Property
prop_focusat_pp t@(Rose _ kids) b1 b2 =
  not (null kids) ==>
    case focusAt [0 :: Int] t of
      Nothing -> property False
      Just f ->
        let c = snd (splitF f t)
            (_, c') = splitF f (plugF f c b1)
        in plugF f c' b2 === plugF f c b2

prop_focusat_missingSelector :: Rose Int -> Bool
prop_focusat_missingSelector t =
  case focusAt [(-1) :: Int] t of
    Nothing -> True
    _       -> False

prop_focusat_noChildren :: Rose Int -> Property
prop_focusat_noChildren t@(Rose _ kids) =
  null kids ==>
    case focusAt [0 :: Int] t of
      Nothing -> property True
      _       -> property False

prop_focusat_deferredError :: Rose Int -> Property
prop_focusat_deferredError t@(Rose _ kids) =
  not (null kids) ==>
    case focusAt [0 :: Int] t of
      Nothing -> property False
      Just f ->
        ioProperty $ do
          r <- try (evaluate (fst (splitF f (Rose (0 :: Int) [])))) :: IO (Either ErrorCall (Rose Int))
          pure $ case r of
            Left e  -> "focusAt" `isInfixOf` show e
            Right _ -> False

--------------------------------------------------------------------
-- elementAt — checked list focus
--------------------------------------------------------------------

prop_elementat_total :: [Int] -> NonNegative Int -> Property
prop_elementat_total xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in case elementAt i xs of
         Nothing -> property False
         Just f ->
           overF f (+1) xs === take i xs ++ [xs !! i + 1] ++ drop (i + 1) xs

prop_elementat_outOfDomain :: [Int] -> Bool
prop_elementat_outOfDomain xs =
  isNothing (elementAt (-1) xs) && isNothing (elementAt (length xs) xs)

prop_elementat_matchesElementF :: [Int] -> NonNegative Int -> Property
prop_elementat_matchesElementF xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in fmap (\f -> overF f (+1) xs) (elementAt i xs)
         === fmap (\f -> overF f (+1) xs) (elementF i)

--------------------------------------------------------------------
-- L-NORM — canonical form (ROADMAP 0e)
--------------------------------------------------------------------

prop_lnorm_toVL :: (Int, Int) -> Fun Int Int -> Property
prop_lnorm_toVL s g =
  let f   = fstF :: Focusing Int (Int, Int) (Int, Int) Int Int
      foc = mkFocal f
      k x = Just (applyFun g x)
  in toVL (normalize foc) k s === toVL foc k s

prop_lnorm_overFocal :: ([Int], String) -> Fun Int Int -> Property
prop_lnorm_overFocal s g =
  not (null (fst s)) ==>
    let outer = mkFocal (fstF :: Focusing String ([Int], String) ([Int], String) [Int] [Int])
        inner = mkFocal (unsafeElementF 0)
        comp  = composeFocal outer inner
        h = applyFun g
    in overFocal (normalize comp) h s === overFocal comp h s

--------------------------------------------------------------------
-- L-TVL — toVL composition (ROADMAP 0e)
--------------------------------------------------------------------

prop_ltvl_composedList :: ([Int], String) -> Fun Int Int -> Property
prop_ltvl_composedList s g =
  not (null (fst s)) ==>
    let outer = mkFocal (fstF :: Focusing String ([Int], String) ([Int], String) [Int] [Int])
        inner = mkFocal (unsafeElementF 0)
        comp  = composeFocal outer inner
        k x = Just (applyFun g x)
    in toVL comp k s === toVL outer (toVL inner k) s

prop_ltvl_fstFst :: ((Int, Int), Int) -> Fun Int Int -> Property
prop_ltvl_fstFst s g =
  let outer = mkFocal (fstF :: Focusing Int ((Int, Int), Int) ((Int, Int), Int) (Int, Int) (Int, Int))
      inner = mkFocal (fstF :: Focusing Int (Int, Int) (Int, Int) Int Int)
      comp  = composeFocal outer inner
      k x = Just (applyFun g x)
  in toVL comp k s === toVL outer (toVL inner k) s

--------------------------------------------------------------------
-- Concrete examples (regression)
--------------------------------------------------------------------

prop_concrete_tuple :: Property
prop_concrete_tuple =
  overF fstF show (42 :: Int, "hello") === ("42", "hello")

prop_concrete_list :: Property
prop_concrete_list =
  overF (unsafeElementF 1) (*10) ([1, 2, 3] :: [Int]) === [1, 20, 3]

--------------------------------------------------------------------
-- elementF contract
--------------------------------------------------------------------

prop_elementf_negative :: [Int] -> Bool
prop_elementf_negative _ = isNothing (elementF (-1 :: Int))

--------------------------------------------------------------------
-- Edit independence (observation)
--------------------------------------------------------------------

prop_obs_independentFoci :: ([Int], [Int]) -> Property
prop_obs_independentFoci (xs, ys) =
  not (null xs) && not (null ys) ==> do
    let fLs = fstF >>> unsafeElementF 0
        fRs = sndF >>> unsafeElementF 0
        applyLsThenRs t = overF fLs (const 99) (overF fRs (const 77) t)
        applyRsThenLs t = overF fRs (const 77) (overF fLs (const 99) t)
        input = (xs, ys)
    applyLsThenRs input === applyRsThenLs input

--------------------------------------------------------------------
-- FocusingE — partial channel (success-premise laws)
--------------------------------------------------------------------

prop_lgpE_idE :: Int -> Bool
prop_lgpE_idE s = overE idE id s == (Right s :: Either String Int)

prop_lgpE_limited :: Int -> Bool
prop_lgpE_limited s =
  case splitE (limitedE 10) s of
    Left _       -> True
    Right (a, c) -> plugE (limitedE 10) c a == Right s

prop_lgpE_embedFstF :: (Int, Int) -> Bool
prop_lgpE_embedFstF p =
  overE (toPartial fstF) id p == (Right p :: Either String (Int, Int))

prop_lpgE_limited :: Int -> Int -> Bool
prop_lpgE_limited s b =
  case splitE (limitedE 10) s of
    Left _       -> True
    Right (_, c) -> case plugE (limitedE 10) c b of
      Left _       -> True
      Right t      -> case splitE (limitedE 10) t of
        Right (a', _) -> a' == b
        Left _        -> False

prop_lpgE_embed :: (Int, Int) -> Int -> Bool
prop_lpgE_embed p b =
  let f = toPartial (fstF :: Focusing Int (Int, Int) (Int, Int) Int Int)
            :: FocusingE String Int (Int, Int) (Int, Int) Int Int
  in case splitE f p of
       Left _       -> False
       Right (_, c) -> case plugE f c b of
         Left _       -> False
         Right t      -> case splitE f t of
           Right (a', _) -> a' == b
           Left _        -> False

prop_lppE_limited :: Int -> Int -> Int -> Bool
prop_lppE_limited s b1 b2 =
  case splitE (limitedE 10) s of
    Left _       -> True
    Right (_, c) -> case plugE (limitedE 10) c b1 of
      Left _          -> True
      Right t         -> case splitE (limitedE 10) t of
        Left _        -> False
        Right (_, c') -> plugE (limitedE 10) c' b2 == plugE (limitedE 10) c b2

prop_lppE_composed :: Int -> Int -> Int -> Bool
prop_lppE_composed s b1 b2 =
  let p = composeE (limitedE 10) (limitedE 10)
  in case splitE p s of
       Left _       -> True
       Right (_, c) -> case plugE p c b1 of
         Left _          -> True
         Right t         -> case splitE p t of
           Left _        -> False
           Right (_, c') -> plugE p c' b2 == plugE p c b2

prop_lovfE_prefix :: Int -> Fun Int Int -> Fun Int Int -> Bool
prop_lovfE_prefix s fg fh =
  let p = limitedE 10
      g = applyFun fg
      h = applyFun fh
  in case overE p h s of
       Left _  -> True
       Right t -> overE p (g . h) s == overE p g t

prop_scE_splitShortCircuit :: Bool
prop_scE_splitShortCircuit =
  overE (composeE splitFailE explodeSplitE) id 0 == Left "split-first"

prop_scE_plugOrder :: Bool
prop_scE_plugOrder =
  overE (composeE explodePlugE plugFailE) id 0 == Left "plug-first"

prop_embE_compose :: ((Int, Int), Bool) -> Bool
prop_embE_compose s =
  overE (toPartial (fstF >>> sndF)) (+1) s
    == (overE (composeE (toPartial fstF) (toPartial sndF)) (+1) s
          :: Either String ((Int, Int), Bool))

prop_storeE_roundtrip :: Int -> Int -> Bool
prop_storeE_roundtrip s b =
  observeE (limitedE 10) s b
    == observeE (fromStoreE (toStoreE (limitedE 10))) s b

prop_discE_ppNeedsSuccess :: Bool
prop_discE_ppNeedsSuccess =
  let p = limitedE 10
  in (overE p (const (-1)) 0 >>= overE p (const 2))
       /= overE p (const 2) 0

prop_discE_uncondOVF :: Bool
prop_discE_uncondOVF =
  let p = limitedE 10
  in overE p (const 2) 0
       /= (overE p (const (-1)) 0 >>= overE p (const 2))

--------------------------------------------------------------------
-- elementE — failure-channel list focus
--------------------------------------------------------------------

prop_elementE_negative :: [Int] -> Bool
prop_elementE_negative xs =
  splitE (elementE (-1)) xs
    == (Left (NegativeIndex (-1)) :: Either ListError (Int, ([Int], [Int])))

prop_elementE_pastEnd :: [Int] -> Bool
prop_elementE_pastEnd xs =
  splitE (elementE (length xs)) xs
    == (Left (PastEnd (length xs)) :: Either ListError (Int, ([Int], [Int])))

prop_elementE_inBounds :: [Int] -> NonNegative Int -> Property
prop_elementE_inBounds xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in case splitAt i xs of
         (l, x : r) -> splitE (elementE i) xs === Right (x, (l, r))
         _          -> property False

prop_elementE_lgp :: [Int] -> NonNegative Int -> Property
prop_elementE_lgp xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in case splitE (elementE i) xs of
         Left _       -> property False
         Right (a, c) -> plugE (elementE i) c a === Right xs

prop_elementE_lpg :: [Int] -> NonNegative Int -> Int -> Property
prop_elementE_lpg xs nn b =
  not (null xs) ==>
    let i = listIndex xs nn
    in case splitE (elementE i) xs of
         Left _       -> property False
         Right (_, c) -> case plugE (elementE i) c b of
           Left _        -> property True
           Right t       -> case splitE (elementE i) t of
             Right (a', _) -> a' === b
             Left _        -> property False

prop_elementE_lpp :: [Int] -> NonNegative Int -> Int -> Int -> Property
prop_elementE_lpp xs nn b1 b2 =
  not (null xs) ==>
    let i = listIndex xs nn
    in case splitE (elementE i) xs of
         Left _       -> property False
         Right (_, c) -> case plugE (elementE i) c b1 of
           Left _          -> property True
           Right t         -> case splitE (elementE i) t of
             Left _        -> property False
             Right (_, c') -> plugE (elementE i) c' b2 === plugE (elementE i) c b2

prop_elementE_matchesElementF :: [Int] -> NonNegative Int -> Property
prop_elementE_matchesElementF xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in case elementF i of
         Nothing -> property False
         Just f  -> overE (elementE i) (+1) xs === Right (overF f (+1) xs)

--------------------------------------------------------------------
-- FocusingM — effectful laws (success / effect conditions)
--------------------------------------------------------------------

prop_lgpM_log :: Int -> Bool
prop_lgpM_log s = (splitM logM s >>= \(a, c) -> plugM logM c a) == ([], s)

prop_lgpM_abs :: Int -> Bool
prop_lgpM_abs s = (splitM absM s >>= \(a, c) -> plugM absM c a) == Just s

prop_lgpM_checkedDomain :: NonNegative Int -> Bool
prop_lgpM_checkedDomain (NonNegative s) =
  (splitM checkedM s >>= \(a, c) -> plugM checkedM c a) == Right s

prop_lgpM_restore :: Int -> Bool
prop_lgpM_restore s =
  stEqM (splitM restoreM s >>= \(a, c) -> plugM restoreM c a) (pure s)

prop_lpgM_log :: Int -> Int -> Bool
prop_lpgM_log c b =
  (do t <- plugM logM c b; (a', c') <- splitM logM t; pure (t, (a', c'), a'))
    == (do t <- plugM logM c b; (a', c') <- splitM logM t; pure (t, (a', c'), b))

prop_lpgM_abs :: Int -> Int -> Bool
prop_lpgM_abs c b =
  (do t <- plugM absM c b; (a', c') <- splitM absM t; pure (t, (a', c'), a'))
    == (do t <- plugM absM c b; (a', c') <- splitM absM t; pure (t, (a', c'), b))

prop_lpgM_checked :: Int -> Int -> Bool
prop_lpgM_checked c b =
  (do t <- plugM checkedM c b; (a', c') <- splitM checkedM t; pure (t, (a', c'), a'))
    == (do t <- plugM checkedM c b; (a', c') <- splitM checkedM t; pure (t, (a', c'), b))

prop_lpgM_restore :: Bool -> Int -> Bool
prop_lpgM_restore c b =
  stEqM (do t <- plugM restoreM c b; (a', c') <- splitM restoreM t; pure (t, (a', c'), a'))
        (do t <- plugM restoreM c b; (a', c') <- splitM restoreM t; pure (t, (a', c'), b))

prop_lppM_restore :: Bool -> Int -> Int -> Bool
prop_lppM_restore c b1 b2 =
  stEqM (do _ <- plugM restoreM c b1; plugM restoreM c b2)
        (do t <- plugM restoreM c b1; (_, c') <- splitM restoreM t; plugM restoreM c' b2)

prop_lppM_checked :: Int -> Int -> Int -> Bool
prop_lppM_checked c b1 b2 =
  (do _ <- plugM checkedM c b1; plugM checkedM c b2)
    == (do t <- plugM checkedM c b1; (_, c') <- splitM checkedM t; plugM checkedM c' b2)

--------------------------------------------------------------------
-- FocusingM — composition, unit, embedding, store
--------------------------------------------------------------------

prop_compM_gp_log :: Int -> Bool
prop_compM_gp_log s =
  let p = composeM logM logM
  in (splitM p s >>= \(a, c) -> plugM p c a) == ([], s)

prop_compM_gp_restore :: Int -> Bool
prop_compM_gp_restore s =
  let p = composeM restoreM restoreM
  in stEqM (splitM p s >>= \(a, c) -> plugM p c a) (pure s)

prop_lunitM_log :: Int -> Int -> Bool
prop_lunitM_log s b =
  fmap (\(a, k) -> (a, k b)) (storeM (composeM idM logM) s)
    == fmap (\(a, k) -> (a, k b)) (storeM logM s)

prop_lassocM_log :: Int -> Int -> Bool
prop_lassocM_log s b =
  let obs p = fmap (\(a, k) -> (a, k b)) (storeM p s)
  in obs (composeM (composeM logM logM) logM) == obs (composeM logM (composeM logM logM))

prop_storeM_roundtrip_log :: Int -> Int -> Bool
prop_storeM_roundtrip_log s b =
  fmap (\(a, k) -> (a, k b)) (storeM logM s)
    == fmap (\(a, k) -> (a, k b)) (storeM (fromStoreM (storeM logM)) s)

prop_embM_pure :: (Int, Bool) -> Bool
prop_embM_pure p =
  overM (toEffectful (fstF :: Focusing Bool (Int, Bool) (Int, Bool) Int Int)) id p
    == (Just p :: Maybe (Int, Bool))

prop_embME_agree :: [Int] -> NonNegative Int -> Property
prop_embME_agree xs nn =
  not (null xs) ==>
    let i = listIndex xs nn
    in overM (toEffectfulE (elementE i)) (+1) xs === overE (elementE i) (+1) xs

--------------------------------------------------------------------
-- Law discriminators — effectful (FocusingM)
--------------------------------------------------------------------

prop_discM_barePg :: Bool
prop_discM_barePg =
  (do t <- plugM logM 0 1; (a', _) <- splitM logM t; pure a') /= pure (1 :: Int)

prop_discM_ppLog :: Bool
prop_discM_ppLog =
  (do t <- plugM logM (-2) (-1); (_, c') <- splitM logM t; plugM logM c' (-2))
    /= plugM logM (-2) (-2)

prop_discM_ppPartial :: Bool
prop_discM_ppPartial =
  (do t <- plugM checkedM 0 (-1); (_, c') <- splitM checkedM t; plugM checkedM c' 5)
    /= plugM checkedM 0 5

prop_discM_ppReplayLog :: Bool
prop_discM_ppReplayLog =
  (do _ <- plugM logM 0 1; plugM logM 0 3)
    /= (do t <- plugM logM 0 1; (_, c') <- splitM logM t; plugM logM c' 3)

prop_discM_ppReplayAbs :: Bool
prop_discM_ppReplayAbs =
  (do _ <- plugM absM (-2) 0; plugM absM (-2) 1)
    /= (do t <- plugM absM (-2) 0; (_, c') <- splitM absM t; plugM absM c' 1)

--------------------------------------------------------------------
-- Residual shape — reassociation (ROADMAP 7a)
--------------------------------------------------------------------

prop_flatten_inverse :: Int -> Bool -> Char -> Bool
prop_flatten_inverse a b c =
  unflatten (flatten ((a, b), c)) == ((a, b), c)

prop_unflatten_inverse :: Int -> Bool -> Char -> Bool
prop_unflatten_inverse a b c =
  flatten (unflatten ((a, (b, c)) :: Residual3 Int Bool Char)) == (a, (b, c))

--------------------------------------------------------------------
-- Type-changing fragment (ROADMAP 33)
--------------------------------------------------------------------

prop_tc_fstF_split :: Int -> Bool -> Bool
prop_tc_fstF_split n c =
  splitF (fstF :: Focusing Bool (Int, Bool) (String, Bool) Int String) (n, c) == (n, c)

prop_tc_fstF_plug :: Bool -> String -> Bool
prop_tc_fstF_plug c s =
  plugF (fstF :: Focusing Bool (Int, Bool) (String, Bool) Int String) c s == (s, c)

prop_tc_sndF_split :: Int -> Bool -> Bool
prop_tc_sndF_split n c =
  splitF (sndF :: Focusing Int (Int, Bool) (Int, String) Bool String) (n, c) == (c, n)

prop_tc_sndF_plug :: Int -> String -> Bool
prop_tc_sndF_plug n s =
  plugF (sndF :: Focusing Int (Int, Bool) (Int, String) Bool String) n s == (n, s)

-- | A two-stage chain that changes both the whole and the focus types: the
--   second component of an outer pair, then the first component of the inner pair.
tcComposed :: Focusing (Int, Bool) (Int, (Int, Bool)) (Int, (String, Bool)) Int String
tcComposed = composeF
  (sndF :: Focusing Int (Int, (Int, Bool)) (Int, (String, Bool)) (Int, Bool) (String, Bool))
  (fstF :: Focusing Bool (Int, Bool) (String, Bool) Int String)

prop_tc_composed :: Int -> Int -> Bool -> Bool
prop_tc_composed n x c =
  overF tcComposed show (n, (x, c)) == (n, (show x, c))

--------------------------------------------------------------------
-- focusAtE — failure-channel dynamic focus (ROADMAP 34)
--------------------------------------------------------------------

-- | Number of leading path steps that can be taken in the supplied tree.
--   When the path does not exist in the tree this is the 0-based index of
--   the first failing step.
validPrefix :: [Int] -> Rose Int -> Int
validPrefix p t = go 0 p (rootZip t)
  where
    go i []       _ = i
    go i (c : cs) z = case down c z of
      Nothing -> i
      Just z' -> go (i + 1) cs z'

prop_focusatE_validPath :: Rose Int -> Property
prop_focusatE_validPath t =
  forAll (genPathIn t) $ \p ->
    case safeNavigate p t of
      Nothing -> property False
      Just z  ->
        splitE (focusAtE p) t === Right (current z, context z)

prop_focusatE_offTree :: Rose Int -> Property
prop_focusatE_offTree t =
  forAll (genOffTreePath t) $ \p ->
    isNothing (safeNavigate p t) ==>
      splitE (focusAtE p) t
        === (Left (PathError (validPrefix p t))
              :: Either PathError (Rose Int, [RoseFrame Int]))

prop_focusatE_laterMissing :: Rose Int -> Property
prop_focusatE_laterMissing t@(Rose _ kids) =
  not (null kids) ==>
    case focusAt [0 :: Int] t of
      Nothing -> property False
      Just _  ->
        splitE (focusAtE [0 :: Int]) (Rose (0 :: Int) [])
          === (Left (PathError 0) :: Either PathError (Rose Int, [RoseFrame Int]))

prop_focusatE_gp :: Rose Int -> Rose Int -> Property
prop_focusatE_gp (Rose _ kids0) t1 =
  not (null kids0) ==>
    let f = focusAtE [0 :: Int]
              :: FocusingE PathError [RoseFrame Int] (Rose Int) (Rose Int) (Rose Int) (Rose Int)
    in case splitE f t1 of
         Left _       -> property True
         Right (a, c) -> plugE f c a === Right t1

prop_focusatE_plug :: Rose Int -> Rose Int -> Property
prop_focusatE_plug t b =
  forAll (genPathIn t) $ \p ->
    case safeNavigate p t of
      Nothing -> property False
      Just z  ->
        let f = focusAtE []
                  :: FocusingE PathError [RoseFrame Int] (Rose Int) (Rose Int) (Rose Int) (Rose Int)
        in plugE f (context z) b === Right (rebuild b (context z))

--------------------------------------------------------------------
-- Navigation algebra (ROADMAP 37)
--------------------------------------------------------------------

-- | A path generated in a tree round-trips through navigation: the context
--   stack reached by @p@ records exactly the selectors of @p@, root-first.
prop_nav_pathOf_rose :: Rose Int -> Property
prop_nav_pathOf_rose t =
  forAll (genPathIn t) $ \p ->
    case safeNavigate p t of
      Nothing -> property False
      Just z  -> pathOf z === p

prop_nav_pathOf_bintree :: BinTree Int -> Property
prop_nav_pathOf_bintree t =
  forAll (genBinPathIn t) $ \p ->
    case safeNavigate p t of
      Nothing -> property False
      Just z  -> pathOf z === p

-- | Navigation splits over path concatenation: the context stack of @p ++ q@
--   concatenates the nearer-first stacks of @q@ (taken from the focus of @p@)
--   and of @p@ — the law documented on 'framesAt'.
prop_nav_compose_rose :: Rose Int -> Property
prop_nav_compose_rose t =
  forAll (genPathIn t) $ \p ->
    case safeNavigate p t of
      Nothing -> property False
      Just z  ->
        forAll (genPathIn (current z)) $ \q ->
          framesAt (p ++ q) t === ((++) <$> framesAt q (current z) <*> framesAt p t)

prop_nav_lca_prefix :: [Int] -> [Int] -> Bool
prop_nav_lca_prefix p q =
  let l = lcaPath p q
  in l `isPrefixOf` p && l `isPrefixOf` q

prop_nav_lca_maximal :: [Int] -> [Int] -> Bool
prop_nav_lca_maximal p q =
  let l = lcaPath p q
  in all (\k -> take k p /= take k q)
         [length l + 1 .. min (length p) (length q)]

-- | A frame records the selector that reached it: for a successful descent,
--   @childOf@ returns the selector used.
prop_nav_childOf_rose :: Rose Int -> Property
prop_nav_childOf_rose t@(Rose _ kids) =
  not (null kids) ==>
    forAll (chooseInt (0, length kids - 1)) $ \idx ->
      case descend idx t of
        Nothing      -> property False
        Just (_, fr) -> childOf t fr === idx

prop_nav_childOf_bintree :: BinTree Int -> Property
prop_nav_childOf_bintree Leaf{} = property True
prop_nav_childOf_bintree t@(Node _ _) =
  conjoin [check GoLeft, check GoRight]
  where
    check c = case descend c t of
      Nothing      -> property False
      Just (_, fr) -> childOf t fr === c

--------------------------------------------------------------------
-- Generic derivation — one-hole contexts (ROADMAP 36)
--------------------------------------------------------------------

-- | Generic focus at the leftmost direct parameter occurrence: for a rose
--   tree that is the root label (the children sit under the list functor and
--   recursion, so they have no direct occurrence).
roseGeneric :: Focusing (Ctx1 (Rep1 Rose) Int) (Rose Int) (Rose Int) Int Int
roseGeneric = genericFocus

-- | The decomposition always succeeds for @Rose@ (the root label is a direct
--   occurrence); @Nothing@ is a real failure.
prop_gen_split_plug :: Rose Int -> Bool
prop_gen_split_plug t =
  case genericSplit1 t of
    Just (a, c) -> genericPlug1 c a == t
    Nothing     -> False

prop_gen_rose_gp :: Rose Int -> Bool
prop_gen_rose_gp t = overF roseGeneric id t == t

-- | The re-hit clause of L-PG, exercised with a fresh replacement: the
--   residual @c@ comes from the split, so it lies in the residual image, and
--   plugging a replacement @b@ through it must re-split to exactly @b@.
prop_gen_rose_pg :: Rose Int -> Int -> Bool
prop_gen_rose_pg t b =
  let (_a, c) = splitF roseGeneric t
      (a', _) = splitF roseGeneric (plugF roseGeneric c b)
  in a' == b

prop_gen_rose_pp :: Rose Int -> Int -> Int -> Bool
prop_gen_rose_pp t b1 b2 =
  let (_, c)  = splitF roseGeneric t
      (_, c') = splitF roseGeneric (plugF roseGeneric c b1)
  in plugF roseGeneric c' b2 == plugF roseGeneric c b2

--------------------------------------------------------------------
-- Optional focus — zero-or-one (ROADMAP 38)
--------------------------------------------------------------------

-- | A miss has defined behavior: pass-through, for both the bare and the
--   composed focus (the composed miss comes from the first stage).
prop_opt_miss :: Fun Int Int -> Bool
prop_opt_miss fh =
  overO headO (applyFun fh) [] == []
    && overO headCompO (applyFun fh) [] == []

prop_opt_hit :: Int -> [Int] -> Fun Int Int -> Bool
prop_opt_hit x xs fh =
  overO headO (applyFun fh) (x : xs) == applyFun fh x : xs

prop_opt_gp :: Int -> [Int] -> Bool
prop_opt_gp x xs =
  case splitO headO (x : xs) of
    Just (a, c) -> plugO headO c a == x : xs
    Nothing     -> False

-- | L-PG on the hit domain: @c@ comes from the split, so it is in the
--   residual image — that is the law's premise (an off-image residual is
--   pinned by 'prop_discO_offImage').
prop_opt_pg :: Int -> [Int] -> Int -> Bool
prop_opt_pg x xs y =
  case splitO headO (x : xs) of
    Just (_, c) -> case splitO headO (plugO headO c y) of
      Just (a', _) -> a' == y
      Nothing      -> False
    Nothing -> False

-- | L-PP on the hit domain: both residuals (@c@ and the re-derived @c'@)
--   come from the split, so the law is stated on the residual image — the
--   premise, again (see 'prop_discO_offImage').
prop_opt_pp :: Int -> [Int] -> Int -> Int -> Bool
prop_opt_pp x xs b1 b2 =
  case splitO headO (x : xs) of
    Just (_, c) -> case splitO headO (plugO headO c b1) of
      Just (_, c') -> plugO headO c' b2 == plugO headO c b2
      Nothing      -> False
    Nothing -> False

prop_opt_compose :: Int -> [Int] -> Fun Int Int -> Bool
prop_opt_compose x xs fh =
  overO headCompO (applyFun fh) (x : xs) == applyFun fh x : xs

--------------------------------------------------------------------
-- QuickCheck generators
--------------------------------------------------------------------

instance Arbitrary a => Arbitrary (BinTree a) where
  arbitrary = sized go
    where
      go 0 = Leaf <$> arbitrary
      go n = oneof
        [ Leaf <$> arbitrary
        , Node <$> go (n `div` 2) <*> go (n `div` 2)
        ]

instance Arbitrary a => Arbitrary (Rose a) where
  arbitrary = sized arbRose
    where
      arbRose 0 = Rose <$> arbitrary <*> pure []
      arbRose n = do
        k <- chooseInt (0, min 3 n)
        Rose <$> arbitrary <*> vectorOf k (arbRose (n `div` (k + 1)))

-- | Generate a Rose tree guaranteed to have >= 2 children
--   whose subtrees may be structurally equal.
genRoseWithDup :: Gen (Rose Int)
genRoseWithDup = do
  lbl <- arbitrary
  subtree <- sized arbRoseSmall
  let dup = subtree
  return $ Rose lbl [subtree, dup]
  where
    arbRoseSmall n = do
      k <- chooseInt (0, min 1 n)
      Rose <$> arbitrary <*> vectorOf k (arbRoseSmall (n `div` (k + 1)))

-- | Generate a BinTree guaranteed to have a Node with left and right
--   subtrees that may be structurally equal.
genBinWithDup :: Gen (BinTree Int)
genBinWithDup = do
  subtree <- sized go
  return $ Node subtree subtree
  where
    go 0 = Leaf <$> arbitrary
    go n = oneof
      [ Leaf <$> arbitrary
      , Node <$> go (n `div` 2) <*> go (n `div` 2)
      ]

-- | Generate a path of child selections that exists in the supplied Rose tree
--   (a leaf yields the empty path, valid at the root).
genPathIn :: Rose Int -> Gen [Int]
genPathIn (Rose _ kids)
  | null kids = pure []
  | otherwise = do
      k <- chooseInt (0, length kids - 1)
      rest <- genPathIn (kids !! k)
      pure (k : rest)

-- | Generate a path of child selections that exists in the supplied binary
--   tree (a leaf yields the empty path, valid at the root).
genBinPathIn :: BinTree Int -> Gen [BinChild]
genBinPathIn (Leaf _) = pure []
genBinPathIn (Node l r) = do
  k <- chooseInt (0, 1)
  if k == 0
    then (GoLeft :) <$> genBinPathIn l
    else (GoRight :) <$> genBinPathIn r

-- | Generate a path that cannot be taken in the supplied Rose tree: some
--   (possibly empty) valid prefix, then one child selection that is out of
--   range (negative or @>= length kids@). The failing 0-based index is the
--   number of valid steps.
genOffTreePath :: Rose Int -> Gen [Int]
genOffTreePath = go []
  where
    go acc (Rose _ kids) = do
      extend <- if null kids then pure False else arbitrary
      if extend
        then do
          k <- chooseInt (0, length kids - 1)
          go (k : acc) (kids !! k)
        else do
          negative <- arbitrary
          bad <- if negative
                   then chooseInt (-1 - length kids, -1)
                   else chooseInt (length kids, length kids + 1)
          pure (reverse (bad : acc))

--------------------------------------------------------------------
-- Multi-focus merge — two-focus residuals (ROADMAP M-1)
--   Design note: docs/research/M-1-multi-focus.md.  Law-ids:
--   L-MF-SPLIT / L-MF-MERGE / L-MF-EDIT / L-MF-REPLUG
--   (docs/foundation.md §3).  Test-side only (§0.3): nothing here is
--   exported from focal-core.
--------------------------------------------------------------------

-- | Reports for 'mergeTwo', both through the return channel (never a
--   silent resolution — the same discipline as Focal.Delta's reports):
--
--   * 'MergeConflict' — the two positions were equal, so the pair is
--     not a two-focus decomposition.
--   * 'ResidualMismatch' — the two residuals are not splits of one
--     common source: their lengths or shared segments disagree, so no
--     single list plugs both holes.  Distinct from 'MergeConflict',
--     which is about position equality, not geometry.
--
--   Both carry the two positions as passed.
data MergeError
  = MergeConflict    !Int !Int
  | ResidualMismatch !Int !Int
  deriving (Eq, Show)

-- | Canonical two-focus residual for a list: the interval decomposition
--   @xs0 ++ [x_p] ++ xs1 ++ [x_q] ++ xs2@ with sorted positions @p < q@.
--   @mcSegs@ are the three segments; @mcPos@ the sorted positions;
--   @mcVals@ the two focus values in sorted order.
data MergedCtx a = MergedCtx
  { mcSegs :: !([a], [a], [a])
  , mcPos  :: !(Int, Int)
  , mcVals :: !(a, a)
  } deriving (Eq, Show)

-- | Merge two single-focus residuals @(position, ListCtx)@ into the
--   canonical two-focus residual, building 'MergedCtx' from the two
--   residuals themselves — no source re-split (a 'ListCtx' @(l, r)@
--   at position @k@ is the one-hole context @l ++ [_] ++ r@ with
--   @length l == k@, so its length @length l + length r + 1@ is
--   determined but the hole's VALUE is not; the source itself cannot
--   be recovered, and the residuals carry all the geometry).
--
--   For @i < j@ residuals of one source @xs@ satisfy @l_i = take i xs@,
--   @l_j = take j xs@, @r_i = drop (i+1) xs@, @r_j = drop (j+1) xs@, so
--   the deeper residual's prefix extends the shallower one's and its
--   suffix is a suffix of the shallower one's.  'mergeTwo' sorts the
--   positions, derives the distance @d = |j - i|@ from the prefix
--   lengths, and reads the merged segments off the overlap:
--   @xs0 = take p l_q@, @xs1 = take (d-1) (drop (p+1) r_p)@,
--   @xs2 = drop d r_p@
--
--   Reports through the return channel: equal positions are
--   'MergeConflict'; residuals that are not splits of one common
--   source — detected by the overlap checks (@l_p@ a prefix of
--   @l_q@, @r_q@ a suffix of @r_p@, the middle segment seen by both
--   residuals agreeing, and the implied hole distance @d@ in bounds)
--   — are 'ResidualMismatch'.
mergeTwo :: Eq a => (Int, ListCtx a) -> (Int, ListCtx a)
         -> Either MergeError (MergedCtx a)
mergeTwo (i, ci) (j, cj)
  | i == j    = Left (MergeConflict i j)
  | otherwise =
      let (l_i, r_i) = ci
          (l_j, r_j) = cj
          d0 = length l_j - length l_i
          d  = if i < j then d0 else negate d0
          (p, q) = if i < j then (i, j) else (j, i)
          (l_p, r_p, l_q, r_q)
            | i < j     = (l_i, r_i, l_j, r_j)
            | otherwise = (l_j, r_j, l_i, r_i)
          n = length l_p + length r_p + 1
          -- with p the lower position: r_p = drop (p+1) xs, so the
          -- hole at q is element (q-p-1) of r_p, the hole at p is
          -- element p of l_q, and the middle segment is
          -- take (q-p-1) r_p
          -- d = q - p lies in (0, n) once the length checks below hold
          checks = length l_i + length r_i /= length l_j + length r_j
                || length l_p /= p || length r_p /= n - p - 1
                || length l_q /= q || length r_q /= n - q - 1
                || not (isPrefixOf l_p l_q)
                || not (isSuffixOf r_q r_p)
                || drop (p + 1) l_q /= take (d - 1) r_p
      in if checks
           then Left (ResidualMismatch i j)
           else case elemAt p l_q of
                  Nothing -> Left (ResidualMismatch i j)
                  Just xp -> case elemAt (q - p - 1) r_p of
                    Nothing -> Left (ResidualMismatch i j)
                    Just xq -> Right
                      (MergedCtx (take p l_q, take (d - 1) r_p, drop d r_p)
                                 (p, q) (xp, xq))

-- | One plug for the merged residual: rebuild the whole from both
--   replacement focuses.
plugMerged :: MergedCtx a -> (a, a) -> [a]
plugMerged m (bp, bq) =
  let (xs0, xs1, xs2) = mcSegs m
  in xs0 ++ [bp] ++ xs1 ++ [bq] ++ xs2

-- | Total element lookup without a partial '!!': returns the element
--   at an in-bounds index, 'Nothing' otherwise.  Used so no partial
--   function appears on the merge path.
elemAt :: Int -> [a] -> Maybe a
elemAt k xs = case drop k xs of
  (y : _) | k >= 0 -> Just y
  _                -> Nothing

-- | Apply one edit at one position — the single-focus update used to
--   state 'L-MF-EDIT' against.  Total: an out-of-bounds index is a
--   no-op (the merge properties only call it in bounds).
editAt :: Int -> (a -> a) -> [a] -> [a]
editAt i f xs =
  case elemAt i xs of
    Nothing -> xs
    Just x  -> take i xs ++ [f x] ++ drop (i + 1) xs

-- | The two-focus update: one edit per focus slot, applied in a single
--   pass over the merged residual — edits are paired with the sorted
--   positions @mcPos m@, not with the original argument order.
mergeEdit :: MergedCtx a -> (a -> a, a -> a) -> [a]
mergeEdit m (fp, fq) =
  let (bp, bq) = (fp (fst (mcVals m)), fq (snd (mcVals m)))
  in plugMerged m (bp, bq)

-- | Two distinct in-bounds positions for a list of length >= 2.
genTwoPos :: [a] -> Gen (Int, Int)
genTwoPos xs = do
  n <- chooseInt (0, length xs - 1)
  k <- chooseInt (1, length xs - 1)
  pure (n, (n + k) `mod` length xs)

--------------------------------------------------------------------
-- L-MF-SPLIT — two-focus GP + canonical order
--------------------------------------------------------------------

prop_mf_split_gp :: [Int] -> Property
prop_mf_split_gp xs =
  length xs >= 2 ==>
    forAll (genTwoPos xs) $ \(i, j) ->
      case (elementAt i xs, elementAt j xs) of
        (Just f1, Just f2) ->
          let (x1, c1) = splitF f1 xs
              (x2, c2) = splitF f2 xs
          in case mergeTwo (i, c1) (j, c2) of
               Left _ -> property False
               Right m ->
                 let (xp, xq)    = mcVals m
                     (p, q)      = mcPos m
                     (l, mid, r) = mcSegs m
                     -- the original pair ordered by sorted position:
                     -- plugMerged's slots are (p, q), not (i, j)
                     slotVals    = if p == i then (x1, x2) else (x2, x1)
                 in property $ conjoin
                      [ plugMerged m (xp, xq) === xs
                      , property (p < q)
                      , property ((p == i && q == j) || (p == j && q == i))
                      , l ++ [xp] ++ mid ++ [xq] ++ r === xs
                      , property ((x1 == xp && x2 == xq) || (x1 == xq && x2 == xp))
                      -- the merged residual must agree with the two
                      -- single residuals: plugging the single-focus
                      -- values through either side rebuilds xs, and
                      -- plugging the ORIGINAL pair (not just mcVals)
                      -- through the merged residual does too
                      , plugF f1 c1 x1 === xs
                      , plugF f2 c2 x2 === xs
                      , plugMerged m slotVals === xs
                      ]
        _ -> property True

--------------------------------------------------------------------
-- L-MF-MERGE — conflict + consistency channel
--------------------------------------------------------------------

prop_mf_merge_disjoint :: [Int] -> Property
prop_mf_merge_disjoint xs =
  length xs >= 2 ==>
    forAll (genTwoPos xs) $ \(i, j) ->
      case (elementAt i xs, elementAt j xs) of
        (Just f1, Just f2) ->
          let (_, c1) = splitF f1 xs
              (_, c2) = splitF f2 xs
          in case mergeTwo (i, c1) (j, c2) of
               Left _ -> property False
               Right m -> property $ case mcPos m of
                 (p, q) -> p < q
        _ -> property True

prop_mf_merge_conflict :: [Int] -> Property
prop_mf_merge_conflict xs =
  not (null xs) ==>
    forAll (chooseInt (0, length xs - 1)) $ \i ->
      case elementAt i xs of
        Nothing -> property False
        Just f ->
          let (_, c) = splitF f xs
          in case mergeTwo (i, c) (i, c) of
               Left (MergeConflict i1 i2) ->
                 property $ i1 == i && i2 == i
               Left (ResidualMismatch _ _) -> property False
               Right _ -> property False

-- | Residuals that are not splits of one common source must be
--   reported, not silently merged.  Two deterministic counterexamples
--   (different-length sources; shared segments that disagree) plus a
--   generated mismatched pair: a genuine residual paired with one
--   whose left segment has the wrong length for its claimed position.
--   The third deterministic case is the middle-segment counterexample:
--   prefix/suffix/length checks all pass, yet the middle segment as
--   seen from the deeper residual (@[5]@) disagrees with the one seen
--   from the shallower (@[7]@), so no common source exists.
prop_mf_merge_residual :: [Int] -> Property
prop_mf_merge_residual xs =
  conjoin
    [ case mergeTwo (0, ([] :: [Int], [9, 8, 7])) (1, ([0], [2, 3])) of
        Left (ResidualMismatch _ _) -> property True
        _ -> property False
    , case mergeTwo (0, ([] :: [Int], [1, 2])) (2, ([0, 1, 2, 3, 4], [])) of
        Left (ResidualMismatch _ _) -> property True
        _ -> property False
    , case mergeTwo (0, ([] :: [Int], [9, 5])) (2, ([0, 7], [])) of
        Left (ResidualMismatch 0 2) -> property True
        _ -> property False
    , length xs >= 4 ==>
        forAll (chooseInt (0, length xs - 2)) $ \i ->
          case (elementAt i xs, elementAt (i + 1) xs) of
            (Just f1, Just _) ->
              let (_, c1) = splitF f1 xs
                  -- cBad's left segment has length i, so it implies a
                  -- hole at position i — not the claimed i + 1 —
                  -- regardless of the element values in xs
                  cBad = (replicate i (0 :: Int), drop (i + 1) xs)
              in case mergeTwo (i, c1) (i + 1, cBad) of
                   Left (ResidualMismatch _ _) -> property True
                   _ -> property False
            _ -> property True
    ]

--------------------------------------------------------------------
-- L-MF-EDIT — commutation for independent edits
--------------------------------------------------------------------

prop_mf_edit_commute :: [Int] -> Property
prop_mf_edit_commute xs =
  length xs >= 2 ==>
    forAll (genTwoPos xs) $ \(i, j) ->
      case (elementAt i xs, elementAt j xs) of
        (Just f1, Just f2) ->
          let (_, c1) = splitF f1 xs
              (_, c2) = splitF f2 xs
          in forAll arbitrary $ \f ->
               forAll arbitrary $ \g ->
                 let fi = applyFun f :: Int -> Int
                     gj = applyFun g :: Int -> Int
                     -- mergeEdit takes edits in sorted-position order;
                     -- each edit stays attached to its own position
                     editsFor (p, _) = if p == i then (fi, gj) else (gj, fi)
                 in case (mergeTwo (i, c1) (j, c2),
                           mergeTwo (j, c2) (i, c1)) of
                      (Right mIJ, Right mJI) ->
                        let eIJ = editsFor (mcPos mIJ)
                            eJI = editsFor (mcPos mJI)
                            mergedIJ = mergeEdit mIJ eIJ
                            mergedJI = mergeEdit mJI eJI
                            -- both sequential orders of single-focus edits
                            seqEdit  = editAt i fi . editAt j gj $ xs
                            seqEdit' = editAt j gj . editAt i fi $ xs
                        in property $ conjoin
                             [ mergedIJ === mergedJI
                             , mergedIJ === seqEdit
                             , mergedIJ === seqEdit'
                             ]
                      _ -> property False
        _ -> property True

prop_mf_edit_at :: [Int] -> Property
prop_mf_edit_at xs =
  length xs >= 2 ==>
    forAll (genTwoPos xs) $ \(i, j) ->
      case (elementAt i xs, elementAt j xs) of
        (Just f1, Just f2) ->
          let (_, c1) = splitF f1 xs
              (_, c2) = splitF f2 xs
          in case mergeTwo (i, c1) (j, c2) of
               Left _ -> property False
               Right m ->
                 let (p, q) = mcPos m
                     -- each edit belongs to its own position: the edit at
                     -- position k is (+1) when k == i and (*2) when k == j
                     eFor k = if k == i then (+ 1) else (* 2)
                     merged = mergeEdit m (eFor p, eFor q)
                     seqEdit = editAt i (eFor i) . editAt j (eFor j) $ xs
                 in property $ merged === seqEdit
        _ -> property True

--------------------------------------------------------------------
-- L-MF-REPLUG — two-focus PP analogue
--------------------------------------------------------------------

prop_mf_replug :: [Int] -> Property
prop_mf_replug xs =
  length xs >= 2 ==>
    forAll (genTwoPos xs) $ \(i, j) ->
      forAll arbitrary $ \b1 ->
        forAll arbitrary $ \b2 ->
        -- an independently generated second replacement pair (PP's ∀b₂)
        forAll arbitrary $ \(c3, c4) ->
          case (elementAt i xs, elementAt j xs) of
            (Just f1, Just f2) ->
              let (_, c1) = splitF f1 xs
                  (_, c2) = splitF f2 xs
              in case mergeTwo (i, c1) (j, c2) of
                   Left _ -> property False
                   Right m ->
                     let (p, q) = mcPos m
                         -- plug genuinely NEW values at the two focus
                         -- slots (ordered by sorted position), then
                         -- re-merge the plugged list at the same
                         -- positions and plug the SAME new values again
                         (bp, bq) = if p == i then (b1, b2) else (b2, b1)
                         plugged  = plugMerged m (bp, bq)
                     in case (elementAt p plugged, elementAt q plugged) of
                          (Just g1, Just g2) ->
                            let (_, d1) = splitF g1 plugged
                                (_, d2) = splitF g2 plugged
                            in case mergeTwo (p, d1) (q, d2) of
                                 Left _ -> property False
                                 Right m' ->
                                   property $ conjoin
                                     [ mcVals m' === (bp, bq)
                                     , plugMerged m' (bp, bq) === plugged
                                     , plugMerged m' (c3 :: Int, c4) ===
                                         plugMerged m (c3, c4)
                                     ]
                          _ -> property False
            _ -> property True

--------------------------------------------------------------------
-- DAG occurrence→vertex quotient — the XE boundary (ROADMAP M-2)
--   Design note + impossibility: docs/research/M-2-dag-quotient.md.
--   Law-ids: L-XE-OCC / L-XE-VERTEX / L-XE-DIAG (docs/foundation.md §3).
--   Test-side only (§0.2/§0.8): BinTree value trees model sharing by
--   structural equality — two occurrence paths reach the same vertex
--   iff their subtrees are equal.  'occSplit'/'occPlug' wrap the
--   shipped 'focusAt' instance; 'plugAll' is the vertex-global plug
--   (every occurrence path) that no single residual can express;
--   'diagFocus' is the separate diagonal Focusing lawful on the
--   sharing-preserving domain D (trees @Node u u@), not a quotient
--   of occurrence residuals.
--------------------------------------------------------------------

-- | Split at an occurrence path through the shipped dynamic focus.
--   'Nothing' when the path is absent (generated paths are always valid).
occSplit :: [BinChild] -> BinTree Int -> Maybe (BinTree Int, [BinFrame Int])
occSplit p t = case focusAt p t of
  Nothing -> Nothing
  Just f  -> Just (splitF f t)

-- | Plug a replacement through the residual of the occurrence at @p@ —
--   the single-occurrence rebuild of 'focusAt'.
occPlug :: [BinChild] -> BinTree Int -> BinTree Int -> BinTree Int
occPlug p b t = case occSplit p t of
  Nothing      -> t
  Just (_, c)  -> rebuild b c

-- | All occurrence paths whose subtree equals @target@.  A match is not
--   descended into: a proper subterm cannot equal its whole, so the
--   paths collected are exactly the occurrences of one vertex, and they
--   are pairwise incomparable (no path is a prefix of another).
occPathsTo :: BinTree Int -> BinTree Int -> [[BinChild]]
occPathsTo target t = go [] [] t
  where
    go acc p sub
      | sub == target = acc ++ [p]
      | otherwise     = case sub of
          Node l r -> go (go acc (p ++ [GoLeft]) l) (p ++ [GoRight]) r
          _        -> acc

-- | The vertex-global plug: rebuild with @b@ at *every* occurrence of
--   the vertex @u@ — the putback a vertex-indexed residual would need.
--   Sequential single-occurrence plugs; paths stay valid because each
--   plug preserves the tree's shape and never touches the subtrees the
--   remaining paths address.
plugAll :: BinTree Int -> BinTree Int -> BinTree Int -> BinTree Int
plugAll u b t = foldl (\t' p -> occPlug p b t') t (occPathsTo u t)

-- | A fresh replacement for vertex @u@: a leaf whose label differs from
--   every label @u@ can expose — @u@'s root label + 1 for leaves, @1@
--   for nodes (a leaf never equals a node).
freshFor :: BinTree Int -> BinTree Int
freshFor (Leaf x)  = Leaf (x + 1)
freshFor (Node _ _) = Leaf 1

-- | L-XE-OCC: on @Node u u@ the two occurrence paths of the shared
--   vertex split to the same focus @u@ with *different* residuals —
--   occurrence focus is lawful and the residuals are not identified.
prop_xe_occ_split :: Property
prop_xe_occ_split = forAll genBinWithDup $ \t ->
  case (occSplit [GoLeft] t, occSplit [GoRight] t) of
    (Just (a1, c1), Just (a2, c2)) ->
      property $ a1 == a2 && c1 /= c2
    _ -> counterexample (show t) False

-- | L-XE-OCC: GP through either occurrence residual — plugging the
--   original focus back rebuilds the source through both paths.
prop_xe_occ_gp :: Property
prop_xe_occ_gp = forAll genBinWithDup $ \t ->
  case (occSplit [GoLeft] t, occSplit [GoRight] t) of
    (Just (a1, c1), Just (a2, c2)) ->
      property $ rebuild a1 c1 == t && rebuild a2 c2 == t
    _ -> counterexample (show t) False

-- | L-XE-VERTEX (the impossibility, witnessed): for a fresh @b@, the
--   plug through @p1@, the plug through @p2@, and the vertex-global
--   plug are pairwise distinct — no single residual's putback equals
--   both occurrence putbacks, so no vertex residual is putback-
--   equivalent to an occurrence residual.
prop_xe_vertex_diverges :: Property
prop_xe_vertex_diverges = forAll genBinWithDup $ \t ->
  case occSplit [GoLeft] t of
    Nothing -> counterexample (show t) False
    Just (u, _) ->
      let b  = freshFor u
          p1 = occPlug [GoLeft]  b t
          p2 = occPlug [GoRight] b t
          pv = plugAll u b t
      in property $ p1 /= p2 && p1 /= pv && p2 /= pv

-- | All occurrence paths whose subtree equals @target@, restricted to
--   proper descendants of the root: the root itself is never recorded
--   as an occurrence of a child vertex ('occPathsTo' does record the
--   empty path when the whole tree equals @target@, which a
--   child-occurrence residual must not carry).  On @Node u u@ the
--   result is exactly @[GoLeft]@ and @[GoRight]@ — a proper subterm
--   cannot equal its whole, so @u@ cannot occur inside itself and the
--   two paths are incomparable.
diagPaths :: BinTree Int -> BinTree Int -> [[BinChild]]
diagPaths target t = filter (not . null) (occPathsTo target t)

-- | Plug @b@ through a residual that is a set of occurrence paths:
--   one single-occurrence plug per path, applied left to right.  Paths
--   stay valid because each plug preserves the tree's shape and never
--   touches the subtrees the remaining paths address; incomparable
--   paths make the order irrelevant.
plugPaths :: [[BinChild]] -> BinTree Int -> BinTree Int -> BinTree Int
plugPaths paths b t = foldl (\t' p -> occPlug p b t') t paths

-- | The diagonal focus — a DIFFERENT 'Focusing' from occurrence focus,
--   lawful on the sharing-preserving domain @D = { Node u u }@ (all
--   occurrences of the shared vertex equal, and nothing else in the
--   tree).  'splitF' returns the shared focus @u@ and the residual
--   @(source, path set)@: the occurrence paths of @u@, i.e. the
--   vertex-global read.  'plugF' writes the replacement at *every*
--   path of the stored set — the putback a vertex-indexed residual
--   would need, which no occurrence residual provides (its putback
--   writes at exactly one path).  Off @D@ the split is degenerate
--   (focus = the whole tree, empty path set, plug = the identity on
--   the stored source), so GP holds everywhere and PG/PP are claimed
--   on @D@ only.  The residual is not putback-equivalent to any
--   occurrence residual — 'prop_xe_diag_notputback' — so this focus
--   is not obtained as a quotient of occurrence residuals
--   (docs/research/M-2-dag-quotient.md §3).
diagFocus :: Focusing (BinTree Int, [[BinChild]]) (BinTree Int) (BinTree Int) (BinTree Int) (BinTree Int)
diagFocus = Focusing
  { splitF = \t -> case t of
      Node u v | u == v -> (u, (t, diagPaths u t))
      _                 -> (t, (t, []))
  , plugF  = \(src, paths) b -> plugPaths paths b src
  }

-- | L-XE-DIAG: the diagonal residual is not putback-equivalent to
--   either occurrence residual.  For a fresh @b@ (never equal to @u@),
--   the diagonal plug writes @b@ at *both* occurrence paths while each
--   occurrence plug writes @b@ at exactly one — @Node b b@ vs
--   @Node b u@ / @Node u b@.  (This is the divergence half of
--   'prop_xe_vertex_diverges' read through 'diagFocus' rather than
--   'plugAll': the diagonal plug uses the stored path set, not a
--   recomputed one.)
prop_xe_diag_notputback :: Property
prop_xe_diag_notputback = forAll genBinWithDup $ \t ->
  case (occSplit [GoLeft] t, occSplit [GoRight] t) of
    (Just (u, _), Just _) ->
      let b  = freshFor u
          (_, c) = splitF diagFocus t
          pd = plugF diagFocus c b
      in property $ pd /= occPlug [GoLeft] b t && pd /= occPlug [GoRight] b t
    _ -> counterexample (show t) False

-- | L-XE-DIAG: GP on @D@ — plugging the split focus back through the
--   diagonal residual rebuilds the source.
prop_xe_diag_gp :: Property
prop_xe_diag_gp = forAll genBinWithDup $ \t ->
  let (a, c) = splitF diagFocus t
  in plugF diagFocus c a === t

-- | L-XE-DIAG: PG on @D@ — after the diagonal plug every occurrence
--   holds @b@, so re-splitting reads @b@ as the focus (the residual
--   premise holds: @c@ comes from the split).  @b@ is generated
--   independently of the tree.
prop_xe_diag_pg :: Property
prop_xe_diag_pg = forAll genBinWithDup $ \t ->
  forAll arbitrary $ \b ->
    let (_, c) = splitF diagFocus t
        t1 = plugF diagFocus c b
    in case t1 of
         Node _ _ ->
           let (a', _) = splitF diagFocus t1
           in a' === b
         _ -> counterexample (show t1) False

-- | L-XE-DIAG: PP on @D@ — the re-derived residual plugs identically.
--   On @D@ the re-split of @Node b b@ yields the same path set
--   @[GoLeft]@/@[GoRight]@, so both plugs write @b2@ at both
--   occurrences.
prop_xe_diag_pp :: Property
prop_xe_diag_pp = forAll genBinWithDup $ \t ->
  forAll arbitrary $ \b1 ->
    forAll arbitrary $ \b2 ->
      let (_, c)  = splitF diagFocus t
          t1      = plugF diagFocus c b1
          (_, c') = splitF diagFocus t1
      in plugF diagFocus c' b2 === plugF diagFocus c b2

--------------------------------------------------------------------
-- Heterogeneous dissection — type-changing residuals (ROADMAP M-3)
--   Design note: docs/research/M-3-dissection.md.  Law-ids:
--   L-DIS-HOLE / L-DIS-SHIFT / L-DIS-WALK (docs/foundation.md §3).
--   Test-side only (§0.2/§0.8): 'dissectF' upgrades the homogeneous
--   'ListCtx' residual @([a],[a])@ to the asymmetric dissection
--   residual @([b],[a])@ — the elements left of the hole already
--   transformed ("clowns"), the elements right still raw ("jokers").
--   The boundary step is a state transition, not a lawful focus
--   (L-DIS-SHIFT); the walk is reconstructed by repeated split/plug
--   through 'dissectF' (L-DIS-WALK).
--------------------------------------------------------------------

-- | The dissection residual: the transformed prefix @([b])@ — clowns —
--   and the untransformed suffix @([a])@ — jokers — with the hole at
--   the boundary.  The heterogeneous upgrade of @ListCtx a = ([a],[a])@.
type DissectCtx b a = ([b], [a])

-- | The type-changing hole focus on a dissection state
--   @([b], a, [a])@ — clown prefix, hole, joker suffix.  The residual
--   is exactly 'DissectCtx': the hole itself is the focus, so plugging
--   a @b@ changes the hole's type and @t ≁ s@ whenever @a ≠ b@.  The
--   A-LENS clauses are therefore statable only on the coherent
--   diagonal @a ~ b@ — the type-changing fragment of
--   docs/foundation.md §3 — where all three hold.
dissectF :: Focusing (DissectCtx b a) ([b], a, [a]) ([b], b, [a]) a b
dissectF = Focusing
  { splitF = \(bs, x, as) -> (x, (bs, as))
  , plugF  = \(bs, as) y -> (bs, y, as)
  }

-- | Advance the dissection one joker to the right: the transformed
--   hole joins the clown prefix and the next joker becomes the hole.
--   NOT a 'Focusing' — L-DIS-SHIFT: off the diagonal @a ≠ b@ no total
--   'splitF' over residual @([b],[a])@ exists (parametricity: the
--   state @([], bh, [])@ offers only a @b@ and empty lists, no @a@),
--   and on the diagonal @a ~ b@ GP fails for every state with
--   non-empty jokers — the plug advances the boundary, so
--   @plugF f c a ≠ s@ ('prop_dis_shift_gp_all'); a lawful focus's
--   plug can only reinsert in place.  Total: 'Nothing' when no joker
--   remains.
shiftRight :: ([b], b, [a]) -> Maybe ([b], a, [a])
shiftRight (bs, bh, a' : as) = Just (bs ++ [bh], a', as)
shiftRight _                  = Nothing

-- | One walk step: transform the hole through 'dissectF' ('overF' is
--   split + plug), then shift the boundary right.
stepOnce :: (a -> b) -> ([b], a, [a]) -> Maybe ([b], a, [a])
stepOnce f st = shiftRight (overF dissectF f st)

-- | Left-to-right traversal reconstructed by repeated split/plug:
--   each joker is transformed exactly once — every step is an
--   'overF dissectF f' round-trip plus the boundary shift.  The final
--   state @(bs, h, [])@ has no successor; its hole is transformed by
--   the same 'overF' and appended.  L-DIS-WALK: equals 'map'.
walkDissect :: (a -> b) -> [a] -> [b]
walkDissect _ [] = []
walkDissect f (x : xs) = plugLast (go [] x xs)
  where
    go bs h []     = (bs, h, [])
    go bs h (y:ys) = case stepOnce f (bs, h, y : ys) of
                       Just (bs', h', ys') -> go bs' h' ys'
                       Nothing             -> go (bs ++ [f h]) y ys
    --   The jokers component is always @[]@ here by construction.
    --   (Plain comment: a local binding cannot carry a Haddock.)
    plugLast (bs, h, _) = bs ++ [f h]

-- | Candidate step focus on the diagonal @a = b = Int@: split exposes
--   the next joker and residualises @(clowns ++ [hole], rest)@, plug
--   reinserts at the hole.  This is exactly the boundary advance — and
--   it violates GP: @plugF (splitF s) (focus) ≠ s@, because the old
--   hole moved into the prefix and the joker became the hole.
stepCand :: Focusing (DissectCtx Int Int) ([Int], Int, [Int]) ([Int], Int, [Int]) Int Int
stepCand = Focusing
  { splitF = \(bs, x, as) -> case as of
      (a' : as') -> (a', (bs ++ [x], as'))
      []         -> (x, (bs, []))
  , plugF  = \(pre, suf) h -> (pre, h, suf)
  }

--------------------------------------------------------------------
-- L-DIS-HOLE — clause forms on the coherent diagonal (a ~ b)
--------------------------------------------------------------------

prop_dis_hole_gp :: [Int] -> Int -> [Int] -> Property
prop_dis_hole_gp bs x as =
  let f :: Focusing (DissectCtx Int Int) ([Int], Int, [Int]) ([Int], Int, [Int]) Int Int
      f = dissectF
      st = (bs, x, as)
      (a0, c) = splitF f st
  in plugF f c a0 === st

prop_dis_hole_pg :: [Int] -> Int -> [Int] -> Int -> Property
prop_dis_hole_pg bs x as b =
  let f :: Focusing (DissectCtx Int Int) ([Int], Int, [Int]) ([Int], Int, [Int]) Int Int
      f = dissectF
      (_, c) = splitF f (bs, x, as)
      t1 = plugF f c b
      (a1, _) = splitF f t1
  in a1 === b

prop_dis_hole_pp :: [Int] -> Int -> [Int] -> Int -> Int -> Property
prop_dis_hole_pp bs x as b1 b2 =
  let f :: Focusing (DissectCtx Int Int) ([Int], Int, [Int]) ([Int], Int, [Int]) Int Int
      f = dissectF
      (_, c) = splitF f (bs, x, as)
      t1 = plugF f c b1
      (_, c') = splitF f t1
  in plugF f c' b2 === plugF f c b2

-- | The type-changing fragment at @a ≠ b@: no round-trip is statable
--   (@t ≁ s@), so only the decomposition and rebuild equations are
--   pinned — the asymmetric residual @([String],[Int])@ with a hole
--   changing @Int → String@.
prop_dis_typechange :: Property
prop_dis_typechange = conjoin
  [ splitF f (["a"], 3, [4, 5])
      === (3, (["a"], [4, 5]))
  , plugF f (["a"], [4, 5]) "z"
      === (["a"], "z", [4, 5])
  ]
  where
    f = dissectF :: Focusing (DissectCtx String Int) ([String], Int, [Int]) ([String], String, [Int]) Int String

--------------------------------------------------------------------
-- L-DIS-SHIFT — the boundary step is not a lawful focus
--------------------------------------------------------------------

-- | The natural step candidate fails GP concretely: on
--   @([1],5,[6,7])@ its split yields focus @6@ with residual
--   @([1,5],[7])@ and its plug rebuilds @([1,5],6,[7])@ — the
--   advanced state, not the source.  A lawful focus must satisfy
--   @plugF f c a == s@; advancing the boundary is exactly what GP
--   forbids, so the walk's step lives outside A-LENS as a state
--   transition ('shiftRight'), driven around 'dissectF'.
prop_dis_shift_gp :: Property
prop_dis_shift_gp =
  let st = ([1], 5, [6, 7]) :: ([Int], Int, [Int])
      (a0, c) = splitF stepCand st
      rebuilt = plugF stepCand c a0
  in counterexample (show (a0, c, rebuilt))
       (rebuilt /= st && a0 == (6 :: Int) && c == ([1, 5], [7]))

-- | The GP failure is universal on the diagonal: for every state
--   @([b], x, y0 : rest)@ with non-empty jokers, 'stepCand' splits to
--   the joker head @y0@ with residual @([b] ++ [x], rest)@ and plugs
--   back to the advanced state @([b] ++ [x], y0, rest)@ — never the
--   source, since the clown prefix grew by one and the hole changed.
prop_dis_shift_gp_all :: [Int] -> Int -> Int -> [Int] -> Property
prop_dis_shift_gp_all bs x y0 rest =
  let st = (bs, x, y0 : rest) :: ([Int], Int, [Int])
      (a0, c) = splitF stepCand st
  in counterexample (show (a0, c, plugF stepCand c a0))
       (plugF stepCand c a0 /= st)

--------------------------------------------------------------------
-- L-DIS-WALK — traversal reconstructed by repeated split/plug
--------------------------------------------------------------------

-- | One step transforms the hole and moves the boundary right: the
--   clown prefix grows by exactly @f h@ and the next joker becomes
--   the hole.  @y0 : rest@ keeps the jokers nonempty by construction.
prop_dis_step :: [Int] -> Int -> Int -> [Int] -> Property
prop_dis_step bs h y0 rest =
  case stepOnce (* 2) (bs, h, y0 : rest) of
    Nothing -> counterexample "nonempty jokers must step" False
    Just (bs', h', ys') ->
      counterexample (show (bs', h', ys'))
        (bs' == bs ++ [2 * h] && h' == y0 && ys' == rest)

-- | The whole traversal equals 'map': once at the same element type
--   (generated function) and once across a type change
--   (@Int → String@, also a generated function — the quantified
--   values are the list and both functions).
prop_dis_walk :: [Int] -> Fun Int Int -> Fun Int String -> Property
prop_dis_walk xs fi fs =
  conjoin
    [ walkDissect (applyFun fi) xs === map (applyFun fi) xs
    , walkDissect (applyFun fs) xs === map (applyFun fs) xs
    ]
