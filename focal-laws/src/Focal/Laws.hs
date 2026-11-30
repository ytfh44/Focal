{-# LANGUAGE RankNTypes #-}

-- | Shared law combinators for the frozen law-id vocabulary
--   (@docs/foundation.md@ §3).
--
--   Each combinator is the check half of one law clause for one rung of
--   the focus hierarchy; the @*At@ forms take a split/plug pair directly
--   for rungs whose residual is not a 'Focusing' record (the typed
--   context stack, the parser forest). Consumers supply the generators
--   and the domain gates; a miss or a failure contributes @True@ on the
--   success-premise variants and @False@ on the total variants, exactly
--   as the premises in foundation §3 require.
--
--   The mono law has @s ~ t@ and @a ~ b@, so the combinators use single
--   type variables @u@ (source/target) and @x@ (focus/replacement).
module Focal.Laws
  ( -- * Total rung — 'Focusing'
    gpCheck
  , pgCheck
  , ppCheck
  , ovfCheck
    -- * Optional rung — 'FocusingO' and 'Maybe' splits
  , gpCheckO
  , pgCheckO
  , ppCheckO
  , ovfCheckO
  , gpAt
  , pgAt
  , ppAt
    -- * Failure channel — 'FocusingE'
  , gpCheckE
  , pgCheckE
  , pgCheckETotal
  , ppCheckE
  , ovfCheckE
    -- * Effectful rung — 'FocusingM'
  , gpCheckM
  , pgCheckM
  , pgCheckMFull
  ) where



import Focal.Core (Focusing(..), overF)
import Focal.Effectful (FocusingM(..))
import Focal.Optional (FocusingO(..), overO)
import Focal.Partial (FocusingE(..), overE)

--------------------------------------------------------------------
-- Total rung — 'Focusing'
--------------------------------------------------------------------

-- | L-GP: @splitF f s = (a, c)@ implies @plugF f c a = s@.
gpCheck :: (Eq u) => Focusing c u u x x -> u -> Bool
gpCheck f s =
  let (a, c) = splitF f s
  in plugF f c a == s

-- | L-PG (re-hit clause): for @c ∈ R(f)@, @splitF f (plugF f c b)@ has
--   focus @b@.
pgCheck :: (Eq x) => Focusing c u u x x -> u -> x -> Bool
pgCheck f s b =
  let c = snd (splitF f s)
  in fst (splitF f (plugF f c b)) == b

-- | L-PP: for @c ∈ R(f)@, re-splitting after a first plug yields a
--   residual @c'@ with @plugF f c' b2 = plugF f c b2@ for all @b2@.
ppCheck :: (Eq u) => Focusing c u u x y -> u -> y -> y -> Bool
ppCheck f s b1 b2 =
  let c  = snd (splitF f s)
      (_, c') = splitF f (plugF f c b1)
  in plugF f c' b2 == plugF f c b2

-- | L-OVF (derived): @overF f (g . h) = overF f g . overF f h@.
ovfCheck :: (Eq u) => Focusing c u u x x -> u -> (x -> x) -> (x -> x) -> Bool
ovfCheck f s g h =
  overF f (g . h) s == overF f g (overF f h s)

--------------------------------------------------------------------
-- Optional rung — 'FocusingO' and 'Maybe' splits
--------------------------------------------------------------------

-- | L-GP on the hit domain: a hit's plug rebuilds the source; a miss
--   contributes @True@ (there is no focus to plug back).
gpCheckO :: (Eq u) => FocusingO c u u x x -> u -> Bool
gpCheckO f s =
  case splitO f s of
    Just (a, c) -> plugO f c a == s
    Nothing     -> True

-- | L-PG on the hit domain, with the re-hit clause: a miss of the
--   re-split is a failure, not a pass.
pgCheckO :: (Eq x) => FocusingO c u u x x -> u -> x -> Bool
pgCheckO f s b =
  case splitO f s of
    Nothing     -> True
    Just (_, c) -> case splitO f (plugO f c b) of
      Just (a', _) -> a' == b
      Nothing      -> False

-- | L-PP on the hit domain, with the re-hit clause: a miss of the
--   re-split after a first plug is a failure, not a pass.
ppCheckO :: (Eq u) => FocusingO c u u x y -> u -> y -> y -> Bool
ppCheckO f s b1 b2 =
  case splitO f s of
    Nothing     -> True
    Just (_, c) -> case splitO f (plugO f c b1) of
      Nothing      -> False
      Just (_, c') -> plugO f c' b2 == plugO f c b2

-- | L-OVF on the hit domain: a miss contributes @True@ through
--   'overO's pass-through.
ovfCheckO :: (Eq u) => FocusingO c u u x x -> u -> (x -> x) -> (x -> x) -> Bool
ovfCheckO f s g h =
  overO f (g . h) s == overO f g (overO f h s)

-- | L-GP for a 'Maybe'-valued split/plug pair (typed contexts, parser
--   forests): a hit rebuilds the source, a miss contributes @True@.
gpAt :: (Eq u)
     => (u -> Maybe (x, c)) -> (c -> x -> u) -> u -> Bool
gpAt split plug s =
  case split s of
    Just (a, c) -> plug c a == s
    Nothing     -> True

-- | L-PG for a 'Maybe'-valued split/plug pair, with the re-hit clause.
pgAt :: (Eq x)
     => (u -> Maybe (x, c)) -> (c -> x -> u) -> u -> x -> Bool
pgAt split plug s b =
  case split s of
    Nothing     -> True
    Just (_, c) -> case split (plug c b) of
      Just (a', _) -> a' == b
      Nothing      -> False

-- | L-PP for a 'Maybe'-valued split/plug pair, with the re-hit clause:
--   a miss of the re-split after a first plug is a failure, not a pass.
ppAt :: (Eq u)
     => (u -> Maybe (x, c)) -> (c -> y -> u) -> u -> y -> y -> Bool
ppAt split plug s b1 b2 =
  case split s of
    Nothing     -> True
    Just (_, c) -> case split (plug c b1) of
      Nothing      -> False
      Just (_, c') -> plug c' b2 == plug c b2

--------------------------------------------------------------------
-- Failure channel — 'FocusingE'
--------------------------------------------------------------------

-- | L-GP on the success domain: a 'Left' at split contributes @True@.
gpCheckE :: (Eq e, Eq u) => FocusingE e c u u x x -> u -> Bool
gpCheckE f s =
  case splitE f s of
    Left _       -> True
    Right (a, c) -> plugE f c a == Right s

-- | L-PG on the success domain: any 'Left' on the way contributes
--   @True@ (the success premise is not met).
pgCheckE :: (Eq x) => FocusingE e c u u x x -> u -> x -> Bool
pgCheckE f s b =
  case splitE f s of
    Left _       -> True
    Right (_, c) -> case plugE f c b of
      Left _  -> True
      Right t -> case splitE f t of
        Right (a', _) -> a' == b
        Left _        -> False

-- | L-PG over the whole plug domain: every leg must succeed — a 'Left'
--   is a failure, not a vacuous pass. For instances whose split is
--   total on the generated domain (e.g. the 'toPartial' embedding).
pgCheckETotal :: (Eq x) => FocusingE e c u u x x -> u -> x -> Bool
pgCheckETotal f s b =
  case splitE f s of
    Left _       -> False
    Right (_, c) -> case plugE f c b of
      Left _  -> False
      Right t -> case splitE f t of
        Right (a', _) -> a' == b
        Left _        -> False

-- | L-PP on the success domain, with the re-hit clause: a 'Left' at the
--   re-split is a failure, not a pass.
ppCheckE :: (Eq e, Eq u) => FocusingE e c u u x y -> u -> y -> y -> Bool
ppCheckE f s b1 b2 =
  case splitE f s of
    Left _       -> True
    Right (_, c) -> case plugE f c b1 of
      Left _  -> True
      Right t -> case splitE f t of
        Left _        -> False
        Right (_, c') -> plugE f c' b2 == plugE f c b2

-- | L-OVF prefix form on the success domain: when the first 'overE'
--   succeeds, the composed update equals the two-step update.
ovfCheckE :: (Eq e, Eq u) => FocusingE e c u u x x -> u -> (x -> x) -> (x -> x) -> Bool
ovfCheckE f s g h =
  case overE f h s of
    Left _  -> True
    Right t -> overE f (g . h) s == overE f g t

--------------------------------------------------------------------
-- Effectful rung — 'FocusingM'
--------------------------------------------------------------------

-- | The effectful laws are Kleisli equations: the law is an equality of
--   monadic computations, so 'gpCheckM' compares the whole 'm u' result
--   (effects included) while 'pgCheckM' returns the 'm Bool' to be run and
--   'pgCheckMFull' takes the observation on @m@ — the consumer picks
--   how to observe the monad (for 'State' the suite runs both initial
--   states). The PG forms take the
--   residual @c@ — the 'splitM' residual — because the law is stated on
--   @c ∈ R(f)@.

-- | L-GP on the success domain:
--   @splitM p s >>= \(a,c) -> plugM p c a@ equals @pure s@. The mono
--   law has @a ~ b@, so both are the same type @x@.
gpCheckM :: (Monad m, Eq (m u))
         => FocusingM m c u u x x -> u -> Bool
gpCheckM p s =
  (splitM p s >>= \(a, c) -> plugM p c a) == pure s

-- | L-PG (Kleisli form): plug @b@ through residual @c@, re-split the
--   result with 'splitM', and compare the recovered focus with @b@.
--   Returns the 'm Bool' so the consumer decides how to observe the
--   monad.
pgCheckM :: (Monad m, Eq x)
         => FocusingM m c u u x x -> c -> x -> m Bool
pgCheckM p c b = do
  t <- plugM p c b
  (a', _) <- splitM p t
  pure (a' == b)

-- | L-PG comparison form (the continuation form of the law): the two
--   Kleisli computations
--   @plugM p c b >>= \t -> splitM p t >>= \(a', c') -> pure (t, (a', c'), a')@
--   and the same computation ending in @pure (t, (a', c'), b)@ are
--   equal as computations, observed with the caller's equality on
--   @m@ (plain '==' for 'Either'/'Writer'-like monads, a run over all
--   initial states for 'State'). Unlike 'pgCheckM' this compares
--   outside the monad, so it also pins the effects, the rebuild @t@,
--   and the re-split residual @c'@ across both runs.
pgCheckMFull :: Monad m
             => (m (u, (x, c), x) -> m (u, (x, c), x) -> Bool)
             -> FocusingM m c u u x x -> c -> x -> Bool
pgCheckMFull eqM p c b = eqM (obs (\a' -> a')) (obs (const b))
  where
    obs k = do
      t <- plugM p c b
      (a', c') <- splitM p t
      pure (t, (a', c'), k a')
