module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13440
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P021
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-13263) 1048576, degreeTerms% "11518 1;11519 -1;35144 -1;35350 -1;35379 -1;35586 -1;35729 -1;36288 -1;36321 -1;36596 -1;40371 -1;41646 -1;41696 -1;41843 -1;42343 -1;42570 -1;42625 -1;42796 -1;40403 -1;41647 -1;41697 -1;41844 -1;42344 -1;42571 -1;42626 -1;42797 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;43404 -1;43426 -1;43475 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11519 B13440.72;35144 B13440.134;35350 B13440.89;35379 B13440.113;35586 B13440.90;35729 B13440.125;36288 B13440.91;36321 B13440.114;36596 B13440.92;40371 B13440.132;41646 B13440.93;41696 B13440.115;41843 B13440.94;42343 B13440.126;42570 B13440.95;42625 B13440.116;42796 B13440.96;40403 B13440.135;41647 B13440.97;41697 B13440.117;41844 B13440.98;42344 B13440.127;42571 B13440.99;42626 B13440.118;42797 B13440.100;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 B13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-180163) 33554432, degreeTerms% "11525 1;11531 -1;19810 -1;20764 -1;21309 -1;21484 -1;29491 -1;30236 -1;34208 -1;34604 -1;29514 -1;30249 -1;34231 -1;34616 -1;37696 -1;37816 -1;40712 -1;40845 -1;35367 -1;35596 -1;36309 -1;36614 -1;41662 -1;41847 -1;42587 -1;42800 -1;41683 -1;41853 -1;42610 -1;42807 -1;43147 -1;43289 -1;43405 -1;43476 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11531 B13440.72;19810 B13440.73;20764 B13440.74;21309 B13440.75;21484 B13440.76;29491 B13440.77;30236 B13440.143;34208 B13440.79;34604 B13440.80;29514 B13440.81;30249 B13440.144;34231 B13440.83;34616 B13440.84;37696 B13440.85;37816 B13440.136;40712 B13440.87;40845 B13440.88;35367 B13440.89;35596 B13440.90;36309 B13440.91;36614 B13440.92;41662 B13440.93;41847 B13440.94;42587 B13440.95;42800 B13440.96;41683 B13440.97;41853 B13440.145;42610 B13440.99;42807 B13440.146;43147 B13440.101;43289 B13440.102;43405 B13440.103;43476 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-183769) 4194304, degreeTerms% "11525 1;11530 -1;19835 -1;20764 -1;21347 -1;21484 -1;29541 -1;30236 -1;34258 -1;34604 -1;29554 -1;30249 -1;34265 -1;34616 -1;37730 -1;37816 -1;40737 -1;40845 -1;35385 -1;35596 -1;36339 -1;36614 -1;41700 -1;41847 -1;42629 -1;42800 -1;41713 -1;41853 -1;42644 -1;42807 -1;43172 -1;43289 -1;43427 -1;43476 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11530 B13440.72;19835 B13440.105;20764 B13440.74;21347 B13440.106;21484 B13440.76;29541 B13440.107;30236 B13440.143;34258 B13440.108;34604 B13440.80;29554 B13440.109;30249 B13440.144;34265 B13440.110;34616 B13440.84;37730 B13440.111;37816 B13440.136;40737 B13440.112;40845 B13440.88;35385 B13440.113;35596 B13440.90;36339 B13440.114;36614 B13440.92;41700 B13440.115;41847 B13440.94;42629 B13440.116;42800 B13440.96;41713 B13440.117;41853 B13440.145;42644 B13440.118;42807 B13440.146;43172 B13440.119;43289 B13440.102;43427 B13440.120;43476 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1611205) 67108864, degreeTerms% "11525 1;11529 -1;20874 -1;21309 -1;21347 -1;21484 -1;33843 -1;34208 -1;34258 -1;34604 -1;33853 -1;34231 -1;34265 -1;34616 -1;40559 -1;40712 -1;40737 -1;40845 -1;35751 -1;36309 -1;36339 -1;36614 -1;42347 -1;42587 -1;42629 -1;42800 -1;42367 -1;42610 -1;42644 -1;42807 -1;43374 -1;43405 -1;43427 -1;43476 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11529 B13440.72;20874 B13440.121;21309 B13440.75;21347 B13440.106;21484 B13440.76;33843 B13440.122;34208 B13440.79;34258 B13440.108;34604 B13440.80;33853 B13440.123;34231 B13440.83;34265 B13440.110;34616 B13440.84;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;35751 B13440.125;36309 B13440.91;36339 B13440.114;36614 B13440.92;42347 B13440.126;42587 B13440.95;42629 B13440.116;42800 B13440.96;42367 B13440.127;42610 B13440.99;42644 B13440.118;42807 B13440.146;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5609) 33554432, degreeTerms% "11525 1;11528 -1;28919 -1;29491 -1;29541 -1;30236 -1;33843 -1;34208 -1;34258 -1;34604 -1;37495 -1;37696 -1;37730 -1;37816 -1;40559 -1;40712 -1;40737 -1;40845 -1;40373 -1;41662 -1;41700 -1;41847 -1;42347 -1;42587 -1;42629 -1;42800 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;43405 -1;43427 -1;43476 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11528 B13440.72;28919 B13440.130;29491 B13440.77;29541 B13440.107;30236 B13440.143;33843 B13440.122;34208 B13440.79;34258 B13440.108;34604 B13440.80;37495 B13440.131;37696 B13440.85;37730 B13440.111;37816 B13440.136;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;40373 B13440.132;41662 B13440.93;41700 B13440.115;41847 B13440.94;42347 B13440.126;42587 B13440.95;42629 B13440.116;42800 B13440.96;43076 B13440.133;43147 B13440.101;43172 B13440.119;43289 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1472479) 67108864, degreeTerms% "11525 1;11527 -1;28939 -1;29514 -1;29554 -1;30249 -1;33853 -1;34231 -1;34265 -1;34616 -1;37495 -1;37696 -1;37730 -1;37816 -1;40559 -1;40712 -1;40737 -1;40845 -1;40409 -1;41683 -1;41713 -1;41853 -1;42367 -1;42610 -1;42644 -1;42807 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;43405 -1;43427 -1;43476 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11527 B13440.72;28939 B13440.137;29514 B13440.81;29554 B13440.109;30249 B13440.144;33853 B13440.123;34231 B13440.83;34265 B13440.110;34616 B13440.84;37495 B13440.131;37696 B13440.85;37730 B13440.111;37816 B13440.136;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;40409 B13440.135;41683 B13440.97;41713 B13440.117;41853 B13440.145;42367 B13440.127;42610 B13440.99;42644 B13440.118;42807 B13440.146;43076 B13440.133;43147 B13440.101;43172 B13440.119;43289 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-102089) 4194304, degreeTerms% "11525 1;11526 -1;35152 -1;35367 -1;35385 -1;35596 -1;35751 -1;36309 -1;36339 -1;36614 -1;40373 -1;41662 -1;41700 -1;41847 -1;42347 -1;42587 -1;42629 -1;42800 -1;40409 -1;41683 -1;41713 -1;41853 -1;42367 -1;42610 -1;42644 -1;42807 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;43405 -1;43427 -1;43476 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11526 B13440.72;35152 B13440.134;35367 B13440.89;35385 B13440.113;35596 B13440.90;35751 B13440.125;36309 B13440.91;36339 B13440.114;36614 B13440.92;40373 B13440.132;41662 B13440.93;41700 B13440.115;41847 B13440.94;42347 B13440.126;42587 B13440.95;42629 B13440.116;42800 B13440.96;40409 B13440.135;41683 B13440.97;41713 B13440.117;41853 B13440.145;42367 B13440.127;42610 B13440.99;42644 B13440.118;42807 B13440.146;43076 B13440.133;43147 B13440.101;43172 B13440.119;43289 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (174611) 4194304, degreeTerms% "11532 1;11537 -1;19811 -1;20765 -1;21310 -1;21485 -1;29493 -2;30238 -2;34210 -2;34606 -2;37697 -1;37817 -1;40713 -1;40846 -1;35368 -1;35597 -1;36310 -1;36615 -1;41664 -2;41848 -2;42589 -2;42801 -2;43148 -1;43290 -1;43406 -1;43477 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11537 B13440.72;19811 B13440.73;20765 B13440.74;21310 B13440.75;21485 B13440.76;29493 B13440.77;30238 B13440.143;34210 B13440.79;34606 B13440.80;29493 B13440.81;30238 B13440.144;34210 B13440.83;34606 B13440.84;37697 B13440.85;37817 B13440.136;40713 B13440.87;40846 B13440.88;35368 B13440.89;35597 B13440.90;36310 B13440.91;36615 B13440.92;41664 B13440.93;41848 B13440.147;42589 B13440.95;42801 B13440.148;41664 B13440.97;41848 B13440.145;42589 B13440.99;42801 B13440.146;43148 B13440.101;43290 B13440.102;43406 B13440.103;43477 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (230843) 33554432, degreeTerms% "11532 1;11536 -1;19836 -1;20765 -1;21348 -1;21485 -1;29543 -2;30238 -2;34259 -2;34606 -2;37731 -1;37817 -1;40738 -1;40846 -1;35386 -1;35597 -1;36340 -1;36615 -1;41702 -2;41848 -2;42631 -2;42801 -2;43173 -1;43290 -1;43428 -1;43477 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11536 B13440.72;19836 B13440.105;20765 B13440.74;21348 B13440.106;21485 B13440.76;29543 B13440.107;30238 B13440.143;34259 B13440.108;34606 B13440.80;29543 B13440.109;30238 B13440.144;34259 B13440.110;34606 B13440.84;37731 B13440.111;37817 B13440.136;40738 B13440.112;40846 B13440.88;35386 B13440.113;35597 B13440.90;36340 B13440.114;36615 B13440.92;41702 B13440.115;41848 B13440.147;42631 B13440.116;42801 B13440.148;41702 B13440.117;41848 B13440.145;42631 B13440.118;42801 B13440.146;43173 B13440.119;43290 B13440.102;43428 B13440.120;43477 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1737) 67108864, degreeTerms% "11532 1;11535 -1;20875 -1;21310 -1;21348 -1;21485 -1;33844 -2;34210 -2;34259 -2;34606 -2;40560 -1;40713 -1;40738 -1;40846 -1;35752 -1;36310 -1;36340 -1;36615 -1;42349 -2;42589 -2;42631 -2;42801 -2;43375 -1;43406 -1;43428 -1;43477 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11535 B13440.72;20875 B13440.121;21310 B13440.75;21348 B13440.106;21485 B13440.76;33844 B13440.122;34210 B13440.79;34259 B13440.108;34606 B13440.80;33844 B13440.123;34210 B13440.83;34259 B13440.110;34606 B13440.84;40560 B13440.124;40713 B13440.87;40738 B13440.112;40846 B13440.88;35752 B13440.125;36310 B13440.91;36340 B13440.114;36615 B13440.92;42349 B13440.126;42589 B13440.95;42631 B13440.116;42801 B13440.148;42349 B13440.127;42589 B13440.99;42631 B13440.118;42801 B13440.146;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (189935) 67108864, degreeTerms% "11532 1;11534 -1;28921 -1;29493 -1;29543 -1;30238 -1;33844 -1;34210 -1;34259 -1;34606 -1;37496 -1;37697 -1;37731 -1;37817 -1;40560 -1;40713 -1;40738 -1;40846 -1;40382 -1;41664 -1;41702 -1;41848 -1;42349 -1;42589 -1;42631 -1;42801 -1;43077 -1;43148 -1;43173 -1;43290 -1;43375 -1;43406 -1;43428 -1;43477 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11534 B13440.129;28921 B13440.130;29493 B13440.77;29543 B13440.107;30238 B13440.143;33844 B13440.122;34210 B13440.79;34259 B13440.108;34606 B13440.80;37496 B13440.131;37697 B13440.85;37731 B13440.111;37817 B13440.136;40560 B13440.124;40713 B13440.87;40738 B13440.112;40846 B13440.88;40382 B13440.132;41664 B13440.93;41702 B13440.115;41848 B13440.147;42349 B13440.126;42589 B13440.95;42631 B13440.116;42801 B13440.148;43077 B13440.133;43148 B13440.101;43173 B13440.119;43290 B13440.102;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (189935) 67108864, degreeTerms% "11532 1;11534 -1;28921 -1;29493 -1;29543 -1;30238 -1;33844 -1;34210 -1;34259 -1;34606 -1;37496 -1;37697 -1;37731 -1;37817 -1;40560 -1;40713 -1;40738 -1;40846 -1;40382 -1;41664 -1;41702 -1;41848 -1;42349 -1;42589 -1;42631 -1;42801 -1;43077 -1;43148 -1;43173 -1;43290 -1;43375 -1;43406 -1;43428 -1;43477 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-341269) 8388608, degreeTerms% "11532 1;11533 -1;35153 -1;35368 -1;35386 -1;35597 -1;35752 -1;36310 -1;36340 -1;36615 -1;40382 -2;41664 -2;41702 -2;41848 -2;42349 -2;42589 -2;42631 -2;42801 -2;43077 -1;43148 -1;43173 -1;43290 -1;43375 -1;43406 -1;43428 -1;43477 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11533 B13440.72;35153 B13440.134;35368 B13440.89;35386 B13440.113;35597 B13440.90;35752 B13440.125;36310 B13440.91;36340 B13440.114;36615 B13440.92;40382 B13440.132;41664 B13440.93;41702 B13440.115;41848 B13440.147;42349 B13440.126;42589 B13440.95;42631 B13440.116;42801 B13440.148;40382 B13440.135;41664 B13440.97;41702 B13440.117;41848 B13440.145;42349 B13440.127;42589 B13440.99;42631 B13440.118;42801 B13440.146;43077 B13440.133;43148 B13440.101;43173 B13440.119;43290 B13440.102;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (60283) 2097152, degreeTerms% "11538 1;11544 -1;19812 -1;20766 -1;21311 -1;21486 -1;29495 -1;30240 -1;34211 -1;34607 -1;29516 -1;30251 -1;34232 -1;34617 -1;37700 -1;37819 -1;40714 -1;40847 -1;35354 -1;35590 -1;36294 -1;36608 -1;41663 -1;41848 -1;42588 -1;42801 -1;41674 -1;41854 -1;42600 -1;42808 -1;43149 -1;43291 -1;43407 -1;43478 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11544 B13440.72;19812 B13440.73;20766 B13440.74;21311 B13440.75;21486 B13440.76;29495 B13440.77;30240 B13440.143;34211 B13440.79;34607 B13440.80;29516 B13440.81;30251 B13440.144;34232 B13440.83;34617 B13440.84;37700 B13440.85;37819 B13440.136;40714 B13440.87;40847 B13440.88;35354 B13440.89;35590 B13440.90;36294 B13440.91;36608 B13440.92;41663 B13440.93;41848 B13440.94;42588 B13440.95;42801 B13440.96;41674 B13440.97;41854 B13440.98;42600 B13440.99;42808 B13440.100;43149 B13440.101;43291 B13440.102;43407 B13440.103;43478 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5581) 4194304, degreeTerms% "11538 1;11543 -1;19837 -1;20766 -1;21349 -1;21486 -1;29544 -1;30240 -1;34260 -1;34607 -1;29555 -1;30251 -1;34266 -1;34617 -1;37733 -1;37819 -1;40739 -1;40847 -1;35382 -1;35590 -1;36337 -1;36608 -1;41701 -1;41848 -1;42630 -1;42801 -1;41708 -1;41854 -1;42638 -1;42808 -1;43174 -1;43291 -1;43429 -1;43478 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11543 B13440.72;19837 B13440.105;20766 B13440.74;21349 B13440.106;21486 B13440.76;29544 B13440.107;30240 B13440.143;34260 B13440.108;34607 B13440.80;29555 B13440.109;30251 B13440.144;34266 B13440.110;34617 B13440.84;37733 B13440.111;37819 B13440.136;40739 B13440.112;40847 B13440.88;35382 B13440.113;35590 B13440.90;36337 B13440.114;36608 B13440.92;41701 B13440.115;41848 B13440.94;42630 B13440.116;42801 B13440.96;41708 B13440.117;41854 B13440.98;42638 B13440.118;42808 B13440.100;43174 B13440.119;43291 B13440.102;43429 B13440.120;43478 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-899433) 33554432, degreeTerms% "11538 1;11542 -1;20876 -1;21311 -1;21349 -1;21486 -1;33845 -1;34211 -1;34260 -1;34607 -1;33854 -1;34232 -1;34266 -1;34617 -1;40561 -1;40714 -1;40739 -1;40847 -1;35747 -1;36294 -1;36337 -1;36608 -1;42348 -1;42588 -1;42630 -1;42801 -1;42359 -1;42600 -1;42638 -1;42808 -1;43376 -1;43407 -1;43429 -1;43478 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11542 B13440.72;20876 B13440.121;21311 B13440.75;21349 B13440.106;21486 B13440.76;33845 B13440.122;34211 B13440.79;34260 B13440.108;34607 B13440.80;33854 B13440.123;34232 B13440.83;34266 B13440.110;34617 B13440.84;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;35747 B13440.125;36294 B13440.91;36337 B13440.114;36608 B13440.92;42348 B13440.126;42588 B13440.95;42630 B13440.116;42801 B13440.96;42359 B13440.127;42600 B13440.99;42638 B13440.118;42808 B13440.100;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (108121) 67108864, degreeTerms% "11538 1;11541 -1;28922 -1;29495 -1;29544 -1;30240 -1;33845 -1;34211 -1;34260 -1;34607 -1;37498 -1;37700 -1;37733 -1;37819 -1;40561 -1;40714 -1;40739 -1;40847 -1;40376 -1;41663 -1;41701 -1;41848 -1;42348 -1;42588 -1;42630 -1;42801 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;43407 -1;43429 -1;43478 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11541 B13440.72;28922 B13440.130;29495 B13440.77;29544 B13440.107;30240 B13440.143;33845 B13440.122;34211 B13440.79;34260 B13440.108;34607 B13440.80;37498 B13440.131;37700 B13440.85;37733 B13440.111;37819 B13440.136;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;40376 B13440.132;41663 B13440.93;41701 B13440.115;41848 B13440.94;42348 B13440.126;42588 B13440.95;42630 B13440.116;42801 B13440.96;43078 B13440.133;43149 B13440.101;43174 B13440.119;43291 B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5299) 524288, degreeTerms% "11538 1;11540 -1;28940 -1;29516 -1;29555 -1;30251 -1;33854 -1;34232 -1;34266 -1;34617 -1;37498 -1;37700 -1;37733 -1;37819 -1;40561 -1;40714 -1;40739 -1;40847 -1;40396 -1;41674 -1;41708 -1;41854 -1;42359 -1;42600 -1;42638 -1;42808 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;43407 -1;43429 -1;43478 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11540 B13440.72;28940 B13440.137;29516 B13440.81;29555 B13440.109;30251 B13440.144;33854 B13440.123;34232 B13440.83;34266 B13440.110;34617 B13440.84;37498 B13440.131;37700 B13440.85;37733 B13440.111;37819 B13440.136;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;40396 B13440.135;41674 B13440.97;41708 B13440.117;41854 B13440.98;42359 B13440.127;42600 B13440.99;42638 B13440.118;42808 B13440.100;43078 B13440.133;43149 B13440.101;43174 B13440.119;43291 B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1260453) 67108864, degreeTerms% "11538 1;11539 -1;35147 -1;35354 -1;35382 -1;35590 -1;35747 -1;36294 -1;36337 -1;36608 -1;40376 -1;41663 -1;41701 -1;41848 -1;42348 -1;42588 -1;42630 -1;42801 -1;40396 -1;41674 -1;41708 -1;41854 -1;42359 -1;42600 -1;42638 -1;42808 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;43407 -1;43429 -1;43478 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11539 B13440.72;35147 B13440.134;35354 B13440.89;35382 B13440.113;35590 B13440.90;35747 B13440.125;36294 B13440.91;36337 B13440.114;36608 B13440.92;40376 B13440.132;41663 B13440.93;41701 B13440.115;41848 B13440.94;42348 B13440.126;42588 B13440.95;42630 B13440.116;42801 B13440.96;40396 B13440.135;41674 B13440.97;41708 B13440.117;41854 B13440.98;42359 B13440.127;42600 B13440.99;42638 B13440.118;42808 B13440.100;43078 B13440.133;43149 B13440.101;43174 B13440.119;43291 B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-243609) 67108864, degreeTerms% "11545 1;11550 -1;19815 -1;20767 -1;21317 -1;21487 -1;29496 -1;30241 -1;34213 -1;34608 -1;29519 -1;30252 -1;34235 -1;34618 -1;37701 -1;37820 -1;40716 -1;40848 -1;35371 -1;35598 -1;36316 -1;36616 -1;41666 -1;41849 -1;42591 -1;42802 -1;41687 -1;41855 -1;42614 -1;42809 -1;43151 -1;43292 -1;43412 -1;43479 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11550 B13440.138;19815 B13440.73;20767 B13440.74;21317 B13440.75;21487 B13440.76;29496 B13440.77;30241 B13440.143;34213 B13440.79;34608 B13440.80;29519 B13440.81;30252 B13440.144;34235 B13440.83;34618 B13440.84;37701 B13440.85;37820 B13440.136;40716 B13440.87;40848 B13440.88;35371 B13440.89;35598 B13440.90;36316 B13440.91;36616 B13440.92;41666 B13440.93;41849 B13440.94;42591 B13440.95;42802 B13440.96;41687 B13440.97;41855 B13440.145;42614 B13440.99;42809 B13440.146;43151 B13440.101;43292 B13440.102;43412 B13440.103;43479 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-243609) 67108864, degreeTerms% "11545 1;11550 -1;19815 -1;20767 -1;21317 -1;21487 -1;29496 -1;30241 -1;34213 -1;34608 -1;29519 -1;30252 -1;34235 -1;34618 -1;37701 -1;37820 -1;40716 -1;40848 -1;35371 -1;35598 -1;36316 -1;36616 -1;41666 -1;41849 -1;42591 -1;42802 -1;41687 -1;41855 -1;42614 -1;42809 -1;43151 -1;43292 -1;43412 -1;43479 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (157055) 33554432, degreeTerms% "11545 1;11549 -1;20877 -1;21317 -2;21487 -1;33846 -1;34213 -2;34608 -1;33855 -1;34235 -2;34618 -1;40562 -1;40716 -2;40848 -1;35753 -1;36316 -2;36616 -1;42350 -1;42591 -2;42802 -1;42368 -1;42614 -2;42809 -1;43377 -1;43412 -2;43479 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11549 B13440.72;20877 B13440.121;21317 B13440.75;21317 B13440.106;21487 B13440.76;33846 B13440.122;34213 B13440.79;34213 B13440.108;34608 B13440.80;33855 B13440.123;34235 B13440.83;34235 B13440.110;34618 B13440.84;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;35753 B13440.125;36316 B13440.91;36316 B13440.114;36616 B13440.92;42350 B13440.126;42591 B13440.95;42591 B13440.116;42802 B13440.96;42368 B13440.127;42614 B13440.99;42614 B13440.118;42809 B13440.146;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (745945) 33554432, degreeTerms% "11545 1;11548 -1;28923 -1;29496 -2;30241 -1;33846 -1;34213 -2;34608 -1;37496 -1;37701 -2;37820 -1;40562 -1;40716 -2;40848 -1;40374 -1;41666 -2;41849 -1;42350 -1;42591 -2;42802 -1;43077 -1;43151 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11548 B13440.72;28923 B13440.130;29496 B13440.77;29496 B13440.107;30241 B13440.143;33846 B13440.122;34213 B13440.79;34213 B13440.108;34608 B13440.80;37496 B13440.149;37701 B13440.85;37701 B13440.111;37820 B13440.136;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;40374 B13440.132;41666 B13440.93;41666 B13440.115;41849 B13440.94;42350 B13440.126;42591 B13440.95;42591 B13440.116;42802 B13440.96;43077 B13440.150;43151 B13440.101;43151 B13440.119;43292 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (509325) 33554432, degreeTerms% "11545 1;11547 -1;28941 -1;29519 -2;30252 -1;33855 -1;34235 -2;34618 -1;37496 -1;37701 -2;37820 -1;40562 -1;40716 -2;40848 -1;40410 -1;41687 -2;41855 -1;42368 -1;42614 -2;42809 -1;43077 -1;43151 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11547 B13440.72;28941 B13440.137;29519 B13440.81;29519 B13440.109;30252 B13440.144;33855 B13440.123;34235 B13440.83;34235 B13440.110;34618 B13440.84;37496 B13440.149;37701 B13440.85;37701 B13440.111;37820 B13440.136;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;40410 B13440.135;41687 B13440.97;41687 B13440.117;41855 B13440.145;42368 B13440.127;42614 B13440.99;42614 B13440.118;42809 B13440.146;43077 B13440.150;43151 B13440.101;43151 B13440.119;43292 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (569057) 33554432, degreeTerms% "11545 1;11546 -1;35154 -1;35371 -2;35598 -1;35753 -1;36316 -2;36616 -1;40374 -1;41666 -2;41849 -1;42350 -1;42591 -2;42802 -1;40410 -1;41687 -2;41855 -1;42368 -1;42614 -2;42809 -1;43077 -1;43151 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11546 B13440.72;35154 B13440.134;35371 B13440.89;35371 B13440.113;35598 B13440.90;35753 B13440.125;36316 B13440.91;36316 B13440.114;36616 B13440.92;40374 B13440.132;41666 B13440.93;41666 B13440.115;41849 B13440.94;42350 B13440.126;42591 B13440.95;42591 B13440.116;42802 B13440.96;40410 B13440.135;41687 B13440.97;41687 B13440.117;41855 B13440.145;42368 B13440.127;42614 B13440.99;42614 B13440.118;42809 B13440.146;43077 B13440.150;43151 B13440.101;43151 B13440.119;43292 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (970257) 67108864, degreeTerms% "11551 1;11555 -1;19816 -1;20768 -1;21318 -1;21488 -1;29498 -1;30243 -2;34214 -1;34610 -2;29517 -1;34234 -1;37702 -1;37821 -1;40717 -1;40849 -1;35372 -1;35599 -1;36317 -1;36617 -1;41668 -1;41850 -2;42593 -1;42803 -2;41685 -1;42612 -1;43152 -1;43293 -1;43413 -1;43480 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11555 B13440.151;19816 B13440.73;20768 B13440.74;21318 B13440.75;21488 B13440.76;29498 B13440.77;30243 B13440.143;34214 B13440.79;34610 B13440.80;29517 B13440.81;30243 B13440.152;34234 B13440.83;34610 B13440.153;37702 B13440.85;37821 B13440.136;40717 B13440.87;40849 B13440.88;35372 B13440.89;35599 B13440.90;36317 B13440.91;36617 B13440.92;41668 B13440.93;41850 B13440.147;42593 B13440.95;42803 B13440.148;41685 B13440.97;41850 B13440.154;42612 B13440.99;42803 B13440.155;43152 B13440.101;43293 B13440.102;43413 B13440.103;43480 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (970257) 67108864, degreeTerms% "11551 1;11555 -1;19816 -1;20768 -1;21318 -1;21488 -1;29517 -1;30243 -2;34234 -1;34610 -2;29498 -1;34214 -1;37702 -1;37821 -1;40717 -1;40849 -1;35372 -1;35599 -1;36317 -1;36617 -1;41685 -1;41850 -2;42612 -1;42803 -2;41668 -1;42593 -1;43152 -1;43293 -1;43413 -1;43480 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11555 B13440.151;19816 B13440.73;20768 B13440.74;21318 B13440.75;21488 B13440.76;29498 B13440.77;30243 B13440.143;34214 B13440.79;34610 B13440.80;29517 B13440.81;30243 B13440.152;34234 B13440.83;34610 B13440.153;37702 B13440.85;37821 B13440.136;40717 B13440.87;40849 B13440.88;35372 B13440.89;35599 B13440.90;36317 B13440.91;36617 B13440.92;41668 B13440.93;41850 B13440.147;42593 B13440.95;42803 B13440.148;41685 B13440.97;41850 B13440.154;42612 B13440.99;42803 B13440.155;43152 B13440.101;43293 B13440.102;43413 B13440.103;43480 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-139553) 33554432, degreeTerms% "11551 1;11554 -1;20878 -1;21318 -2;21488 -1;33847 -2;34214 -2;34234 -2;34610 -2;40563 -1;40717 -2;40849 -1;35754 -1;36317 -2;36617 -1;42352 -2;42593 -2;42612 -2;42803 -2;43378 -1;43413 -2;43480 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11554 B13440.72;20878 B13440.121;21318 B13440.75;21318 B13440.156;21488 B13440.76;33847 B13440.122;34214 B13440.79;34234 B13440.108;34610 B13440.80;33847 B13440.157;34234 B13440.83;34214 B13440.110;34610 B13440.153;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.88;35754 B13440.125;36317 B13440.91;36317 B13440.159;36617 B13440.92;42352 B13440.126;42593 B13440.95;42612 B13440.116;42803 B13440.148;42352 B13440.160;42612 B13440.99;42593 B13440.118;42803 B13440.155;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (72893) 67108864, degreeTerms% "11551 1;11553 -1;28925 -1;29498 -1;29517 -1;30243 -1;33847 -1;34214 -1;34234 -1;34610 -1;37499 -1;37702 -2;37821 -1;40563 -1;40717 -2;40849 -1;40383 -1;41668 -1;41685 -1;41850 -1;42352 -1;42593 -1;42612 -1;42803 -1;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;43480 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11553 B13440.151;28925 B13440.130;29498 B13440.77;29517 B13440.107;30243 B13440.143;33847 B13440.122;34214 B13440.79;34234 B13440.108;34610 B13440.80;37499 B13440.131;37702 B13440.85;37702 B13440.162;37821 B13440.136;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.88;40383 B13440.132;41668 B13440.93;41685 B13440.115;41850 B13440.147;42352 B13440.126;42593 B13440.95;42612 B13440.116;42803 B13440.148;43079 B13440.133;43152 B13440.101;43152 B13440.163;43293 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (72893) 67108864, degreeTerms% "11551 1;11553 -1;28925 -1;29517 -1;29498 -1;30243 -1;33847 -1;34234 -1;34214 -1;34610 -1;37499 -1;37702 -2;37821 -1;40563 -1;40717 -2;40849 -1;40383 -1;41685 -1;41668 -1;41850 -1;42352 -1;42612 -1;42593 -1;42803 -1;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;43480 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11553 B13440.151;28925 B13440.130;29498 B13440.77;29517 B13440.107;30243 B13440.143;33847 B13440.122;34214 B13440.79;34234 B13440.108;34610 B13440.80;37499 B13440.131;37702 B13440.85;37702 B13440.162;37821 B13440.136;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.88;40383 B13440.132;41668 B13440.93;41685 B13440.115;41850 B13440.147;42352 B13440.126;42593 B13440.95;42612 B13440.116;42803 B13440.148;43079 B13440.133;43152 B13440.101;43152 B13440.163;43293 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3103807) 67108864, degreeTerms% "11551 1;11552 -1;35155 -1;35372 -2;35599 -1;35754 -1;36317 -2;36617 -1;40383 -2;41668 -2;41685 -2;41850 -2;42352 -2;42593 -2;42612 -2;42803 -2;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;43480 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11552 B13440.72;35155 B13440.134;35372 B13440.89;35372 B13440.164;35599 B13440.90;35754 B13440.125;36317 B13440.91;36317 B13440.159;36617 B13440.92;40383 B13440.132;41668 B13440.93;41685 B13440.115;41850 B13440.147;42352 B13440.126;42593 B13440.95;42612 B13440.116;42803 B13440.148;40383 B13440.142;41685 B13440.97;41668 B13440.117;41850 B13440.154;42352 B13440.160;42612 B13440.99;42593 B13440.118;42803 B13440.155;43079 B13440.133;43152 B13440.101;43152 B13440.163;43293 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (591423) 67108864, degreeTerms% "11556 1;11562 -1;19817 -1;20769 -1;21319 -1;21489 -1;29499 -1;30245 -1;34215 -1;34611 -1;29520 -1;30254 -1;34236 -1;34619 -1;37704 -1;37823 -1;40718 -1;40850 -1;35370 -1;35593 -1;36315 -1;36610 -1;41667 -1;41850 -1;42592 -1;42803 -1;41686 -1;41856 -1;42613 -1;42810 -1;43153 -1;43294 -1;43414 -1;43481 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11562 B13440.72;19817 B13440.73;20769 B13440.74;21319 B13440.75;21489 B13440.76;29499 B13440.77;30245 B13440.143;34215 B13440.79;34611 B13440.80;29520 B13440.81;30254 B13440.144;34236 B13440.83;34619 B13440.84;37704 B13440.85;37823 B13440.136;40718 B13440.87;40850 B13440.88;35370 B13440.89;35593 B13440.165;36315 B13440.91;36610 B13440.166;41667 B13440.93;41850 B13440.94;42592 B13440.95;42803 B13440.96;41686 B13440.97;41856 B13440.145;42613 B13440.99;42810 B13440.146;43153 B13440.101;43294 B13440.102;43414 B13440.103;43481 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (743735) 67108864, degreeTerms% "11556 1;11561 -1;19823 -1;20769 -1;21325 -1;21489 -1;29534 -1;30245 -1;34243 -1;34611 -1;29536 -1;30254 -1;34244 -1;34619 -1;37725 -1;37823 -1;40726 -1;40850 -1;35357 -1;35593 -1;36299 -1;36610 -1;41676 -1;41850 -1;42602 -1;42803 -1;41678 -1;41856 -1;42604 -1;42810 -1;43161 -1;43294 -1;43420 -1;43481 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11561 B13440.72;19823 B13440.105;20769 B13440.74;21325 B13440.106;21489 B13440.76;29534 B13440.107;30245 B13440.143;34243 B13440.108;34611 B13440.80;29536 B13440.109;30254 B13440.144;34244 B13440.110;34619 B13440.84;37725 B13440.111;37823 B13440.136;40726 B13440.112;40850 B13440.88;35357 B13440.113;35593 B13440.165;36299 B13440.114;36610 B13440.166;41676 B13440.115;41850 B13440.94;42602 B13440.116;42803 B13440.96;41678 B13440.117;41856 B13440.145;42604 B13440.118;42810 B13440.146;43161 B13440.119;43294 B13440.102;43420 B13440.120;43481 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-262619) 16777216, degreeTerms% "11556 1;11560 -1;20879 -1;21319 -1;21325 -1;21489 -1;33848 -1;34215 -1;34243 -1;34611 -1;33856 -1;34236 -1;34244 -1;34619 -1;40564 -1;40718 -1;40726 -1;40850 -1;35749 -1;36315 -1;36299 -1;36610 -1;42351 -1;42592 -1;42602 -1;42803 -1;42361 -1;42613 -1;42604 -1;42810 -1;43379 -1;43414 -1;43420 -1;43481 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11560 B13440.72;20879 B13440.121;21319 B13440.75;21325 B13440.106;21489 B13440.76;33848 B13440.122;34215 B13440.79;34243 B13440.108;34611 B13440.80;33856 B13440.123;34236 B13440.83;34244 B13440.110;34619 B13440.84;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;35749 B13440.167;36315 B13440.91;36299 B13440.114;36610 B13440.166;42351 B13440.126;42592 B13440.95;42602 B13440.116;42803 B13440.96;42361 B13440.160;42613 B13440.99;42604 B13440.118;42810 B13440.146;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-95003) 67108864, degreeTerms% "11556 1;11559 -1;28926 -1;29499 -1;29534 -1;30245 -1;33848 -1;34215 -1;34243 -1;34611 -1;37501 -1;37704 -1;37725 -1;37823 -1;40564 -1;40718 -1;40726 -1;40850 -1;40377 -1;41667 -1;41676 -1;41850 -1;42351 -1;42592 -1;42602 -1;42803 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;43414 -1;43420 -1;43481 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11559 B13440.72;28926 B13440.130;29499 B13440.77;29534 B13440.107;30245 B13440.143;33848 B13440.122;34215 B13440.79;34243 B13440.108;34611 B13440.80;37501 B13440.131;37704 B13440.85;37725 B13440.111;37823 B13440.136;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;40377 B13440.132;41667 B13440.93;41676 B13440.115;41850 B13440.94;42351 B13440.126;42592 B13440.95;42602 B13440.116;42803 B13440.96;43080 B13440.133;43153 B13440.101;43161 B13440.119;43294 B13440.102;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (280785) 67108864, degreeTerms% "11556 1;11558 -1;28942 -1;29520 -1;29536 -1;30254 -1;33856 -1;34236 -1;34244 -1;34619 -1;37501 -1;37704 -1;37725 -1;37823 -1;40564 -1;40718 -1;40726 -1;40850 -1;40397 -1;41686 -1;41678 -1;41856 -1;42361 -1;42613 -1;42604 -1;42810 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;43414 -1;43420 -1;43481 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11558 B13440.72;28942 B13440.137;29520 B13440.81;29536 B13440.109;30254 B13440.144;33856 B13440.123;34236 B13440.83;34244 B13440.110;34619 B13440.84;37501 B13440.131;37704 B13440.85;37725 B13440.111;37823 B13440.136;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;40397 B13440.142;41686 B13440.97;41678 B13440.117;41856 B13440.145;42361 B13440.160;42613 B13440.99;42604 B13440.118;42810 B13440.146;43080 B13440.133;43153 B13440.101;43161 B13440.119;43294 B13440.102;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (11933) 16777216, degreeTerms% "11556 1;11557 -1;35149 -1;35370 -1;35357 -1;35593 -1;35749 -1;36315 -1;36299 -1;36610 -1;40377 -1;41667 -1;41676 -1;41850 -1;42351 -1;42592 -1;42602 -1;42803 -1;40397 -1;41686 -1;41678 -1;41856 -1;42361 -1;42613 -1;42604 -1;42810 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;43414 -1;43420 -1;43481 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11557 B13440.72;35149 B13440.168;35370 B13440.89;35357 B13440.113;35593 B13440.165;35749 B13440.167;36315 B13440.91;36299 B13440.114;36610 B13440.166;40377 B13440.132;41667 B13440.93;41676 B13440.115;41850 B13440.94;42351 B13440.126;42592 B13440.95;42602 B13440.116;42803 B13440.96;40397 B13440.142;41686 B13440.97;41678 B13440.117;41856 B13440.145;42361 B13440.160;42613 B13440.99;42604 B13440.118;42810 B13440.146;43080 B13440.133;43153 B13440.101;43161 B13440.119;43294 B13440.102;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-883725) 67108864, degreeTerms% "11563 1;11569 -1;19818 -1;20770 -1;21314 -1;21490 -1;29500 -1;30246 -1;34216 -1;34612 -1;29523 -1;30257 -1;34239 -1;34621 -1;37705 -1;37824 -1;40720 -1;40852 -1;35373 -1;35600 -1;36313 -1;36619 -1;41669 -1;41851 -1;42595 -1;42805 -1;41689 -1;41860 -1;42617 -1;42815 -1;43157 -1;43298 -1;43415 -1;43482 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11569 B13440.72;19818 B13440.73;20770 B13440.74;21314 B13440.75;21490 B13440.76;29500 B13440.77;30246 B13440.143;34216 B13440.79;34612 B13440.80;29523 B13440.81;30257 B13440.144;34239 B13440.83;34621 B13440.84;37705 B13440.85;37824 B13440.136;40720 B13440.87;40852 B13440.88;35373 B13440.89;35600 B13440.90;36313 B13440.91;36619 B13440.92;41669 B13440.93;41851 B13440.94;42595 B13440.95;42805 B13440.96;41689 B13440.97;41860 B13440.145;42617 B13440.99;42815 B13440.146;43157 B13440.101;43298 B13440.102;43415 B13440.103;43482 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (511157) 33554432, degreeTerms% "11563 1;11568 -1;19838 -1;20770 -1;21341 -1;21490 -1;29545 -1;30246 -1;34261 -1;34612 -1;29558 -1;30257 -1;34269 -1;34621 -1;37734 -1;37824 -1;40741 -1;40852 -1;35387 -1;35600 -1;36333 -1;36619 -1;41703 -1;41851 -1;42633 -1;42805 -1;41715 -1;41860 -1;42647 -1;42815 -1;43178 -1;43298 -1;43430 -1;43482 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11568 B13440.72;19838 B13440.105;20770 B13440.74;21341 B13440.106;21490 B13440.76;29545 B13440.107;30246 B13440.143;34261 B13440.108;34612 B13440.80;29558 B13440.109;30257 B13440.144;34269 B13440.110;34621 B13440.84;37734 B13440.111;37824 B13440.136;40741 B13440.112;40852 B13440.88;35387 B13440.113;35600 B13440.90;36333 B13440.114;36619 B13440.92;41703 B13440.115;41851 B13440.94;42633 B13440.116;42805 B13440.96;41715 B13440.117;41860 B13440.145;42647 B13440.118;42815 B13440.146;43178 B13440.119;43298 B13440.102;43430 B13440.120;43482 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-148349) 67108864, degreeTerms% "11563 1;11567 -1;20868 -1;21314 -1;21341 -1;21490 -1;33849 -1;34216 -1;34261 -1;34612 -1;33859 -1;34239 -1;34269 -1;34621 -1;40566 -1;40720 -1;40741 -1;40852 -1;35743 -1;36313 -1;36333 -1;36619 -1;42354 -1;42595 -1;42633 -1;42805 -1;42371 -1;42617 -1;42647 -1;42815 -1;43380 -1;43415 -1;43430 -1;43482 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11567 B13440.72;20868 B13440.121;21314 B13440.75;21341 B13440.106;21490 B13440.76;33849 B13440.122;34216 B13440.79;34261 B13440.108;34612 B13440.80;33859 B13440.123;34239 B13440.83;34269 B13440.110;34621 B13440.84;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;35743 B13440.125;36313 B13440.91;36333 B13440.114;36619 B13440.92;42354 B13440.126;42595 B13440.95;42633 B13440.116;42805 B13440.96;42371 B13440.127;42617 B13440.99;42647 B13440.118;42815 B13440.146;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1605231) 67108864, degreeTerms% "11563 1;11566 -1;28927 -1;29500 -1;29545 -1;30246 -1;33849 -1;34216 -1;34261 -1;34612 -1;37497 -1;37705 -1;37734 -1;37824 -1;40566 -1;40720 -1;40741 -1;40852 -1;40366 -1;41669 -1;41703 -1;41851 -1;42354 -1;42595 -1;42633 -1;42805 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43415 -1;43430 -1;43482 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11566 B13440.72;28927 B13440.130;29500 B13440.77;29545 B13440.107;30246 B13440.143;33849 B13440.122;34216 B13440.79;34261 B13440.108;34612 B13440.80;37497 B13440.149;37705 B13440.85;37734 B13440.111;37824 B13440.136;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;40366 B13440.132;41669 B13440.93;41703 B13440.115;41851 B13440.94;42354 B13440.126;42595 B13440.95;42633 B13440.116;42805 B13440.96;43068 B13440.150;43157 B13440.101;43178 B13440.119;43298 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1638881) 67108864, degreeTerms% "11563 1;11565 -1;28945 -1;29523 -1;29558 -1;30257 -1;33859 -1;34239 -1;34269 -1;34621 -1;37497 -1;37705 -1;37734 -1;37824 -1;40566 -1;40720 -1;40741 -1;40852 -1;40404 -1;41689 -1;41715 -1;41860 -1;42371 -1;42617 -1;42647 -1;42815 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43415 -1;43430 -1;43482 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11565 B13440.72;28945 B13440.137;29523 B13440.81;29558 B13440.109;30257 B13440.144;33859 B13440.123;34239 B13440.83;34269 B13440.110;34621 B13440.84;37497 B13440.149;37705 B13440.85;37734 B13440.111;37824 B13440.136;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;40404 B13440.135;41689 B13440.97;41715 B13440.117;41860 B13440.145;42371 B13440.127;42617 B13440.99;42647 B13440.118;42815 B13440.146;43068 B13440.150;43157 B13440.101;43178 B13440.119;43298 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-183287) 67108864, degreeTerms% "11563 1;11564 -1;35156 -1;35373 -1;35387 -1;35600 -1;35743 -1;36313 -1;36333 -1;36619 -1;40366 -1;41669 -1;41703 -1;41851 -1;42354 -1;42595 -1;42633 -1;42805 -1;40404 -1;41689 -1;41715 -1;41860 -1;42371 -1;42617 -1;42647 -1;42815 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43415 -1;43430 -1;43482 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11564 B13440.72;35156 B13440.134;35373 B13440.89;35387 B13440.113;35600 B13440.90;35743 B13440.125;36313 B13440.91;36333 B13440.114;36619 B13440.92;40366 B13440.132;41669 B13440.93;41703 B13440.115;41851 B13440.94;42354 B13440.126;42595 B13440.95;42633 B13440.116;42805 B13440.96;40404 B13440.135;41689 B13440.97;41715 B13440.117;41860 B13440.145;42371 B13440.127;42617 B13440.99;42647 B13440.118;42815 B13440.146;43068 B13440.150;43157 B13440.101;43178 B13440.119;43298 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-68399) 67108864, degreeTerms% "11570 1;11576 -1;19819 -1;20771 -1;21315 -1;21491 -1;29502 -1;30248 -1;34218 -1;34614 -1;29521 -1;30255 -1;34237 -1;34620 -1;37707 -1;37825 -1;40721 -1;40853 -1;35374 -1;35601 -1;36314 -1;36620 -1;41670 -1;41852 -1;42596 -1;42806 -1;41688 -1;41859 -1;42616 -1;42814 -1;43158 -1;43299 -1;43416 -1;43483 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11576 B13440.72;19819 B13440.73;20771 B13440.74;21315 B13440.75;21491 B13440.76;29502 B13440.77;30248 B13440.143;34218 B13440.79;34614 B13440.80;29521 B13440.81;30255 B13440.144;34237 B13440.83;34620 B13440.84;37707 B13440.85;37825 B13440.136;40721 B13440.87;40853 B13440.88;35374 B13440.89;35601 B13440.90;36314 B13440.91;36620 B13440.92;41670 B13440.93;41852 B13440.94;42596 B13440.95;42806 B13440.96;41688 B13440.97;41859 B13440.145;42616 B13440.99;42814 B13440.146;43158 B13440.101;43299 B13440.102;43416 B13440.103;43483 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-87573) 16777216, degreeTerms% "11570 1;11575 -1;19839 -1;20771 -1;21342 -1;21491 -1;29547 -1;30248 -1;34263 -1;34614 -1;29556 -1;30255 -1;34267 -1;34620 -1;37736 -1;37825 -1;40742 -1;40853 -1;35388 -1;35601 -1;36334 -1;36620 -1;41704 -1;41852 -1;42634 -1;42806 -1;41714 -1;41859 -1;42646 -1;42814 -1;43179 -1;43299 -1;43431 -1;43483 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11575 B13440.72;19839 B13440.105;20771 B13440.74;21342 B13440.156;21491 B13440.76;29547 B13440.107;30248 B13440.143;34263 B13440.108;34614 B13440.80;29556 B13440.109;30255 B13440.144;34267 B13440.110;34620 B13440.84;37736 B13440.111;37825 B13440.136;40742 B13440.112;40853 B13440.88;35388 B13440.113;35601 B13440.90;36334 B13440.159;36620 B13440.92;41704 B13440.115;41852 B13440.94;42634 B13440.116;42806 B13440.96;41714 B13440.117;41859 B13440.145;42646 B13440.118;42814 B13440.146;43179 B13440.119;43299 B13440.102;43431 B13440.120;43483 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (829805) 33554432, degreeTerms% "11570 1;11574 -1;20869 -1;21315 -1;21342 -1;21491 -1;33851 -1;34218 -1;34263 -1;34614 -1;33857 -1;34237 -1;34267 -1;34620 -1;40567 -1;40721 -1;40742 -1;40853 -1;35744 -1;36314 -1;36334 -1;36620 -1;42355 -1;42596 -1;42634 -1;42806 -1;42370 -1;42616 -1;42646 -1;42814 -1;43381 -1;43416 -1;43431 -1;43483 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11574 B13440.72;20869 B13440.169;21315 B13440.75;21342 B13440.156;21491 B13440.76;33851 B13440.122;34218 B13440.79;34263 B13440.108;34614 B13440.80;33857 B13440.123;34237 B13440.83;34267 B13440.110;34620 B13440.84;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;35744 B13440.170;36314 B13440.91;36334 B13440.159;36620 B13440.92;42355 B13440.126;42596 B13440.95;42634 B13440.116;42806 B13440.96;42370 B13440.127;42616 B13440.99;42646 B13440.118;42814 B13440.146;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (143957) 8388608, degreeTerms% "11570 1;11573 -1;28929 -1;29502 -1;29547 -1;30248 -1;33851 -1;34218 -1;34263 -1;34614 -1;37500 -1;37707 -1;37736 -1;37825 -1;40567 -1;40721 -1;40742 -1;40853 -1;40379 -1;41670 -1;41704 -1;41852 -1;42355 -1;42596 -1;42634 -1;42806 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;43416 -1;43431 -1;43483 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11573 B13440.72;28929 B13440.130;29502 B13440.77;29547 B13440.107;30248 B13440.143;33851 B13440.122;34218 B13440.79;34263 B13440.108;34614 B13440.80;37500 B13440.149;37707 B13440.85;37736 B13440.111;37825 B13440.136;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;40379 B13440.132;41670 B13440.93;41704 B13440.115;41852 B13440.94;42355 B13440.126;42596 B13440.95;42634 B13440.116;42806 B13440.96;43071 B13440.171;43158 B13440.101;43179 B13440.119;43299 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (603987) 33554432, degreeTerms% "11570 1;11572 -1;28943 -1;29521 -1;29556 -1;30255 -1;33857 -1;34237 -1;34267 -1;34620 -1;37500 -1;37707 -1;37736 -1;37825 -1;40567 -1;40721 -1;40742 -1;40853 -1;40372 -1;41688 -1;41714 -1;41859 -1;42370 -1;42616 -1;42646 -1;42814 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;43416 -1;43431 -1;43483 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11572 B13440.72;28943 B13440.137;29521 B13440.81;29556 B13440.109;30255 B13440.144;33857 B13440.123;34237 B13440.83;34267 B13440.110;34620 B13440.84;37500 B13440.149;37707 B13440.85;37736 B13440.111;37825 B13440.136;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;40372 B13440.135;41688 B13440.97;41714 B13440.117;41859 B13440.145;42370 B13440.127;42616 B13440.99;42646 B13440.118;42814 B13440.146;43071 B13440.171;43158 B13440.101;43179 B13440.119;43299 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1128001) 67108864, degreeTerms% "11570 1;11571 -1;35157 -1;35374 -1;35388 -1;35601 -1;35744 -1;36314 -1;36334 -1;36620 -1;40379 -1;41670 -1;41704 -1;41852 -1;42355 -1;42596 -1;42634 -1;42806 -1;40372 -1;41688 -1;41714 -1;41859 -1;42370 -1;42616 -1;42646 -1;42814 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;43416 -1;43431 -1;43483 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11571 B13440.72;35157 B13440.134;35374 B13440.89;35388 B13440.113;35601 B13440.90;35744 B13440.170;36314 B13440.91;36334 B13440.159;36620 B13440.92;40379 B13440.132;41670 B13440.93;41704 B13440.115;41852 B13440.94;42355 B13440.126;42596 B13440.95;42634 B13440.116;42806 B13440.96;40372 B13440.135;41688 B13440.97;41714 B13440.117;41859 B13440.145;42370 B13440.127;42616 B13440.99;42646 B13440.118;42814 B13440.146;43071 B13440.171;43158 B13440.101;43179 B13440.119;43299 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-322619) 16777216, degreeTerms% "11577 1;11582 -1;19820 -1;20772 -1;21320 -1;21492 -1;29533 -2;30258 -2;34241 -2;34623 -2;37724 -1;37826 -1;40724 -1;40854 -1;35352 -1;35588 -1;36292 -1;36607 -1;41673 -2;41853 -2;42599 -2;42807 -2;43159 -1;43300 -1;43417 -1;43484 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11582 B13440.72;19820 B13440.73;20772 B13440.74;21320 B13440.75;21492 B13440.76;29533 B13440.77;30258 B13440.78;34241 B13440.79;34623 B13440.80;29533 B13440.81;30258 B13440.82;34241 B13440.83;34623 B13440.84;37724 B13440.85;37826 B13440.136;40724 B13440.87;40854 B13440.88;35352 B13440.89;35588 B13440.90;36292 B13440.91;36607 B13440.92;41673 B13440.93;41853 B13440.94;42599 B13440.95;42807 B13440.96;41673 B13440.97;41853 B13440.98;42599 B13440.99;42807 B13440.100;43159 B13440.101;43300 B13440.102;43417 B13440.103;43484 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1126207) 33554432, degreeTerms% "11577 1;11581 -1;19840 -1;20772 -1;21350 -1;21492 -1;29559 -2;30258 -2;34271 -2;34623 -2;37742 -1;37826 -1;40745 -1;40854 -1;35381 -1;35588 -1;36336 -1;36607 -1;41707 -2;41853 -2;42637 -2;42807 -2;43180 -1;43300 -1;43432 -1;43484 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11581 B13440.72;19840 B13440.105;20772 B13440.74;21350 B13440.106;21492 B13440.76;29559 B13440.107;30258 B13440.78;34271 B13440.108;34623 B13440.80;29559 B13440.109;30258 B13440.82;34271 B13440.110;34623 B13440.84;37742 B13440.111;37826 B13440.136;40745 B13440.112;40854 B13440.88;35381 B13440.113;35588 B13440.90;36336 B13440.114;36607 B13440.92;41707 B13440.115;41853 B13440.94;42637 B13440.116;42807 B13440.96;41707 B13440.117;41853 B13440.98;42637 B13440.118;42807 B13440.100;43180 B13440.119;43300 B13440.102;43432 B13440.120;43484 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3682195) 67108864, degreeTerms% "11577 1;11580 -1;20880 -1;21320 -1;21350 -1;21492 -1;33861 -2;34241 -2;34271 -2;34623 -2;40570 -1;40724 -1;40745 -1;40854 -1;35746 -1;36292 -1;36336 -1;36607 -1;42358 -2;42599 -2;42637 -2;42807 -2;43382 -1;43417 -1;43432 -1;43484 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11580 B13440.72;20880 B13440.121;21320 B13440.75;21350 B13440.106;21492 B13440.76;33861 B13440.122;34241 B13440.79;34271 B13440.108;34623 B13440.80;33861 B13440.123;34241 B13440.83;34271 B13440.110;34623 B13440.84;40570 B13440.124;40724 B13440.87;40745 B13440.112;40854 B13440.88;35746 B13440.125;36292 B13440.91;36336 B13440.114;36607 B13440.92;42358 B13440.126;42599 B13440.95;42637 B13440.116;42807 B13440.96;42358 B13440.127;42599 B13440.99;42637 B13440.118;42807 B13440.100;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3528863) 67108864, degreeTerms% "11577 1;11579 -1;28946 -1;29533 -1;29559 -1;30258 -1;33861 -1;34241 -1;34271 -1;34623 -1;37508 -1;37724 -1;37742 -1;37826 -1;40570 -1;40724 -1;40745 -1;40854 -1;40390 -1;41673 -1;41707 -1;41853 -1;42358 -1;42599 -1;42637 -1;42807 -1;43082 -1;43159 -1;43180 -1;43300 -1;43382 -1;43417 -1;43432 -1;43484 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11579 B13440.129;28946 B13440.130;29533 B13440.77;29559 B13440.107;30258 B13440.78;33861 B13440.122;34241 B13440.79;34271 B13440.108;34623 B13440.80;37508 B13440.131;37724 B13440.85;37742 B13440.111;37826 B13440.136;40570 B13440.124;40724 B13440.87;40745 B13440.112;40854 B13440.88;40390 B13440.132;41673 B13440.93;41707 B13440.115;41853 B13440.94;42358 B13440.126;42599 B13440.95;42637 B13440.116;42807 B13440.96;43082 B13440.133;43159 B13440.101;43180 B13440.119;43300 B13440.102;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3528863) 67108864, degreeTerms% "11577 1;11579 -1;28946 -1;29533 -1;29559 -1;30258 -1;33861 -1;34241 -1;34271 -1;34623 -1;37508 -1;37724 -1;37742 -1;37826 -1;40570 -1;40724 -1;40745 -1;40854 -1;40390 -1;41673 -1;41707 -1;41853 -1;42358 -1;42599 -1;42637 -1;42807 -1;43082 -1;43159 -1;43180 -1;43300 -1;43382 -1;43417 -1;43432 -1;43484 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-369699) 16777216, degreeTerms% "11577 1;11578 -1;35146 -1;35352 -1;35381 -1;35588 -1;35746 -1;36292 -1;36336 -1;36607 -1;40390 -2;41673 -2;41707 -2;41853 -2;42358 -2;42599 -2;42637 -2;42807 -2;43082 -1;43159 -1;43180 -1;43300 -1;43382 -1;43417 -1;43432 -1;43484 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11578 B13440.72;35146 B13440.134;35352 B13440.89;35381 B13440.113;35588 B13440.90;35746 B13440.125;36292 B13440.91;36336 B13440.114;36607 B13440.92;40390 B13440.132;41673 B13440.93;41707 B13440.115;41853 B13440.94;42358 B13440.126;42599 B13440.95;42637 B13440.116;42807 B13440.96;40390 B13440.135;41673 B13440.97;41707 B13440.117;41853 B13440.98;42358 B13440.127;42599 B13440.99;42637 B13440.118;42807 B13440.100;43082 B13440.133;43159 B13440.101;43180 B13440.119;43300 B13440.102;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (633973) 67108864, degreeTerms% "11583 1;11587 -1;19824 -1;20774 -1;21326 -1;21493 -1;29537 -2;30259 -2;34245 -2;34624 -2;37727 -1;37827 -1;40727 -1;40855 -1;35356 -1;35591 -1;36298 -1;36609 -1;41677 -2;41855 -2;42603 -2;42809 -2;43162 -1;43301 -1;43421 -1;43485 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11587 B13440.138;19824 B13440.73;20774 B13440.74;21326 B13440.75;21493 B13440.76;29537 B13440.77;30259 B13440.78;34245 B13440.79;34624 B13440.80;29537 B13440.81;30259 B13440.82;34245 B13440.83;34624 B13440.84;37727 B13440.85;37827 B13440.136;40727 B13440.87;40855 B13440.88;35356 B13440.89;35591 B13440.90;36298 B13440.91;36609 B13440.92;41677 B13440.93;41855 B13440.94;42603 B13440.95;42809 B13440.96;41677 B13440.97;41855 B13440.98;42603 B13440.99;42809 B13440.100;43162 B13440.101;43301 B13440.102;43421 B13440.103;43485 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (633973) 67108864, degreeTerms% "11583 1;11587 -1;19824 -1;20774 -1;21326 -1;21493 -1;29537 -2;30259 -2;34245 -2;34624 -2;37727 -1;37827 -1;40727 -1;40855 -1;35356 -1;35591 -1;36298 -1;36609 -1;41677 -2;41855 -2;42603 -2;42809 -2;43162 -1;43301 -1;43421 -1;43485 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2402373) 67108864, degreeTerms% "11583 1;11586 -1;20881 -1;21326 -2;21493 -1;33862 -2;34245 -4;34624 -2;40571 -1;40727 -2;40855 -1;35748 -1;36298 -2;36609 -1;42360 -2;42603 -4;42809 -2;43383 -1;43421 -2;43485 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11586 B13440.72;20881 B13440.121;21326 B13440.75;21326 B13440.106;21493 B13440.76;33862 B13440.122;34245 B13440.79;34245 B13440.108;34624 B13440.80;33862 B13440.123;34245 B13440.83;34245 B13440.110;34624 B13440.84;40571 B13440.124;40727 B13440.87;40727 B13440.112;40855 B13440.88;35748 B13440.125;36298 B13440.91;36298 B13440.114;36609 B13440.92;42360 B13440.126;42603 B13440.95;42603 B13440.116;42809 B13440.96;42360 B13440.127;42603 B13440.99;42603 B13440.118;42809 B13440.100;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-728795) 33554432, degreeTerms% "11583 1;11585 -1;28947 -1;29537 -2;30259 -1;33862 -1;34245 -2;34624 -1;37509 -1;37727 -2;37827 -1;40571 -1;40727 -2;40855 -1;40391 -1;41677 -2;41855 -1;42360 -1;42603 -2;42809 -1;43083 -1;43162 -2;43301 -1;43383 -1;43421 -2;43485 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11585 B13440.129;28947 B13440.130;29537 B13440.77;29537 B13440.107;30259 B13440.78;33862 B13440.122;34245 B13440.79;34245 B13440.108;34624 B13440.80;37509 B13440.131;37727 B13440.85;37727 B13440.111;37827 B13440.136;40571 B13440.124;40727 B13440.87;40727 B13440.112;40855 B13440.88;40391 B13440.132;41677 B13440.93;41677 B13440.115;41855 B13440.94;42360 B13440.126;42603 B13440.95;42603 B13440.116;42809 B13440.96;43083 B13440.133;43162 B13440.101;43162 B13440.119;43301 B13440.102;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-728795) 33554432, degreeTerms% "11583 1;11585 -1;28947 -1;29537 -2;30259 -1;33862 -1;34245 -2;34624 -1;37509 -1;37727 -2;37827 -1;40571 -1;40727 -2;40855 -1;40391 -1;41677 -2;41855 -1;42360 -1;42603 -2;42809 -1;43083 -1;43162 -2;43301 -1;43383 -1;43421 -2;43485 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-413111) 67108864, degreeTerms% "11583 1;11584 -1;35148 -1;35356 -2;35591 -1;35748 -1;36298 -2;36609 -1;40391 -2;41677 -4;41855 -2;42360 -2;42603 -4;42809 -2;43083 -1;43162 -2;43301 -1;43383 -1;43421 -2;43485 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11584 B13440.72;35148 B13440.134;35356 B13440.89;35356 B13440.113;35591 B13440.90;35748 B13440.125;36298 B13440.91;36298 B13440.114;36609 B13440.92;40391 B13440.132;41677 B13440.93;41677 B13440.115;41855 B13440.94;42360 B13440.126;42603 B13440.95;42603 B13440.116;42809 B13440.96;40391 B13440.135;41677 B13440.97;41677 B13440.117;41855 B13440.98;42360 B13440.127;42603 B13440.99;42603 B13440.118;42809 B13440.100;43083 B13440.133;43162 B13440.101;43162 B13440.119;43301 B13440.102;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1665829) 33554432, degreeTerms% "11588 1;11594 -1;19825 -1;20776 -1;21323 -1;21494 -1;29538 -1;30260 -1;34246 -1;34625 -1;29540 -1;30261 -1;34248 -1;34626 -1;37728 -1;37828 -1;40729 -1;40857 -1;35358 -1;35594 -1;36297 -1;36612 -1;41679 -1;41857 -1;42606 -1;42812 -1;41680 -1;41858 -1;42607 -1;42813 -1;43165 -1;43304 -1;43422 -1;43486 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11594 B13440.72;19825 B13440.73;20776 B13440.74;21323 B13440.75;21494 B13440.76;29538 B13440.77;30260 B13440.78;34246 B13440.79;34625 B13440.80;29540 B13440.81;30261 B13440.82;34248 B13440.83;34626 B13440.84;37728 B13440.85;37828 B13440.136;40729 B13440.87;40857 B13440.88;35358 B13440.89;35594 B13440.90;36297 B13440.91;36612 B13440.92;41679 B13440.93;41857 B13440.94;42606 B13440.95;42812 B13440.96;41680 B13440.97;41858 B13440.98;42607 B13440.99;42813 B13440.100;43165 B13440.101;43304 B13440.102;43422 B13440.103;43486 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-41845) 1048576, degreeTerms% "11588 1;11593 -1;19841 -1;20776 -1;21343 -1;21494 -1;29560 -1;30260 -1;34272 -1;34625 -1;29562 -1;30261 -1;34274 -1;34626 -1;37743 -1;37828 -1;40747 -1;40857 -1;35383 -1;35594 -1;36332 -1;36612 -1;41709 -1;41857 -1;42640 -1;42812 -1;41710 -1;41858 -1;42641 -1;42813 -1;43183 -1;43304 -1;43433 -1;43486 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11593 B13440.72;19841 B13440.105;20776 B13440.74;21343 B13440.106;21494 B13440.76;29560 B13440.107;30260 B13440.78;34272 B13440.108;34625 B13440.80;29562 B13440.109;30261 B13440.82;34274 B13440.110;34626 B13440.84;37743 B13440.111;37828 B13440.136;40747 B13440.112;40857 B13440.88;35383 B13440.113;35594 B13440.90;36332 B13440.114;36612 B13440.92;41709 B13440.115;41857 B13440.94;42640 B13440.116;42812 B13440.96;41710 B13440.117;41858 B13440.98;42641 B13440.118;42813 B13440.100;43183 B13440.119;43304 B13440.102;43433 B13440.120;43486 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1036769) 67108864, degreeTerms% "11588 1;11592 -1;20870 -1;21323 -1;21343 -1;21494 -1;33863 -1;34246 -1;34272 -1;34625 -1;33865 -1;34248 -1;34274 -1;34626 -1;40573 -1;40729 -1;40747 -1;40857 -1;35742 -1;36297 -1;36332 -1;36612 -1;42363 -1;42606 -1;42640 -1;42812 -1;42364 -1;42607 -1;42641 -1;42813 -1;43384 -1;43422 -1;43433 -1;43486 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11592 B13440.72;20870 B13440.121;21323 B13440.75;21343 B13440.106;21494 B13440.76;33863 B13440.122;34246 B13440.79;34272 B13440.108;34625 B13440.80;33865 B13440.123;34248 B13440.83;34274 B13440.110;34626 B13440.84;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;35742 B13440.125;36297 B13440.91;36332 B13440.114;36612 B13440.92;42363 B13440.126;42606 B13440.95;42640 B13440.116;42812 B13440.96;42364 B13440.127;42607 B13440.99;42641 B13440.118;42813 B13440.100;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13552
end
