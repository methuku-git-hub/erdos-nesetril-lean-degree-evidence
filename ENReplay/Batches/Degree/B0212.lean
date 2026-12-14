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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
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
public import ENReplay.Keys.P067

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-46123) 4194304, degreeTerms% "11588 1;11591 -1;28948 -1;29538 -1;29560 -1;30260 -1;33863 -1;34246 -1;34272 -1;34625 -1;37507 -1;37728 -1;37743 -1;37828 -1;40573 -1;40729 -1;40747 -1;40857 -1;40368 -1;41679 -1;41709 -1;41857 -1;42363 -1;42606 -1;42640 -1;42812 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;43422 -1;43433 -1;43486 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11591 B13440.72;28948 B13440.130;29538 B13440.77;29560 B13440.107;30260 B13440.78;33863 B13440.122;34246 B13440.79;34272 B13440.108;34625 B13440.80;37507 B13440.149;37728 B13440.85;37743 B13440.111;37828 B13440.136;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;40368 B13440.132;41679 B13440.93;41709 B13440.115;41857 B13440.94;42363 B13440.126;42606 B13440.95;42640 B13440.116;42812 B13440.96;43073 B13440.150;43165 B13440.101;43183 B13440.119;43304 B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-459111) 33554432, degreeTerms% "11588 1;11590 -1;28950 -1;29540 -1;29562 -1;30261 -1;33865 -1;34248 -1;34274 -1;34626 -1;37507 -1;37728 -1;37743 -1;37828 -1;40573 -1;40729 -1;40747 -1;40857 -1;40393 -1;41680 -1;41710 -1;41858 -1;42364 -1;42607 -1;42641 -1;42813 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;43422 -1;43433 -1;43486 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11590 B13440.72;28950 B13440.137;29540 B13440.81;29562 B13440.109;30261 B13440.82;33865 B13440.123;34248 B13440.83;34274 B13440.110;34626 B13440.84;37507 B13440.149;37728 B13440.85;37743 B13440.111;37828 B13440.136;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;40393 B13440.135;41680 B13440.97;41710 B13440.117;41858 B13440.98;42364 B13440.127;42607 B13440.99;42641 B13440.118;42813 B13440.100;43073 B13440.150;43165 B13440.101;43183 B13440.119;43304 B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1157835) 67108864, degreeTerms% "11588 1;11589 -1;35150 -1;35358 -1;35383 -1;35594 -1;35742 -1;36297 -1;36332 -1;36612 -1;40368 -1;41679 -1;41709 -1;41857 -1;42363 -1;42606 -1;42640 -1;42812 -1;40393 -1;41680 -1;41710 -1;41858 -1;42364 -1;42607 -1;42641 -1;42813 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;43422 -1;43433 -1;43486 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11589 B13440.72;35150 B13440.134;35358 B13440.89;35383 B13440.113;35594 B13440.90;35742 B13440.125;36297 B13440.91;36332 B13440.114;36612 B13440.92;40368 B13440.132;41679 B13440.93;41709 B13440.115;41857 B13440.94;42363 B13440.126;42606 B13440.95;42640 B13440.116;42812 B13440.96;40393 B13440.135;41680 B13440.97;41710 B13440.117;41858 B13440.98;42364 B13440.127;42607 B13440.99;42641 B13440.118;42813 B13440.100;43073 B13440.150;43165 B13440.101;43183 B13440.119;43304 B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (251589) 67108864, degreeTerms% "11595 1;11600 -1;19842 -1;20777 -1;21338 -1;21495 -1;29563 -1;30262 -1;34276 -1;34628 -1;29568 -1;30264 -1;34283 -1;34632 -1;37745 -1;37829 -1;40752 -1;40860 -1;35390 -1;35603 -1;36330 -1;36625 -1;41718 -1;41861 -1;42655 -1;42819 -1;41722 -1;41865 -1;42659 -1;42823 -1;43191 -1;43312 -1;43434 -1;43487 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11600 B13440.138;19842 B13440.73;20777 B13440.74;21338 B13440.75;21495 B13440.76;29563 B13440.77;30262 B13440.78;34276 B13440.79;34628 B13440.80;29568 B13440.81;30264 B13440.82;34283 B13440.83;34632 B13440.84;37745 B13440.85;37829 B13440.136;40752 B13440.87;40860 B13440.88;35390 B13440.89;35603 B13440.90;36330 B13440.91;36625 B13440.92;41718 B13440.93;41861 B13440.94;42655 B13440.95;42819 B13440.96;41722 B13440.97;41865 B13440.98;42659 B13440.99;42823 B13440.100;43191 B13440.101;43312 B13440.102;43434 B13440.103;43487 B13440.104"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (251589) 67108864, degreeTerms% "11595 1;11600 -1;19842 -1;20777 -1;21338 -1;21495 -1;29563 -1;30262 -1;34276 -1;34628 -1;29568 -1;30264 -1;34283 -1;34632 -1;37745 -1;37829 -1;40752 -1;40860 -1;35390 -1;35603 -1;36330 -1;36625 -1;41718 -1;41861 -1;42655 -1;42819 -1;41722 -1;41865 -1;42659 -1;42823 -1;43191 -1;43312 -1;43434 -1;43487 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (161405) 8388608, degreeTerms% "11595 1;11599 -1;20865 -1;21338 -2;21495 -1;33867 -1;34276 -2;34628 -1;33874 -1;34283 -2;34632 -1;40578 -1;40752 -2;40860 -1;35740 -1;36330 -2;36625 -1;42379 -1;42655 -2;42819 -1;42383 -1;42659 -2;42823 -1;43385 -1;43434 -2;43487 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11599 B13440.72;20865 B13440.121;21338 B13440.75;21338 B13440.106;21495 B13440.76;33867 B13440.122;34276 B13440.79;34276 B13440.108;34628 B13440.80;33874 B13440.123;34283 B13440.83;34283 B13440.110;34632 B13440.84;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;35740 B13440.125;36330 B13440.91;36330 B13440.114;36625 B13440.92;42379 B13440.126;42655 B13440.95;42655 B13440.116;42819 B13440.96;42383 B13440.127;42659 B13440.99;42659 B13440.118;42823 B13440.100;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (25733) 2097152, degreeTerms% "11595 1;11598 -1;28951 -1;29563 -2;30262 -1;33867 -1;34276 -2;34628 -1;37502 -1;37745 -2;37829 -1;40578 -1;40752 -2;40860 -1;40365 -1;41718 -2;41861 -1;42379 -1;42655 -2;42819 -1;43067 -1;43191 -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11598 B13440.72;28951 B13440.130;29563 B13440.77;29563 B13440.107;30262 B13440.78;33867 B13440.122;34276 B13440.79;34276 B13440.108;34628 B13440.80;37502 B13440.149;37745 B13440.85;37745 B13440.111;37829 B13440.136;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;40365 B13440.132;41718 B13440.93;41718 B13440.115;41861 B13440.94;42379 B13440.126;42655 B13440.95;42655 B13440.116;42819 B13440.96;43067 B13440.150;43191 B13440.101;43191 B13440.119;43312 B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (455595) 33554432, degreeTerms% "11595 1;11597 -1;28956 -1;29568 -2;30264 -1;33874 -1;34283 -2;34632 -1;37502 -1;37745 -2;37829 -1;40578 -1;40752 -2;40860 -1;40402 -1;41722 -2;41865 -1;42383 -1;42659 -2;42823 -1;43067 -1;43191 -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11597 B13440.72;28956 B13440.137;29568 B13440.81;29568 B13440.109;30264 B13440.82;33874 B13440.123;34283 B13440.83;34283 B13440.110;34632 B13440.84;37502 B13440.149;37745 B13440.85;37745 B13440.111;37829 B13440.136;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;40402 B13440.135;41722 B13440.97;41722 B13440.117;41865 B13440.98;42383 B13440.127;42659 B13440.99;42659 B13440.118;42823 B13440.100;43067 B13440.150;43191 B13440.101;43191 B13440.119;43312 B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (643713) 67108864, degreeTerms% "11595 1;11596 -1;35159 -1;35390 -2;35603 -1;35740 -1;36330 -2;36625 -1;40365 -1;41718 -2;41861 -1;42379 -1;42655 -2;42819 -1;40402 -1;41722 -2;41865 -1;42383 -1;42659 -2;42823 -1;43067 -1;43191 -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11596 B13440.72;35159 B13440.134;35390 B13440.89;35390 B13440.113;35603 B13440.90;35740 B13440.125;36330 B13440.91;36330 B13440.114;36625 B13440.92;40365 B13440.132;41718 B13440.93;41718 B13440.115;41861 B13440.94;42379 B13440.126;42655 B13440.95;42655 B13440.116;42819 B13440.96;40402 B13440.135;41722 B13440.97;41722 B13440.117;41865 B13440.98;42383 B13440.127;42659 B13440.99;42659 B13440.118;42823 B13440.100;43067 B13440.150;43191 B13440.101;43191 B13440.119;43312 B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-818273) 67108864, degreeTerms% "11601 1;11605 -1;19843 -1;20778 -1;21339 -1;21496 -1;29565 -2;30263 -2;34278 -2;34630 -2;37747 -1;37830 -1;40753 -1;40861 -1;35391 -1;35604 -1;36331 -1;36626 -1;41719 -2;41862 -2;42656 -2;42820 -2;43192 -1;43313 -1;43435 -1;43488 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11605 B13440.138;19843 B13440.73;20778 B13440.74;21339 B13440.75;21496 B13440.76;29565 B13440.77;30263 B13440.78;34278 B13440.79;34630 B13440.80;29565 B13440.81;30263 B13440.82;34278 B13440.83;34630 B13440.84;37747 B13440.85;37830 B13440.86;40753 B13440.87;40861 B13440.88;35391 B13440.89;35604 B13440.90;36331 B13440.91;36626 B13440.92;41719 B13440.93;41862 B13440.94;42656 B13440.95;42820 B13440.96;41719 B13440.97;41862 B13440.98;42656 B13440.99;42820 B13440.100;43192 B13440.101;43313 B13440.102;43435 B13440.103;43488 B13440.104"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-818273) 67108864, degreeTerms% "11601 1;11605 -1;19843 -1;20778 -1;21339 -1;21496 -1;29565 -2;30263 -2;34278 -2;34630 -2;37747 -1;37830 -1;40753 -1;40861 -1;35391 -1;35604 -1;36331 -1;36626 -1;41719 -2;41862 -2;42656 -2;42820 -2;43192 -1;43313 -1;43435 -1;43488 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1029) 524288, degreeTerms% "11601 1;11604 -1;20866 -1;21339 -2;21496 -1;33869 -2;34278 -4;34630 -2;40579 -1;40753 -2;40861 -1;35741 -1;36331 -2;36626 -1;42380 -2;42656 -4;42820 -2;43386 -1;43435 -2;43488 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11604 B13440.72;20866 B13440.121;21339 B13440.75;21339 B13440.106;21496 B13440.76;33869 B13440.122;34278 B13440.79;34278 B13440.108;34630 B13440.80;33869 B13440.123;34278 B13440.83;34278 B13440.110;34630 B13440.84;40579 B13440.124;40753 B13440.87;40753 B13440.112;40861 B13440.88;35741 B13440.125;36331 B13440.91;36331 B13440.114;36626 B13440.92;42380 B13440.126;42656 B13440.95;42656 B13440.116;42820 B13440.96;42380 B13440.127;42656 B13440.99;42656 B13440.118;42820 B13440.100;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-36599) 67108864, degreeTerms% "11601 1;11603 -1;28953 -1;29565 -2;30263 -1;33869 -1;34278 -2;34630 -1;37504 -1;37747 -2;37830 -1;40579 -1;40753 -2;40861 -1;40370 -1;41719 -2;41862 -1;42380 -1;42656 -2;42820 -1;43070 -1;43192 -2;43313 -1;43386 -1;43435 -2;43488 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11603 B13440.129;28953 B13440.130;29565 B13440.77;29565 B13440.107;30263 B13440.78;33869 B13440.122;34278 B13440.79;34278 B13440.108;34630 B13440.80;37504 B13440.149;37747 B13440.85;37747 B13440.111;37830 B13440.86;40579 B13440.124;40753 B13440.87;40753 B13440.112;40861 B13440.88;40370 B13440.132;41719 B13440.93;41719 B13440.115;41862 B13440.94;42380 B13440.126;42656 B13440.95;42656 B13440.116;42820 B13440.96;43070 B13440.150;43192 B13440.101;43192 B13440.119;43313 B13440.102;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-36599) 67108864, degreeTerms% "11601 1;11603 -1;28953 -1;29565 -2;30263 -1;33869 -1;34278 -2;34630 -1;37504 -1;37747 -2;37830 -1;40579 -1;40753 -2;40861 -1;40370 -1;41719 -2;41862 -1;42380 -1;42656 -2;42820 -1;43070 -1;43192 -2;43313 -1;43386 -1;43435 -2;43488 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-227457) 67108864, degreeTerms% "11601 1;11602 -1;35160 -1;35391 -2;35604 -1;35741 -1;36331 -2;36626 -1;40370 -2;41719 -4;41862 -2;42380 -2;42656 -4;42820 -2;43070 -1;43192 -2;43313 -1;43386 -1;43435 -2;43488 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11602 B13440.72;35160 B13440.134;35391 B13440.89;35391 B13440.113;35604 B13440.90;35741 B13440.125;36331 B13440.91;36331 B13440.114;36626 B13440.92;40370 B13440.132;41719 B13440.93;41719 B13440.115;41862 B13440.94;42380 B13440.126;42656 B13440.95;42656 B13440.116;42820 B13440.96;40370 B13440.135;41719 B13440.97;41719 B13440.117;41862 B13440.98;42380 B13440.127;42656 B13440.99;42656 B13440.118;42820 B13440.100;43070 B13440.150;43192 B13440.101;43192 B13440.119;43313 B13440.102;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-589105) 33554432, degreeTerms% "11606 1;11610 -1;19844 -1;20779 -1;21351 -1;21497 -1;29569 -2;30266 -2;34286 -2;34635 -2;37751 -1;37832 -1;40758 -1;40864 -1;35394 -1;35607 -1;36343 -1;36629 -1;41728 -2;41867 -2;42665 -2;42825 -2;43193 -1;43314 -1;43436 -1;43489 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11610 B13440.172;19844 B13440.173;20779 B13440.174;21351 B13440.175;21497 B13440.176;29569 B13440.177;30266 B13440.178;34286 B13440.179;34635 B13440.180;29569 B13440.181;30266 B13440.182;34286 B13440.183;34635 B13440.184;37751 B13440.185;37832 B13440.186;40758 B13440.187;40864 B13440.188;35394 B13440.189;35607 B13440.190;36343 B13440.191;36629 B13440.192;41728 B13440.193;41867 B13440.194;42665 B13440.195;42825 B13440.196;41728 B13440.197;41867 B13440.198;42665 B13440.199;42825 B13440.200;43193 B13440.201;43314 B13440.202;43436 B13440.203;43489 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-589105) 33554432, degreeTerms% "11606 1;11610 -1;19844 -1;20779 -1;21351 -1;21497 -1;29569 -2;30266 -2;34286 -2;34635 -2;37751 -1;37832 -1;40758 -1;40864 -1;35394 -1;35607 -1;36343 -1;36629 -1;41728 -2;41867 -2;42665 -2;42825 -2;43193 -1;43314 -1;43436 -1;43489 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11610 B13440.172;19844 B13440.173;20779 B13440.174;21351 B13440.175;21497 B13440.176;29569 B13440.177;30266 B13440.178;34286 B13440.179;34635 B13440.180;29569 B13440.181;30266 B13440.182;34286 B13440.183;34635 B13440.184;37751 B13440.185;37832 B13440.186;40758 B13440.187;40864 B13440.188;35394 B13440.189;35607 B13440.190;36343 B13440.191;36629 B13440.192;41728 B13440.193;41867 B13440.194;42665 B13440.195;42825 B13440.196;41728 B13440.197;41867 B13440.198;42665 B13440.199;42825 B13440.200;43193 B13440.201;43314 B13440.202;43436 B13440.203;43489 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-841421) 33554432, degreeTerms% "11606 1;11609 -1;21015 -1;21351 -2;21497 -1;33877 -2;34286 -4;34635 -2;40584 -1;40758 -2;40864 -1;35983 -1;36343 -2;36629 -1;42389 -2;42665 -4;42825 -2;43387 -1;43436 -2;43489 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11609 B13440.205;21015 B13440.206;21351 B13440.175;21351 B13440.207;21497 B13440.176;33877 B13440.208;34286 B13440.179;34286 B13440.209;34635 B13440.180;33877 B13440.210;34286 B13440.183;34286 B13440.211;34635 B13440.184;40584 B13440.212;40758 B13440.187;40758 B13440.213;40864 B13440.188;35983 B13440.214;36343 B13440.191;36343 B13440.215;36629 B13440.192;42389 B13440.216;42665 B13440.195;42665 B13440.217;42825 B13440.196;42389 B13440.218;42665 B13440.199;42665 B13440.219;42825 B13440.200;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1181953) 67108864, degreeTerms% "11606 1;11608 -1;28957 -1;29569 -2;30266 -1;33877 -1;34286 -2;34635 -1;37511 -1;37751 -2;37832 -1;40584 -1;40758 -2;40864 -1;41491 -1;41728 -2;41867 -1;42389 -1;42665 -2;42825 -1;43087 -1;43193 -2;43314 -1;43387 -1;43436 -2;43489 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11608 B13440.222;28957 B13440.223;29569 B13440.177;29569 B13440.224;30266 B13440.178;33877 B13440.208;34286 B13440.179;34286 B13440.209;34635 B13440.180;37511 B13440.225;37751 B13440.185;37751 B13440.226;37832 B13440.186;40584 B13440.212;40758 B13440.187;40758 B13440.213;40864 B13440.188;41491 B13440.227;41728 B13440.193;41728 B13440.228;41867 B13440.194;42389 B13440.216;42665 B13440.195;42665 B13440.217;42825 B13440.196;43087 B13440.229;43193 B13440.201;43193 B13440.230;43314 B13440.202;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1181953) 67108864, degreeTerms% "11606 1;11608 -1;28957 -1;29569 -2;30266 -1;33877 -1;34286 -2;34635 -1;37511 -1;37751 -2;37832 -1;40584 -1;40758 -2;40864 -1;41491 -1;41728 -2;41867 -1;42389 -1;42665 -2;42825 -1;43087 -1;43193 -2;43314 -1;43387 -1;43436 -2;43489 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-149991) 8388608, degreeTerms% "11606 1;11607 -1;35163 -1;35394 -2;35607 -1;35983 -1;36343 -2;36629 -1;41491 -2;41728 -4;41867 -2;42389 -2;42665 -4;42825 -2;43087 -1;43193 -2;43314 -1;43387 -1;43436 -2;43489 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11607 B13440.205;35163 B13440.231;35394 B13440.189;35394 B13440.232;35607 B13440.190;35983 B13440.214;36343 B13440.191;36343 B13440.215;36629 B13440.192;41491 B13440.227;41728 B13440.193;41728 B13440.228;41867 B13440.194;42389 B13440.216;42665 B13440.195;42665 B13440.217;42825 B13440.196;41491 B13440.233;41728 B13440.197;41728 B13440.234;41867 B13440.198;42389 B13440.218;42665 B13440.199;42665 B13440.219;42825 B13440.200;43087 B13440.229;43193 B13440.201;43193 B13440.230;43314 B13440.202;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-428229) 16777216, degreeTerms% "11611 1;11616 -1;19845 -1;20780 -1;21352 -1;21498 -1;29571 -2;30267 -2;34287 -2;34636 -2;37753 -1;37833 -1;40759 -1;40865 -1;35395 -1;35608 -1;36344 -1;36630 -1;41729 -2;41868 -2;42666 -2;42826 -2;43195 -1;43316 -1;43438 -1;43491 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11616 B13440.205;19845 B13440.173;20780 B13440.174;21352 B13440.175;21498 B13440.176;29571 B13440.177;30267 B13440.178;34287 B13440.179;34636 B13440.180;29571 B13440.181;30267 B13440.182;34287 B13440.183;34636 B13440.184;37753 B13440.185;37833 B13440.235;40759 B13440.187;40865 B13440.188;35395 B13440.189;35608 B13440.190;36344 B13440.191;36630 B13440.192;41729 B13440.193;41868 B13440.194;42666 B13440.195;42826 B13440.196;41729 B13440.197;41868 B13440.198;42666 B13440.199;42826 B13440.200;43195 B13440.201;43316 B13440.202;43438 B13440.203;43491 B13440.204"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1469809) 67108864, degreeTerms% "11611 1;11615 -1;19849 -1;20780 -1;21356 -1;21498 -1;29576 -2;30267 -2;34292 -2;34636 -2;37757 -1;37833 -1;40763 -1;40865 -1;35399 -1;35608 -1;36348 -1;36630 -1;41734 -2;41868 -2;42671 -2;42826 -2;43198 -1;43316 -1;43441 -1;43491 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11615 B13440.205;19849 B13440.236;20780 B13440.174;21356 B13440.207;21498 B13440.176;29576 B13440.224;30267 B13440.178;34292 B13440.209;34636 B13440.180;29576 B13440.237;30267 B13440.182;34292 B13440.211;34636 B13440.184;37757 B13440.226;37833 B13440.235;40763 B13440.213;40865 B13440.188;35399 B13440.232;35608 B13440.190;36348 B13440.215;36630 B13440.192;41734 B13440.228;41868 B13440.194;42671 B13440.217;42826 B13440.196;41734 B13440.234;41868 B13440.198;42671 B13440.219;42826 B13440.200;43198 B13440.230;43316 B13440.202;43441 B13440.221;43491 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1844873) 67108864, degreeTerms% "11611 1;11614 -1;20999 -1;21352 -1;21356 -1;21498 -1;33878 -2;34287 -2;34292 -2;34636 -2;40585 -1;40759 -1;40763 -1;40865 -1;35964 -1;36344 -1;36348 -1;36630 -1;42390 -2;42666 -2;42671 -2;42826 -2;43388 -1;43438 -1;43441 -1;43491 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11614 B13440.205;20999 B13440.206;21352 B13440.175;21356 B13440.207;21498 B13440.176;33878 B13440.208;34287 B13440.179;34292 B13440.209;34636 B13440.180;33878 B13440.210;34287 B13440.183;34292 B13440.211;34636 B13440.184;40585 B13440.212;40759 B13440.187;40763 B13440.213;40865 B13440.188;35964 B13440.214;36344 B13440.191;36348 B13440.215;36630 B13440.192;42390 B13440.216;42666 B13440.195;42671 B13440.217;42826 B13440.196;42390 B13440.218;42666 B13440.199;42671 B13440.219;42826 B13440.200;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1565459) 67108864, degreeTerms% "11611 1;11613 -1;28959 -1;29571 -1;29576 -1;30267 -1;33878 -1;34287 -1;34292 -1;34636 -1;37513 -1;37753 -1;37757 -1;37833 -1;40585 -1;40759 -1;40763 -1;40865 -1;41492 -1;41729 -1;41734 -1;41868 -1;42390 -1;42666 -1;42671 -1;42826 -1;43088 -1;43195 -1;43198 -1;43316 -1;43388 -1;43438 -1;43441 -1;43491 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11613 B13440.222;28959 B13440.223;29571 B13440.177;29576 B13440.224;30267 B13440.178;33878 B13440.208;34287 B13440.179;34292 B13440.209;34636 B13440.180;37513 B13440.225;37753 B13440.185;37757 B13440.226;37833 B13440.235;40585 B13440.212;40759 B13440.187;40763 B13440.213;40865 B13440.188;41492 B13440.227;41729 B13440.193;41734 B13440.228;41868 B13440.194;42390 B13440.216;42666 B13440.195;42671 B13440.217;42826 B13440.196;43088 B13440.229;43195 B13440.201;43198 B13440.230;43316 B13440.202;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1565459) 67108864, degreeTerms% "11611 1;11613 -1;28959 -1;29571 -1;29576 -1;30267 -1;33878 -1;34287 -1;34292 -1;34636 -1;37513 -1;37753 -1;37757 -1;37833 -1;40585 -1;40759 -1;40763 -1;40865 -1;41492 -1;41729 -1;41734 -1;41868 -1;42390 -1;42666 -1;42671 -1;42826 -1;43088 -1;43195 -1;43198 -1;43316 -1;43388 -1;43438 -1;43441 -1;43491 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-425805) 16777216, degreeTerms% "11611 1;11612 -1;35164 -1;35395 -1;35399 -1;35608 -1;35964 -1;36344 -1;36348 -1;36630 -1;41492 -2;41729 -2;41734 -2;41868 -2;42390 -2;42666 -2;42671 -2;42826 -2;43088 -1;43195 -1;43198 -1;43316 -1;43388 -1;43438 -1;43441 -1;43491 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11612 B13440.205;35164 B13440.231;35395 B13440.189;35399 B13440.232;35608 B13440.190;35964 B13440.214;36344 B13440.191;36348 B13440.215;36630 B13440.192;41492 B13440.227;41729 B13440.193;41734 B13440.228;41868 B13440.194;42390 B13440.216;42666 B13440.195;42671 B13440.217;42826 B13440.196;41492 B13440.233;41729 B13440.197;41734 B13440.234;41868 B13440.198;42390 B13440.218;42666 B13440.199;42671 B13440.219;42826 B13440.200;43088 B13440.229;43195 B13440.201;43198 B13440.230;43316 B13440.202;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-578507) 67108864, degreeTerms% "11617 1;11623 -1;19846 -1;20781 -1;21353 -1;21499 -1;29570 -1;30267 -1;34288 -1;34637 -1;29572 -1;30268 -1;34290 -1;34638 -1;37752 -1;37833 -1;40761 -1;40866 -1;35398 -1;35610 -1;36347 -1;36633 -1;41731 -1;41869 -1;42668 -1;42827 -1;41733 -1;41870 -1;42670 -1;42828 -1;43196 -1;43317 -1;43439 -1;43492 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11623 B13440.205;19846 B13440.173;20781 B13440.174;21353 B13440.175;21499 B13440.176;29570 B13440.177;30267 B13440.238;34288 B13440.179;34637 B13440.180;29572 B13440.181;30268 B13440.239;34290 B13440.183;34638 B13440.184;37752 B13440.185;37833 B13440.186;40761 B13440.187;40866 B13440.188;35398 B13440.189;35610 B13440.190;36347 B13440.191;36633 B13440.192;41731 B13440.193;41869 B13440.194;42668 B13440.195;42827 B13440.196;41733 B13440.197;41870 B13440.240;42670 B13440.199;42828 B13440.241;43196 B13440.201;43317 B13440.202;43439 B13440.203;43492 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-438273) 67108864, degreeTerms% "11617 1;11622 -1;19850 -1;20781 -1;21357 -1;21499 -1;29575 -1;30267 -1;34293 -1;34637 -1;29577 -1;30268 -1;34294 -1;34638 -1;37756 -1;37833 -1;40764 -1;40866 -1;35401 -1;35610 -1;36350 -1;36633 -1;41735 -1;41869 -1;42672 -1;42827 -1;41737 -1;41870 -1;42674 -1;42828 -1;43199 -1;43317 -1;43442 -1;43492 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11622 B13440.205;19850 B13440.236;20781 B13440.174;21357 B13440.207;21499 B13440.176;29575 B13440.224;30267 B13440.238;34293 B13440.209;34637 B13440.180;29577 B13440.237;30268 B13440.239;34294 B13440.211;34638 B13440.184;37756 B13440.226;37833 B13440.186;40764 B13440.213;40866 B13440.188;35401 B13440.232;35610 B13440.190;36350 B13440.215;36633 B13440.192;41735 B13440.228;41869 B13440.194;42672 B13440.217;42827 B13440.196;41737 B13440.234;41870 B13440.240;42674 B13440.219;42828 B13440.241;43199 B13440.230;43317 B13440.202;43442 B13440.221;43492 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-860995) 67108864, degreeTerms% "11617 1;11621 -1;21016 -1;21353 -1;21357 -1;21499 -1;33879 -1;34288 -1;34293 -1;34637 -1;33880 -1;34290 -1;34294 -1;34638 -1;40586 -1;40761 -1;40764 -1;40866 -1;35985 -1;36347 -1;36350 -1;36633 -1;42391 -1;42668 -1;42672 -1;42827 -1;42393 -1;42670 -1;42674 -1;42828 -1;43389 -1;43439 -1;43442 -1;43492 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11621 B13440.205;21016 B13440.206;21353 B13440.175;21357 B13440.207;21499 B13440.176;33879 B13440.208;34288 B13440.179;34293 B13440.209;34637 B13440.180;33880 B13440.210;34290 B13440.183;34294 B13440.211;34638 B13440.184;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B13440.188;35985 B13440.214;36347 B13440.191;36350 B13440.215;36633 B13440.192;42391 B13440.216;42668 B13440.195;42672 B13440.217;42827 B13440.196;42393 B13440.218;42670 B13440.199;42674 B13440.219;42828 B13440.241;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-743933) 67108864, degreeTerms% "11617 1;11620 -1;28958 -1;29570 -1;29575 -1;30267 -1;33879 -1;34288 -1;34293 -1;34637 -1;37512 -1;37752 -1;37756 -1;37833 -1;40586 -1;40761 -1;40764 -1;40866 -1;41493 -1;41731 -1;41735 -1;41869 -1;42391 -1;42668 -1;42672 -1;42827 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43439 -1;43442 -1;43492 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11620 B13440.205;28958 B13440.223;29570 B13440.177;29575 B13440.224;30267 B13440.238;33879 B13440.208;34288 B13440.179;34293 B13440.209;34637 B13440.180;37512 B13440.225;37752 B13440.185;37756 B13440.226;37833 B13440.186;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B13440.188;41493 B13440.227;41731 B13440.193;41735 B13440.228;41869 B13440.194;42391 B13440.216;42668 B13440.195;42672 B13440.217;42827 B13440.196;43089 B13440.229;43196 B13440.201;43199 B13440.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-416983) 33554432, degreeTerms% "11617 1;11619 -1;28960 -1;29572 -1;29577 -1;30268 -1;33880 -1;34290 -1;34294 -1;34638 -1;37512 -1;37752 -1;37756 -1;37833 -1;40586 -1;40761 -1;40764 -1;40866 -1;41495 -1;41733 -1;41737 -1;41870 -1;42393 -1;42670 -1;42674 -1;42828 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43439 -1;43442 -1;43492 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11619 B13440.205;28960 B13440.242;29572 B13440.181;29577 B13440.237;30268 B13440.239;33880 B13440.210;34290 B13440.183;34294 B13440.211;34638 B13440.184;37512 B13440.225;37752 B13440.185;37756 B13440.226;37833 B13440.186;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B13440.188;41495 B13440.233;41733 B13440.197;41737 B13440.234;41870 B13440.240;42393 B13440.218;42670 B13440.199;42674 B13440.219;42828 B13440.241;43089 B13440.229;43196 B13440.201;43199 B13440.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-826277) 67108864, degreeTerms% "11617 1;11618 -1;35166 -1;35398 -1;35401 -1;35610 -1;35985 -1;36347 -1;36350 -1;36633 -1;41493 -1;41731 -1;41735 -1;41869 -1;42391 -1;42668 -1;42672 -1;42827 -1;41495 -1;41733 -1;41737 -1;41870 -1;42393 -1;42670 -1;42674 -1;42828 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43439 -1;43442 -1;43492 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11618 B13440.205;35166 B13440.231;35398 B13440.189;35401 B13440.232;35610 B13440.190;35985 B13440.214;36347 B13440.191;36350 B13440.215;36633 B13440.192;41493 B13440.227;41731 B13440.193;41735 B13440.228;41869 B13440.194;42391 B13440.216;42668 B13440.195;42672 B13440.217;42827 B13440.196;41495 B13440.233;41733 B13440.197;41737 B13440.234;41870 B13440.240;42393 B13440.218;42670 B13440.199;42674 B13440.219;42828 B13440.241;43089 B13440.229;43196 B13440.201;43199 B13440.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-530735) 67108864, degreeTerms% "11624 1;11629 -1;19847 -1;20782 -1;21355 -1;21500 -1;29574 -2;30269 -2;34291 -2;34639 -2;37755 -1;37834 -1;40762 -1;40867 -1;35396 -1;35609 -1;36346 -1;36632 -1;41732 -2;41870 -2;42669 -2;42828 -2;43197 -1;43318 -1;43440 -1;43493 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11629 B13440.205;19847 B13440.173;20782 B13440.174;21355 B13440.175;21500 B13440.176;29574 B13440.177;30269 B13440.178;34291 B13440.179;34639 B13440.180;29574 B13440.181;30269 B13440.182;34291 B13440.183;34639 B13440.184;37755 B13440.185;37834 B13440.186;40762 B13440.187;40867 B13440.188;35396 B13440.189;35609 B13440.190;36346 B13440.191;36632 B13440.192;41732 B13440.193;41870 B13440.194;42669 B13440.195;42828 B13440.196;41732 B13440.197;41870 B13440.198;42669 B13440.199;42828 B13440.200;43197 B13440.201;43318 B13440.202;43440 B13440.203;43493 B13440.204"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-620565) 67108864, degreeTerms% "11624 1;11628 -1;19851 -1;20782 -1;21358 -1;21500 -1;29578 -2;30269 -2;34295 -2;34639 -2;37758 -1;37834 -1;40765 -1;40867 -1;35400 -1;35609 -1;36349 -1;36632 -1;41736 -2;41870 -2;42673 -2;42828 -2;43200 -1;43318 -1;43443 -1;43493 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11628 B13440.205;19851 B13440.236;20782 B13440.174;21358 B13440.207;21500 B13440.176;29578 B13440.224;30269 B13440.178;34295 B13440.209;34639 B13440.180;29578 B13440.237;30269 B13440.182;34295 B13440.211;34639 B13440.184;37758 B13440.226;37834 B13440.186;40765 B13440.213;40867 B13440.188;35400 B13440.232;35609 B13440.190;36349 B13440.215;36632 B13440.192;41736 B13440.228;41870 B13440.194;42673 B13440.217;42828 B13440.196;41736 B13440.234;41870 B13440.198;42673 B13440.219;42828 B13440.200;43200 B13440.230;43318 B13440.202;43443 B13440.221;43493 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-851043) 67108864, degreeTerms% "11624 1;11627 -1;21017 -1;21355 -1;21358 -1;21500 -1;33881 -2;34291 -2;34295 -2;34639 -2;40587 -1;40762 -1;40765 -1;40867 -1;35984 -1;36346 -1;36349 -1;36632 -1;42392 -2;42669 -2;42673 -2;42828 -2;43390 -1;43440 -1;43443 -1;43493 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11627 B13440.205;21017 B13440.206;21355 B13440.175;21358 B13440.207;21500 B13440.176;33881 B13440.208;34291 B13440.179;34295 B13440.209;34639 B13440.180;33881 B13440.210;34291 B13440.183;34295 B13440.211;34639 B13440.184;40587 B13440.212;40762 B13440.187;40765 B13440.213;40867 B13440.188;35984 B13440.214;36346 B13440.191;36349 B13440.215;36632 B13440.192;42392 B13440.216;42669 B13440.195;42673 B13440.217;42828 B13440.196;42392 B13440.218;42669 B13440.199;42673 B13440.219;42828 B13440.200;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-72039) 16777216, degreeTerms% "11624 1;11626 -1;28961 -1;29574 -1;29578 -1;30269 -1;33881 -1;34291 -1;34295 -1;34639 -1;37514 -1;37755 -1;37758 -1;37834 -1;40587 -1;40762 -1;40765 -1;40867 -1;41494 -1;41732 -1;41736 -1;41870 -1;42392 -1;42669 -1;42673 -1;42828 -1;43090 -1;43197 -1;43200 -1;43318 -1;43390 -1;43440 -1;43443 -1;43493 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11626 B13440.222;28961 B13440.223;29574 B13440.177;29578 B13440.224;30269 B13440.178;33881 B13440.208;34291 B13440.179;34295 B13440.209;34639 B13440.180;37514 B13440.225;37755 B13440.185;37758 B13440.226;37834 B13440.186;40587 B13440.212;40762 B13440.187;40765 B13440.213;40867 B13440.188;41494 B13440.227;41732 B13440.193;41736 B13440.228;41870 B13440.194;42392 B13440.216;42669 B13440.195;42673 B13440.217;42828 B13440.196;43090 B13440.229;43197 B13440.201;43200 B13440.230;43318 B13440.202;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-72039) 16777216, degreeTerms% "11624 1;11626 -1;28961 -1;29574 -1;29578 -1;30269 -1;33881 -1;34291 -1;34295 -1;34639 -1;37514 -1;37755 -1;37758 -1;37834 -1;40587 -1;40762 -1;40765 -1;40867 -1;41494 -1;41732 -1;41736 -1;41870 -1;42392 -1;42669 -1;42673 -1;42828 -1;43090 -1;43197 -1;43200 -1;43318 -1;43390 -1;43440 -1;43443 -1;43493 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-629633) 67108864, degreeTerms% "11624 1;11625 -1;35165 -1;35396 -1;35400 -1;35609 -1;35984 -1;36346 -1;36349 -1;36632 -1;41494 -2;41732 -2;41736 -2;41870 -2;42392 -2;42669 -2;42673 -2;42828 -2;43090 -1;43197 -1;43200 -1;43318 -1;43390 -1;43440 -1;43443 -1;43493 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11625 B13440.205;35165 B13440.231;35396 B13440.189;35400 B13440.232;35609 B13440.190;35984 B13440.214;36346 B13440.191;36349 B13440.215;36632 B13440.192;41494 B13440.227;41732 B13440.193;41736 B13440.228;41870 B13440.194;42392 B13440.216;42669 B13440.195;42673 B13440.217;42828 B13440.196;41494 B13440.233;41732 B13440.197;41736 B13440.234;41870 B13440.198;42392 B13440.218;42669 B13440.199;42673 B13440.219;42828 B13440.200;43090 B13440.229;43197 B13440.201;43200 B13440.230;43318 B13440.202;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-159457) 16777216, degreeTerms% "11630 1;11635 -1;19852 -1;20783 -1;21359 -1;21501 -1;29579 -1;30270 -1;34296 -1;34640 -1;29581 -1;30271 -1;34298 -1;34641 -1;37759 -1;37835 -1;40767 -1;40869 -1;35402 -1;35611 -1;36352 -1;36635 -1;41738 -1;41871 -1;42676 -1;42830 -1;41739 -1;41872 -1;42677 -1;42831 -1;43203 -1;43321 -1;43447 -1;43497 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11635 B13440.172;19852 B13440.173;20783 B13440.174;21359 B13440.175;21501 B13440.176;29579 B13440.177;30270 B13440.178;34296 B13440.179;34640 B13440.180;29581 B13440.181;30271 B13440.182;34298 B13440.183;34641 B13440.184;37759 B13440.185;37835 B13440.186;40767 B13440.187;40869 B13440.188;35402 B13440.189;35611 B13440.190;36352 B13440.191;36635 B13440.192;41738 B13440.193;41871 B13440.194;42676 B13440.195;42830 B13440.196;41739 B13440.197;41872 B13440.198;42677 B13440.199;42831 B13440.200;43203 B13440.201;43321 B13440.202;43447 B13440.203;43497 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-159457) 16777216, degreeTerms% "11630 1;11635 -1;19852 -1;20783 -1;21359 -1;21501 -1;29579 -1;30270 -1;34296 -1;34640 -1;29581 -1;30271 -1;34298 -1;34641 -1;37759 -1;37835 -1;40767 -1;40869 -1;35402 -1;35611 -1;36352 -1;36635 -1;41738 -1;41871 -1;42676 -1;42830 -1;41739 -1;41872 -1;42677 -1;42831 -1;43203 -1;43321 -1;43447 -1;43497 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6947) 2097152, degreeTerms% "11630 1;11634 -1;21007 -1;21359 -2;21501 -1;33882 -1;34296 -2;34640 -1;33884 -1;34298 -2;34641 -1;40589 -1;40767 -2;40869 -1;35978 -1;36352 -2;36635 -1;42395 -1;42676 -2;42830 -1;42396 -1;42677 -2;42831 -1;43394 -1;43447 -2;43497 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11634 B13440.205;21007 B13440.206;21359 B13440.175;21359 B13440.207;21501 B13440.176;33882 B13440.208;34296 B13440.179;34296 B13440.209;34640 B13440.180;33884 B13440.210;34298 B13440.183;34298 B13440.211;34641 B13440.184;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B13440.188;35978 B13440.214;36352 B13440.191;36352 B13440.215;36635 B13440.192;42395 B13440.216;42676 B13440.195;42676 B13440.217;42830 B13440.196;42396 B13440.218;42677 B13440.199;42677 B13440.219;42831 B13440.200;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-875555) 67108864, degreeTerms% "11630 1;11633 -1;28962 -1;29579 -2;30270 -1;33882 -1;34296 -2;34640 -1;37515 -1;37759 -2;37835 -1;40589 -1;40767 -2;40869 -1;41496 -1;41738 -2;41871 -1;42395 -1;42676 -2;42830 -1;43093 -1;43203 -2;43321 -1;43394 -1;43447 -2;43497 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11633 B13440.205;28962 B13440.223;29579 B13440.177;29579 B13440.224;30270 B13440.178;33882 B13440.208;34296 B13440.179;34296 B13440.209;34640 B13440.180;37515 B13440.225;37759 B13440.185;37759 B13440.226;37835 B13440.186;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B13440.188;41496 B13440.227;41738 B13440.193;41738 B13440.228;41871 B13440.194;42395 B13440.216;42676 B13440.195;42676 B13440.217;42830 B13440.196;43093 B13440.229;43203 B13440.201;43203 B13440.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-392617) 67108864, degreeTerms% "11630 1;11632 -1;28964 -1;29581 -2;30271 -1;33884 -1;34298 -2;34641 -1;37515 -1;37759 -2;37835 -1;40589 -1;40767 -2;40869 -1;41497 -1;41739 -2;41872 -1;42396 -1;42677 -2;42831 -1;43093 -1;43203 -2;43321 -1;43394 -1;43447 -2;43497 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11632 B13440.205;28964 B13440.242;29581 B13440.181;29581 B13440.237;30271 B13440.182;33884 B13440.210;34298 B13440.183;34298 B13440.211;34641 B13440.184;37515 B13440.225;37759 B13440.185;37759 B13440.226;37835 B13440.186;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B13440.188;41497 B13440.233;41739 B13440.197;41739 B13440.234;41872 B13440.198;42396 B13440.218;42677 B13440.199;42677 B13440.219;42831 B13440.200;43093 B13440.229;43203 B13440.201;43203 B13440.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-366023) 67108864, degreeTerms% "11630 1;11631 -1;35167 -1;35402 -2;35611 -1;35978 -1;36352 -2;36635 -1;41496 -1;41738 -2;41871 -1;42395 -1;42676 -2;42830 -1;41497 -1;41739 -2;41872 -1;42396 -1;42677 -2;42831 -1;43093 -1;43203 -2;43321 -1;43394 -1;43447 -2;43497 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11631 B13440.205;35167 B13440.231;35402 B13440.189;35402 B13440.232;35611 B13440.190;35978 B13440.214;36352 B13440.191;36352 B13440.215;36635 B13440.192;41496 B13440.227;41738 B13440.193;41738 B13440.228;41871 B13440.194;42395 B13440.216;42676 B13440.195;42676 B13440.217;42830 B13440.196;41497 B13440.233;41739 B13440.197;41739 B13440.234;41872 B13440.198;42396 B13440.218;42677 B13440.199;42677 B13440.219;42831 B13440.200;43093 B13440.229;43203 B13440.201;43203 B13440.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-879597) 33554432, degreeTerms% "11636 1;11641 -1;19853 -1;20784 -1;21351 -1;21502 -1;29594 -2;30272 -2;34300 -2;34643 -2;37774 -1;37836 -1;40769 -1;40870 -1;35404 -1;35613 -1;36343 -1;36637 -1;41742 -2;41873 -2;42680 -2;42832 -2;43214 -1;43333 -1;43448 -1;43498 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11641 B13440.205;19853 B13440.173;20784 B13440.174;21351 B13440.243;21502 B13440.176;29594 B13440.177;30272 B13440.178;34300 B13440.179;34643 B13440.180;29594 B13440.181;30272 B13440.182;34300 B13440.183;34643 B13440.184;37774 B13440.185;37836 B13440.235;40769 B13440.187;40870 B13440.188;35404 B13440.189;35613 B13440.190;36343 B13440.244;36637 B13440.192;41742 B13440.193;41873 B13440.194;42680 B13440.195;42832 B13440.196;41742 B13440.197;41873 B13440.198;42680 B13440.199;42832 B13440.200;43214 B13440.201;43333 B13440.202;43448 B13440.203;43498 B13440.204"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-966681) 33554432, degreeTerms% "11636 1;11640 -1;19882 -1;20784 -1;21375 -1;21502 -1;29639 -2;30272 -2;34355 -2;34643 -2;37803 -1;37836 -1;40807 -1;40870 -1;35437 -1;35613 -1;36370 -1;36637 -1;41797 -2;41873 -2;42740 -2;42832 -2;43242 -1;43333 -1;43469 -1;43498 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11640 B13440.205;19882 B13440.236;20784 B13440.174;21375 B13440.207;21502 B13440.176;29639 B13440.224;30272 B13440.178;34355 B13440.209;34643 B13440.180;29639 B13440.237;30272 B13440.182;34355 B13440.211;34643 B13440.184;37803 B13440.226;37836 B13440.235;40807 B13440.213;40870 B13440.188;35437 B13440.232;35613 B13440.190;36370 B13440.215;36637 B13440.192;41797 B13440.228;41873 B13440.194;42740 B13440.217;42832 B13440.196;41797 B13440.234;41873 B13440.198;42740 B13440.219;42832 B13440.200;43242 B13440.230;43333 B13440.202;43469 B13440.221;43498 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1496001) 67108864, degreeTerms% "11636 1;11639 -1;20995 -1;21351 -1;21375 -1;21502 -1;33886 -2;34300 -2;34355 -2;34643 -2;40591 -1;40769 -1;40807 -1;40870 -1;35960 -1;36343 -1;36370 -1;36637 -1;42399 -2;42680 -2;42740 -2;42832 -2;43395 -1;43448 -1;43469 -1;43498 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11639 B13440.205;20995 B13440.206;21351 B13440.243;21375 B13440.207;21502 B13440.176;33886 B13440.208;34300 B13440.179;34355 B13440.209;34643 B13440.180;33886 B13440.210;34300 B13440.183;34355 B13440.211;34643 B13440.184;40591 B13440.212;40769 B13440.187;40807 B13440.213;40870 B13440.188;35960 B13440.214;36343 B13440.244;36370 B13440.215;36637 B13440.192;42399 B13440.216;42680 B13440.195;42740 B13440.217;42832 B13440.196;42399 B13440.218;42680 B13440.199;42740 B13440.219;42832 B13440.200;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1342765) 67108864, degreeTerms% "11636 1;11638 -1;28976 -1;29594 -1;29639 -1;30272 -1;33886 -1;34300 -1;34355 -1;34643 -1;37529 -1;37774 -1;37803 -1;37836 -1;40591 -1;40769 -1;40807 -1;40870 -1;41500 -1;41742 -1;41797 -1;41873 -1;42399 -1;42680 -1;42740 -1;42832 -1;43094 -1;43214 -1;43242 -1;43333 -1;43395 -1;43448 -1;43469 -1;43498 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11638 B13440.222;28976 B13440.223;29594 B13440.177;29639 B13440.224;30272 B13440.178;33886 B13440.208;34300 B13440.179;34355 B13440.209;34643 B13440.180;37529 B13440.225;37774 B13440.185;37803 B13440.226;37836 B13440.235;40591 B13440.212;40769 B13440.187;40807 B13440.213;40870 B13440.188;41500 B13440.227;41742 B13440.193;41797 B13440.228;41873 B13440.194;42399 B13440.216;42680 B13440.195;42740 B13440.217;42832 B13440.196;43094 B13440.229;43214 B13440.201;43242 B13440.230;43333 B13440.202;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1342765) 67108864, degreeTerms% "11636 1;11638 -1;28976 -1;29594 -1;29639 -1;30272 -1;33886 -1;34300 -1;34355 -1;34643 -1;37529 -1;37774 -1;37803 -1;37836 -1;40591 -1;40769 -1;40807 -1;40870 -1;41500 -1;41742 -1;41797 -1;41873 -1;42399 -1;42680 -1;42740 -1;42832 -1;43094 -1;43214 -1;43242 -1;43333 -1;43395 -1;43448 -1;43469 -1;43498 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-750873) 33554432, degreeTerms% "11636 1;11637 -1;35169 -1;35404 -1;35437 -1;35613 -1;35960 -1;36343 -1;36370 -1;36637 -1;41500 -2;41742 -2;41797 -2;41873 -2;42399 -2;42680 -2;42740 -2;42832 -2;43094 -1;43214 -1;43242 -1;43333 -1;43395 -1;43448 -1;43469 -1;43498 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11637 B13440.205;35169 B13440.231;35404 B13440.189;35437 B13440.232;35613 B13440.190;35960 B13440.214;36343 B13440.244;36370 B13440.215;36637 B13440.192;41500 B13440.227;41742 B13440.193;41797 B13440.228;41873 B13440.194;42399 B13440.216;42680 B13440.195;42740 B13440.217;42832 B13440.196;41500 B13440.233;41742 B13440.197;41797 B13440.234;41873 B13440.198;42399 B13440.218;42680 B13440.199;42740 B13440.219;42832 B13440.200;43094 B13440.229;43214 B13440.201;43242 B13440.230;43333 B13440.202;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1311255) 67108864, degreeTerms% "11642 1;11648 -1;19854 -1;20785 -1;21353 -1;21503 -1;29583 -1;30273 -1;34301 -1;34644 -1;29595 -1;30275 -1;34303 -1;34645 -1;37763 -1;37838 -1;40771 -1;40872 -1;35407 -1;35615 -1;36347 -1;36640 -1;41744 -1;41875 -1;42682 -1;42834 -1;41746 -1;41877 -1;42684 -1;42836 -1;43215 -1;43334 -1;43449 -1;43499 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11648 B13440.205;19854 B13440.173;20785 B13440.174;21353 B13440.243;21503 B13440.176;29583 B13440.177;30273 B13440.178;34301 B13440.179;34644 B13440.180;29595 B13440.181;30275 B13440.182;34303 B13440.183;34645 B13440.184;37763 B13440.185;37838 B13440.186;40771 B13440.187;40872 B13440.188;35407 B13440.189;35615 B13440.190;36347 B13440.244;36640 B13440.192;41744 B13440.193;41875 B13440.194;42682 B13440.195;42834 B13440.196;41746 B13440.197;41877 B13440.198;42684 B13440.199;42836 B13440.200;43215 B13440.201;43334 B13440.202;43449 B13440.203;43499 B13440.204"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1069249) 67108864, degreeTerms% "11642 1;11647 -1;19883 -1;20785 -1;21376 -1;21503 -1;29633 -1;30273 -1;34356 -1;34644 -1;29640 -1;30275 -1;34357 -1;34645 -1;37797 -1;37838 -1;40808 -1;40872 -1;35439 -1;35615 -1;36372 -1;36640 -1;41798 -1;41875 -1;42741 -1;42834 -1;41800 -1;41877 -1;42743 -1;42836 -1;43243 -1;43334 -1;43470 -1;43499 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11647 B13440.205;19883 B13440.236;20785 B13440.174;21376 B13440.207;21503 B13440.176;29633 B13440.224;30273 B13440.178;34356 B13440.209;34644 B13440.180;29640 B13440.237;30275 B13440.182;34357 B13440.211;34645 B13440.184;37797 B13440.226;37838 B13440.186;40808 B13440.213;40872 B13440.188;35439 B13440.232;35615 B13440.190;36372 B13440.215;36640 B13440.192;41798 B13440.228;41875 B13440.194;42741 B13440.217;42834 B13440.196;41800 B13440.234;41877 B13440.198;42743 B13440.219;42836 B13440.200;43243 B13440.230;43334 B13440.202;43470 B13440.221;43499 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1127181) 67108864, degreeTerms% "11642 1;11646 -1;21000 -1;21353 -1;21376 -1;21503 -1;33887 -1;34301 -1;34356 -1;34644 -1;33888 -1;34303 -1;34357 -1;34645 -1;40592 -1;40771 -1;40808 -1;40872 -1;35966 -1;36347 -1;36372 -1;36640 -1;42400 -1;42682 -1;42741 -1;42834 -1;42402 -1;42684 -1;42743 -1;42836 -1;43396 -1;43449 -1;43470 -1;43499 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11646 B13440.205;21000 B13440.206;21353 B13440.243;21376 B13440.207;21503 B13440.176;33887 B13440.208;34301 B13440.179;34356 B13440.209;34644 B13440.180;33888 B13440.210;34303 B13440.183;34357 B13440.211;34645 B13440.184;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B13440.188;35966 B13440.214;36347 B13440.244;36372 B13440.215;36640 B13440.192;42400 B13440.216;42682 B13440.195;42741 B13440.217;42834 B13440.196;42402 B13440.218;42684 B13440.199;42743 B13440.219;42836 B13440.200;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1362609) 67108864, degreeTerms% "11642 1;11645 -1;28966 -1;29583 -1;29633 -1;30273 -1;33887 -1;34301 -1;34356 -1;34644 -1;37519 -1;37763 -1;37797 -1;37838 -1;40592 -1;40771 -1;40808 -1;40872 -1;41501 -1;41744 -1;41798 -1;41875 -1;42400 -1;42682 -1;42741 -1;42834 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43449 -1;43470 -1;43499 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11645 B13440.205;28966 B13440.223;29583 B13440.177;29633 B13440.224;30273 B13440.178;33887 B13440.208;34301 B13440.179;34356 B13440.209;34644 B13440.180;37519 B13440.225;37763 B13440.185;37797 B13440.226;37838 B13440.186;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B13440.188;41501 B13440.227;41744 B13440.193;41798 B13440.228;41875 B13440.194;42400 B13440.216;42682 B13440.195;42741 B13440.217;42834 B13440.196;43095 B13440.229;43215 B13440.201;43243 B13440.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-993245) 67108864, degreeTerms% "11642 1;11644 -1;28977 -1;29595 -1;29640 -1;30275 -1;33888 -1;34303 -1;34357 -1;34645 -1;37519 -1;37763 -1;37797 -1;37838 -1;40592 -1;40771 -1;40808 -1;40872 -1;41503 -1;41746 -1;41800 -1;41877 -1;42402 -1;42684 -1;42743 -1;42836 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43449 -1;43470 -1;43499 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11644 B13440.205;28977 B13440.242;29595 B13440.181;29640 B13440.237;30275 B13440.182;33888 B13440.210;34303 B13440.183;34357 B13440.211;34645 B13440.184;37519 B13440.225;37763 B13440.185;37797 B13440.226;37838 B13440.186;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B13440.188;41503 B13440.233;41746 B13440.197;41800 B13440.234;41877 B13440.198;42402 B13440.218;42684 B13440.199;42743 B13440.219;42836 B13440.200;43095 B13440.229;43215 B13440.201;43243 B13440.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-826691) 67108864, degreeTerms% "11642 1;11643 -1;35171 -1;35407 -1;35439 -1;35615 -1;35966 -1;36347 -1;36372 -1;36640 -1;41501 -1;41744 -1;41798 -1;41875 -1;42400 -1;42682 -1;42741 -1;42834 -1;41503 -1;41746 -1;41800 -1;41877 -1;42402 -1;42684 -1;42743 -1;42836 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43449 -1;43470 -1;43499 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11643 B13440.205;35171 B13440.231;35407 B13440.189;35439 B13440.232;35615 B13440.190;35966 B13440.214;36347 B13440.244;36372 B13440.215;36640 B13440.192;41501 B13440.227;41744 B13440.193;41798 B13440.228;41875 B13440.194;42400 B13440.216;42682 B13440.195;42741 B13440.217;42834 B13440.196;41503 B13440.233;41746 B13440.197;41800 B13440.234;41877 B13440.198;42402 B13440.218;42684 B13440.199;42743 B13440.219;42836 B13440.200;43095 B13440.229;43215 B13440.201;43243 B13440.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1113247) 67108864, degreeTerms% "11649 1;11654 -1;19855 -1;20786 -1;21354 -1;21504 -1;29597 -2;30276 -2;34304 -2;34646 -2;37776 -1;37839 -1;40772 -1;40873 -1;35405 -1;35614 -1;36345 -1;36639 -1;41745 -2;41876 -2;42683 -2;42835 -2;43216 -1;43335 -1;43450 -1;43500 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11654 B13440.205;19855 B13440.173;20786 B13440.174;21354 B13440.243;21504 B13440.176;29597 B13440.177;30276 B13440.178;34304 B13440.179;34646 B13440.180;29597 B13440.181;30276 B13440.182;34304 B13440.183;34646 B13440.184;37776 B13440.185;37839 B13440.235;40772 B13440.187;40873 B13440.188;35405 B13440.189;35614 B13440.190;36345 B13440.244;36639 B13440.192;41745 B13440.193;41876 B13440.194;42683 B13440.195;42835 B13440.196;41745 B13440.197;41876 B13440.198;42683 B13440.199;42835 B13440.200;43216 B13440.201;43335 B13440.202;43450 B13440.203;43500 B13440.204"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-591935) 67108864, degreeTerms% "11649 1;11653 -1;19884 -1;20786 -1;21377 -1;21504 -1;29641 -2;30276 -2;34358 -2;34646 -2;37804 -1;37839 -1;40809 -1;40873 -1;35438 -1;35614 -1;36371 -1;36639 -1;41799 -2;41876 -2;42742 -2;42835 -2;43244 -1;43335 -1;43471 -1;43500 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11653 B13440.205;19884 B13440.236;20786 B13440.174;21377 B13440.207;21504 B13440.176;29641 B13440.224;30276 B13440.178;34358 B13440.209;34646 B13440.180;29641 B13440.237;30276 B13440.182;34358 B13440.211;34646 B13440.184;37804 B13440.226;37839 B13440.235;40809 B13440.213;40873 B13440.188;35438 B13440.232;35614 B13440.190;36371 B13440.215;36639 B13440.192;41799 B13440.228;41876 B13440.194;42742 B13440.217;42835 B13440.196;41799 B13440.234;41876 B13440.198;42742 B13440.219;42835 B13440.200;43244 B13440.230;43335 B13440.202;43471 B13440.221;43500 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-847229) 67108864, degreeTerms% "11649 1;11652 -1;21001 -1;21354 -1;21377 -1;21504 -1;33889 -2;34304 -2;34358 -2;34646 -2;40593 -1;40772 -1;40809 -1;40873 -1;35965 -1;36345 -1;36371 -1;36639 -1;42401 -2;42683 -2;42742 -2;42835 -2;43397 -1;43450 -1;43471 -1;43500 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11652 B13440.205;21001 B13440.206;21354 B13440.243;21377 B13440.207;21504 B13440.176;33889 B13440.208;34304 B13440.179;34358 B13440.209;34646 B13440.180;33889 B13440.210;34304 B13440.183;34358 B13440.211;34646 B13440.184;40593 B13440.212;40772 B13440.187;40809 B13440.213;40873 B13440.188;35965 B13440.214;36345 B13440.244;36371 B13440.215;36639 B13440.192;42401 B13440.216;42683 B13440.195;42742 B13440.217;42835 B13440.196;42401 B13440.218;42683 B13440.199;42742 B13440.219;42835 B13440.200;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-645775) 67108864, degreeTerms% "11649 1;11651 -1;28978 -1;29597 -1;29641 -1;30276 -1;33889 -1;34304 -1;34358 -1;34646 -1;37530 -1;37776 -1;37804 -1;37839 -1;40593 -1;40772 -1;40809 -1;40873 -1;41502 -1;41745 -1;41799 -1;41876 -1;42401 -1;42683 -1;42742 -1;42835 -1;43096 -1;43216 -1;43244 -1;43335 -1;43397 -1;43450 -1;43471 -1;43500 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11651 B13440.222;28978 B13440.223;29597 B13440.177;29641 B13440.224;30276 B13440.178;33889 B13440.208;34304 B13440.179;34358 B13440.209;34646 B13440.180;37530 B13440.225;37776 B13440.185;37804 B13440.226;37839 B13440.235;40593 B13440.212;40772 B13440.187;40809 B13440.213;40873 B13440.188;41502 B13440.227;41745 B13440.193;41799 B13440.228;41876 B13440.194;42401 B13440.216;42683 B13440.195;42742 B13440.217;42835 B13440.196;43096 B13440.229;43216 B13440.201;43244 B13440.230;43335 B13440.202;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-645775) 67108864, degreeTerms% "11649 1;11651 -1;28978 -1;29597 -1;29641 -1;30276 -1;33889 -1;34304 -1;34358 -1;34646 -1;37530 -1;37776 -1;37804 -1;37839 -1;40593 -1;40772 -1;40809 -1;40873 -1;41502 -1;41745 -1;41799 -1;41876 -1;42401 -1;42683 -1;42742 -1;42835 -1;43096 -1;43216 -1;43244 -1;43335 -1;43397 -1;43450 -1;43471 -1;43500 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-266559) 67108864, degreeTerms% "11649 1;11650 -1;35170 -1;35405 -1;35438 -1;35614 -1;35965 -1;36345 -1;36371 -1;36639 -1;41502 -2;41745 -2;41799 -2;41876 -2;42401 -2;42683 -2;42742 -2;42835 -2;43096 -1;43216 -1;43244 -1;43335 -1;43397 -1;43450 -1;43471 -1;43500 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11650 B13440.205;35170 B13440.231;35405 B13440.189;35438 B13440.232;35614 B13440.190;35965 B13440.214;36345 B13440.244;36371 B13440.215;36639 B13440.192;41502 B13440.227;41745 B13440.193;41799 B13440.228;41876 B13440.194;42401 B13440.216;42683 B13440.195;42742 B13440.217;42835 B13440.196;41502 B13440.233;41745 B13440.197;41799 B13440.234;41876 B13440.198;42401 B13440.218;42683 B13440.199;42742 B13440.219;42835 B13440.200;43096 B13440.229;43216 B13440.201;43244 B13440.230;43335 B13440.202;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (180889) 67108864, degreeTerms% "11655 1;11659 -1;19857 -1;20787 -1;21356 -1;21505 -1;29599 -2;30277 -2;34305 -2;34647 -2;37778 -1;37840 -1;40773 -1;40874 -1;35408 -1;35616 -1;36348 -1;36641 -1;41747 -2;41878 -2;42685 -2;42837 -2;43217 -1;43336 -1;43451 -1;43501 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11659 B13440.172;19857 B13440.173;20787 B13440.174;21356 B13440.243;21505 B13440.176;29599 B13440.177;30277 B13440.178;34305 B13440.179;34647 B13440.180;29599 B13440.181;30277 B13440.182;34305 B13440.183;34647 B13440.184;37778 B13440.185;37840 B13440.235;40773 B13440.187;40874 B13440.188;35408 B13440.189;35616 B13440.190;36348 B13440.244;36641 B13440.192;41747 B13440.193;41878 B13440.194;42685 B13440.195;42837 B13440.196;41747 B13440.197;41878 B13440.198;42685 B13440.199;42837 B13440.200;43217 B13440.201;43336 B13440.202;43451 B13440.203;43501 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13616
end
