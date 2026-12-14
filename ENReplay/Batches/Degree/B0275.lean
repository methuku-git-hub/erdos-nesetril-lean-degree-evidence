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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17472
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1602469) 67108864, degreeTerms% "15371 1;15373 -1;37925 -1;39702 -2;41878 -1;40239 -1;42702 -2;43336 -1;44268 -1;45584 -2;46174 -1;46316 -1;46813 -2;47138 -1;44599 -1;46514 -2;47327 -1;46927 -1;47456 -2;47579 -1;46948 -1;47469 -2;47589 -1;47631 -1;47681 -2;47729 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15373 B17472.131;37925 B17472.123;39702 B17472.82;39702 B17472.124;41878 B17472.141;40239 B17472.111;42702 B17472.84;42702 B17472.112;43336 B17472.85;44268 B17472.125;45584 B17472.154;45584 B17472.174;46174 B17472.87;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.89;44599 B17472.127;46514 B17472.98;46514 B17472.128;47327 B17472.99;46927 B17472.119;47456 B17472.152;47456 B17472.162;47579 B17472.101;46948 B17472.129;47469 B17472.156;47469 B17472.176;47589 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1839345) 67108864, degreeTerms% "15371 1;15372 -1;37973 -1;39753 -2;41895 -1;44291 -1;45598 -2;46183 -1;40264 -1;42737 -2;43354 -1;46322 -1;46822 -2;47145 -1;44599 -1;46514 -2;47327 -1;46927 -1;47456 -2;47579 -1;46948 -1;47469 -2;47589 -1;47631 -1;47681 -2;47729 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15372 B17472.131;37973 B17472.140;39753 B17472.90;39753 B17472.136;41895 B17472.142;44291 B17472.115;45598 B17472.151;45598 B17472.161;46183 B17472.93;40264 B17472.139;42737 B17472.94;42737 B17472.137;43354 B17472.95;46322 B17472.117;46822 B17472.96;46822 B17472.118;47145 B17472.97;44599 B17472.127;46514 B17472.98;46514 B17472.128;47327 B17472.99;46927 B17472.119;47456 B17472.152;47456 B17472.162;47579 B17472.101;46948 B17472.129;47469 B17472.156;47469 B17472.176;47589 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-325209) 16777216, degreeTerms% "15377 1;15380 -1;27265 -1;30289 -1;34334 -1;36660 -2;34343 -1;42047 -1;42857 -1;39707 -1;41881 -2;42704 -1;43338 -2;45587 -1;46176 -2;46814 -1;47139 -2;39748 -1;45595 -1;42735 -1;46821 -1;46517 -1;47328 -1;47457 -1;47581 -2;47468 -1;47682 -1;47730 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15380 B17472.73;27265 B17472.74;30289 B17472.75;34334 B17472.76;36660 B17472.77;34343 B17472.78;36660 B17472.163;42047 B17472.149;42857 B17472.81;39707 B17472.82;41881 B17472.141;42704 B17472.84;43338 B17472.85;45587 B17472.154;46176 B17472.87;46814 B17472.150;47139 B17472.89;39748 B17472.90;41881 B17472.179;45595 B17472.151;46176 B17472.165;42735 B17472.94;43338 B17472.166;46821 B17472.96;47139 B17472.167;46517 B17472.98;47328 B17472.99;47457 B17472.152;47581 B17472.101;47468 B17472.156;47581 B17472.168;47682 B17472.104;47730 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-325209) 16777216, degreeTerms% "15377 1;15380 -1;27265 -1;30289 -1;34343 -1;36660 -2;34334 -1;42047 -1;42857 -1;39748 -1;41881 -2;42735 -1;43338 -2;45595 -1;46176 -2;46821 -1;47139 -2;39707 -1;45587 -1;42704 -1;46814 -1;46517 -1;47328 -1;47468 -1;47581 -2;47457 -1;47682 -1;47730 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15380 B17472.73;27265 B17472.74;30289 B17472.75;34334 B17472.76;36660 B17472.77;34343 B17472.78;36660 B17472.163;42047 B17472.149;42857 B17472.81;39707 B17472.82;41881 B17472.141;42704 B17472.84;43338 B17472.85;45587 B17472.154;46176 B17472.87;46814 B17472.150;47139 B17472.89;39748 B17472.90;41881 B17472.179;45595 B17472.151;46176 B17472.165;42735 B17472.94;43338 B17472.166;46821 B17472.96;47139 B17472.167;46517 B17472.98;47328 B17472.99;47457 B17472.152;47581 B17472.101;47468 B17472.156;47581 B17472.168;47682 B17472.104;47730 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-797435) 67108864, degreeTerms% "15377 1;15379 -1;31144 -1;34334 -1;34343 -1;36660 -1;39891 -1;42047 -2;42857 -1;40246 -1;42704 -1;42735 -1;43338 -1;46317 -2;46814 -2;46821 -2;47139 -2;44274 -1;45595 -1;45587 -1;46176 -1;46931 -1;47457 -1;47468 -1;47581 -1;47632 -1;47682 -2;47730 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15379 B17472.73;31144 B17472.107;34334 B17472.76;34343 B17472.108;36660 B17472.77;39891 B17472.109;42047 B17472.149;42047 B17472.169;42857 B17472.81;40246 B17472.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;44274 B17472.184;45595 B17472.151;45587 B17472.161;46176 B17472.165;46317 B17472.170;46821 B17472.96;46814 B17472.171;47139 B17472.167;46931 B17472.119;47457 B17472.152;47468 B17472.162;47581 B17472.101;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-797435) 67108864, degreeTerms% "15377 1;15379 -1;31144 -1;34343 -1;34334 -1;36660 -1;39891 -1;42047 -2;42857 -1;44274 -1;45587 -1;45595 -1;46176 -1;46317 -2;46814 -2;46821 -2;47139 -2;40246 -1;42735 -1;42704 -1;43338 -1;46931 -1;47468 -1;47457 -1;47581 -1;47632 -1;47682 -2;47730 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15379 B17472.73;31144 B17472.107;34334 B17472.76;34343 B17472.108;36660 B17472.77;39891 B17472.109;42047 B17472.149;42047 B17472.169;42857 B17472.81;40246 B17472.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;44274 B17472.184;45595 B17472.151;45587 B17472.161;46176 B17472.165;46317 B17472.170;46821 B17472.96;46814 B17472.171;47139 B17472.167;46931 B17472.119;47457 B17472.152;47468 B17472.162;47581 B17472.101;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1121991) 67108864, degreeTerms% "15377 1;15378 -1;37934 -1;39707 -1;39748 -1;41881 -1;40246 -1;42704 -1;42735 -1;43338 -1;44274 -1;45587 -1;45595 -1;46176 -1;46317 -1;46814 -1;46821 -1;47139 -1;44603 -1;46517 -2;47328 -1;46931 -2;47457 -2;47468 -2;47581 -2;47632 -1;47682 -2;47730 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15378 B17472.73;37934 B17472.123;39707 B17472.82;39748 B17472.124;41881 B17472.141;40246 B17472.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;44274 B17472.125;45587 B17472.154;45595 B17472.174;46176 B17472.87;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;44603 B17472.127;46517 B17472.98;46517 B17472.148;47328 B17472.99;46931 B17472.119;47457 B17472.152;47468 B17472.162;47581 B17472.101;46931 B17472.175;47468 B17472.156;47457 B17472.176;47581 B17472.168;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1121991) 67108864, degreeTerms% "15377 1;15378 -1;37934 -1;39748 -1;39707 -1;41881 -1;44274 -1;45595 -1;45587 -1;46176 -1;40246 -1;42735 -1;42704 -1;43338 -1;46317 -1;46821 -1;46814 -1;47139 -1;44603 -1;46517 -2;47328 -1;46931 -2;47457 -2;47468 -2;47581 -2;47632 -1;47682 -2;47730 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15378 B17472.73;37934 B17472.123;39707 B17472.82;39748 B17472.124;41881 B17472.141;40246 B17472.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;44274 B17472.125;45587 B17472.154;45595 B17472.174;46176 B17472.87;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;44603 B17472.127;46517 B17472.98;46517 B17472.148;47328 B17472.99;46931 B17472.119;47457 B17472.152;47468 B17472.162;47581 B17472.101;46931 B17472.175;47468 B17472.156;47457 B17472.176;47581 B17472.168;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-775317) 67108864, degreeTerms% "15381 1;15387 -1;27266 -1;30291 -1;34329 -1;36661 -1;34339 -1;36668 -1;42043 -1;42858 -1;39708 -1;41885 -1;42699 -1;43339 -1;45582 -1;46177 -1;46809 -1;47140 -1;39754 -1;41899 -1;45593 -1;46184 -1;42732 -1;43355 -1;46820 -1;47146 -1;46522 -1;47332 -1;47455 -1;47583 -1;47467 -1;47591 -1;47683 -1;47731 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15387 B17472.131;27266 B17472.74;30291 B17472.75;34329 B17472.76;36661 B17472.77;34339 B17472.78;36668 B17472.79;42043 B17472.158;42858 B17472.81;39708 B17472.82;41885 B17472.141;42699 B17472.84;43339 B17472.85;45582 B17472.154;46177 B17472.87;46809 B17472.150;47140 B17472.89;39754 B17472.90;41899 B17472.142;45593 B17472.151;46184 B17472.93;42732 B17472.94;43355 B17472.95;46820 B17472.155;47146 B17472.97;46522 B17472.98;47332 B17472.157;47455 B17472.152;47583 B17472.101;47467 B17472.156;47591 B17472.103;47683 B17472.104;47731 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-947945) 67108864, degreeTerms% "15381 1;15386 -1;27283 -1;30291 -1;34367 -1;36661 -1;34368 -1;36668 -1;42052 -1;42858 -1;39771 -1;41885 -1;42752 -1;43339 -1;45615 -1;46177 -1;46835 -1;47140 -1;39796 -1;41899 -1;45617 -1;46184 -1;42754 -1;43355 -1;46836 -1;47146 -1;46557 -1;47332 -1;47484 -1;47583 -1;47497 -1;47591 -1;47701 -1;47731 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15386 B17472.131;27283 B17472.134;30291 B17472.75;34367 B17472.108;36661 B17472.77;34368 B17472.135;36668 B17472.79;42052 B17472.185;42858 B17472.81;39771 B17472.124;41885 B17472.141;42752 B17472.112;43339 B17472.85;45615 B17472.126;46177 B17472.87;46835 B17472.160;47140 B17472.89;39796 B17472.136;41899 B17472.142;45617 B17472.161;46184 B17472.93;42754 B17472.137;43355 B17472.95;46836 B17472.171;47146 B17472.97;46557 B17472.128;47332 B17472.157;47484 B17472.120;47583 B17472.101;47497 B17472.130;47591 B17472.103;47701 B17472.122;47731 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-155447) 16777216, degreeTerms% "15381 1;15385 -1;31113 -1;34329 -1;34367 -1;36661 -1;39860 -1;42043 -1;42052 -1;42858 -1;40217 -1;42699 -1;42752 -1;43339 -1;46276 -1;46809 -1;46835 -1;47140 -1;44258 -1;45593 -1;45617 -1;46184 -1;46277 -1;46820 -1;46836 -1;47146 -1;46911 -1;47455 -1;47484 -1;47583 -1;47637 -1;47683 -1;47701 -1;47731 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15385 B17472.131;31113 B17472.107;34329 B17472.76;34367 B17472.108;36661 B17472.77;39860 B17472.109;42043 B17472.158;42052 B17472.185;42858 B17472.81;40217 B17472.111;42699 B17472.84;42752 B17472.112;43339 B17472.85;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.89;44258 B17472.115;45593 B17472.151;45617 B17472.161;46184 B17472.93;46277 B17472.117;46820 B17472.155;46836 B17472.171;47146 B17472.97;46911 B17472.119;47455 B17472.152;47484 B17472.120;47583 B17472.101;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-84053) 8388608, degreeTerms% "15381 1;15384 -1;31114 -1;34339 -1;34368 -1;36668 -1;39860 -1;42043 -1;42052 -1;42858 -1;44254 -1;45582 -1;45615 -1;46177 -1;46276 -1;46809 -1;46835 -1;47140 -1;40222 -1;42732 -1;42754 -1;43355 -1;46277 -1;46820 -1;46836 -1;47146 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;47683 -1;47701 -1;47731 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15384 B17472.131;31114 B17472.138;34339 B17472.78;34368 B17472.135;36668 B17472.79;39860 B17472.109;42043 B17472.158;42052 B17472.185;42858 B17472.81;44254 B17472.125;45582 B17472.154;45615 B17472.126;46177 B17472.87;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.89;40222 B17472.139;42732 B17472.94;42754 B17472.137;43355 B17472.95;46277 B17472.117;46820 B17472.155;46836 B17472.171;47146 B17472.97;46914 B17472.129;47467 B17472.156;47497 B17472.130;47591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-213787) 33554432, degreeTerms% "15381 1;15383 -1;37935 -1;39708 -1;39771 -1;41885 -1;40217 -1;42699 -1;42752 -1;43339 -1;44254 -1;45582 -1;45615 -1;46177 -1;46276 -1;46809 -1;46835 -1;47140 -1;44611 -1;46522 -1;46557 -1;47332 -1;46911 -1;47455 -1;47484 -1;47583 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;47683 -1;47701 -1;47731 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15383 B17472.131;37935 B17472.123;39708 B17472.82;39771 B17472.124;41885 B17472.141;40217 B17472.111;42699 B17472.84;42752 B17472.112;43339 B17472.85;44254 B17472.125;45582 B17472.154;45615 B17472.126;46177 B17472.87;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.89;44611 B17472.127;46522 B17472.98;46557 B17472.128;47332 B17472.157;46911 B17472.119;47455 B17472.152;47484 B17472.120;47583 B17472.101;46914 B17472.129;47467 B17472.156;47497 B17472.130;47591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1230643) 67108864, degreeTerms% "15381 1;15382 -1;37974 -1;39754 -1;39796 -1;41899 -1;44258 -1;45593 -1;45617 -1;46184 -1;40222 -1;42732 -1;42754 -1;43355 -1;46277 -1;46820 -1;46836 -1;47146 -1;44611 -1;46522 -1;46557 -1;47332 -1;46911 -1;47455 -1;47484 -1;47583 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;47683 -1;47701 -1;47731 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15382 B17472.131;37974 B17472.140;39754 B17472.90;39796 B17472.136;41899 B17472.142;44258 B17472.115;45593 B17472.151;45617 B17472.161;46184 B17472.93;40222 B17472.139;42732 B17472.94;42754 B17472.137;43355 B17472.95;46277 B17472.117;46820 B17472.155;46836 B17472.171;47146 B17472.97;44611 B17472.127;46522 B17472.98;46557 B17472.128;47332 B17472.157;46911 B17472.119;47455 B17472.152;47484 B17472.120;47583 B17472.101;46914 B17472.129;47467 B17472.156;47497 B17472.130;47591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-784721) 67108864, degreeTerms% "15388 1;15394 -1;27267 -1;30292 -1;34330 -1;36662 -1;34345 -1;36671 -1;42044 -1;42860 -1;39709 -1;41886 -1;42701 -1;43340 -1;45588 -1;46178 -1;46811 -1;47141 -1;39749 -1;41897 -1;45591 -1;46186 -1;42738 -1;43357 -1;46823 -1;47149 -1;46518 -1;47331 -1;47454 -1;47584 -1;47472 -1;47593 -1;47684 -1;47732 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15394 B17472.131;27267 B17472.74;30292 B17472.75;34330 B17472.76;36662 B17472.77;34345 B17472.78;36671 B17472.79;42044 B17472.158;42860 B17472.81;39709 B17472.82;41886 B17472.141;42701 B17472.84;43340 B17472.85;45588 B17472.154;46178 B17472.87;46811 B17472.150;47141 B17472.89;39749 B17472.90;41897 B17472.142;45591 B17472.151;46186 B17472.93;42738 B17472.94;43357 B17472.95;46823 B17472.155;47149 B17472.97;46518 B17472.98;47331 B17472.99;47454 B17472.152;47584 B17472.101;47472 B17472.156;47593 B17472.103;47684 B17472.104;47732 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-614203) 33554432, degreeTerms% "15388 1;15393 -1;27284 -1;30292 -1;34373 -1;36662 -1;34389 -1;36671 -1;42056 -1;42860 -1;39772 -1;41886 -1;42765 -1;43340 -1;45616 -1;46178 -1;46843 -1;47141 -1;39777 -1;41897 -1;45607 -1;46186 -1;42780 -1;43357 -1;46850 -1;47149 -1;46553 -1;47331 -1;47485 -1;47584 -1;47500 -1;47593 -1;47702 -1;47732 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15393 B17472.131;27284 B17472.134;30292 B17472.75;34373 B17472.108;36662 B17472.77;34389 B17472.135;36671 B17472.79;42056 B17472.110;42860 B17472.81;39772 B17472.124;41886 B17472.141;42765 B17472.112;43340 B17472.85;45616 B17472.126;46178 B17472.87;46843 B17472.114;47141 B17472.89;39777 B17472.136;41897 B17472.142;45607 B17472.161;46186 B17472.93;42780 B17472.137;43357 B17472.95;46850 B17472.118;47149 B17472.97;46553 B17472.128;47331 B17472.99;47485 B17472.120;47584 B17472.101;47500 B17472.130;47593 B17472.103;47702 B17472.122;47732 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-385145) 33554432, degreeTerms% "15388 1;15392 -1;31120 -1;34330 -1;34373 -1;36662 -1;39879 -1;42044 -1;42056 -1;42860 -1;40225 -1;42701 -1;42765 -1;43340 -1;46293 -1;46811 -1;46843 -1;47141 -1;44237 -1;45591 -1;45607 -1;46186 -1;46323 -1;46823 -1;46850 -1;47149 -1;46888 -1;47454 -1;47485 -1;47584 -1;47638 -1;47684 -1;47702 -1;47732 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15392 B17472.131;31120 B17472.107;34330 B17472.76;34373 B17472.108;36662 B17472.77;39879 B17472.109;42044 B17472.158;42056 B17472.110;42860 B17472.81;40225 B17472.111;42701 B17472.84;42765 B17472.112;43340 B17472.85;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.89;44237 B17472.115;45591 B17472.151;45607 B17472.161;46186 B17472.93;46323 B17472.117;46823 B17472.155;46850 B17472.118;47149 B17472.97;46888 B17472.119;47454 B17472.152;47485 B17472.120;47584 B17472.101;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-872181) 67108864, degreeTerms% "15388 1;15391 -1;31148 -1;34345 -1;34389 -1;36671 -1;39879 -1;42044 -1;42056 -1;42860 -1;44275 -1;45588 -1;45616 -1;46178 -1;46293 -1;46811 -1;46843 -1;47141 -1;40251 -1;42738 -1;42780 -1;43357 -1;46323 -1;46823 -1;46850 -1;47149 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;47684 -1;47702 -1;47732 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15391 B17472.131;31148 B17472.138;34345 B17472.78;34389 B17472.135;36671 B17472.79;39879 B17472.109;42044 B17472.158;42056 B17472.110;42860 B17472.81;44275 B17472.125;45588 B17472.154;45616 B17472.126;46178 B17472.87;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.89;40251 B17472.139;42738 B17472.94;42780 B17472.137;43357 B17472.95;46323 B17472.117;46823 B17472.155;46850 B17472.118;47149 B17472.97;46938 B17472.129;47472 B17472.156;47500 B17472.130;47593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-349159) 67108864, degreeTerms% "15388 1;15390 -1;37936 -1;39709 -1;39772 -1;41886 -1;40225 -1;42701 -1;42765 -1;43340 -1;44275 -1;45588 -1;45616 -1;46178 -1;46293 -1;46811 -1;46843 -1;47141 -1;44604 -1;46518 -1;46553 -1;47331 -1;46888 -1;47454 -1;47485 -1;47584 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;47684 -1;47702 -1;47732 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15390 B17472.131;37936 B17472.123;39709 B17472.82;39772 B17472.124;41886 B17472.141;40225 B17472.111;42701 B17472.84;42765 B17472.112;43340 B17472.85;44275 B17472.125;45588 B17472.154;45616 B17472.126;46178 B17472.87;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.89;44604 B17472.127;46518 B17472.98;46553 B17472.128;47331 B17472.99;46888 B17472.119;47454 B17472.152;47485 B17472.120;47584 B17472.101;46938 B17472.129;47472 B17472.156;47500 B17472.130;47593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-32211) 4194304, degreeTerms% "15388 1;15389 -1;37942 -1;39749 -1;39777 -1;41897 -1;44237 -1;45591 -1;45607 -1;46186 -1;40251 -1;42738 -1;42780 -1;43357 -1;46323 -1;46823 -1;46850 -1;47149 -1;44604 -1;46518 -1;46553 -1;47331 -1;46888 -1;47454 -1;47485 -1;47584 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;47684 -1;47702 -1;47732 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15389 B17472.131;37942 B17472.140;39749 B17472.90;39777 B17472.136;41897 B17472.142;44237 B17472.115;45591 B17472.151;45607 B17472.161;46186 B17472.93;40251 B17472.139;42738 B17472.94;42780 B17472.137;43357 B17472.95;46323 B17472.117;46823 B17472.155;46850 B17472.118;47149 B17472.97;44604 B17472.127;46518 B17472.98;46553 B17472.128;47331 B17472.99;46888 B17472.119;47454 B17472.152;47485 B17472.120;47584 B17472.101;46938 B17472.129;47472 B17472.156;47500 B17472.130;47593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1622083) 67108864, degreeTerms% "15395 1;15401 -1;27268 -1;30293 -1;34335 -1;36663 -1;34340 -1;36669 -1;42046 -1;42862 -1;39703 -1;41883 -1;42705 -1;43341 -1;45580 -1;46179 -1;46815 -1;47143 -1;39755 -1;41900 -1;45599 -1;46185 -1;42734 -1;43356 -1;46822 -1;47147 -1;46515 -1;47330 -1;47460 -1;47587 -1;47466 -1;47592 -1;47685 -1;47733 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15401 B17472.131;27268 B17472.74;30293 B17472.75;34335 B17472.76;36663 B17472.77;34340 B17472.78;36669 B17472.79;42046 B17472.158;42862 B17472.81;39703 B17472.82;41883 B17472.141;42705 B17472.84;43341 B17472.85;45580 B17472.154;46179 B17472.87;46815 B17472.150;47143 B17472.89;39755 B17472.90;41900 B17472.142;45599 B17472.151;46185 B17472.93;42734 B17472.94;43356 B17472.95;46822 B17472.155;47147 B17472.97;46515 B17472.98;47330 B17472.99;47460 B17472.152;47587 B17472.101;47466 B17472.156;47592 B17472.103;47685 B17472.104;47733 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-430725) 16777216, degreeTerms% "15395 1;15400 -1;27285 -1;30293 -1;34387 -1;36663 -1;34374 -1;36669 -1;42057 -1;42862 -1;39766 -1;41883 -1;42773 -1;43341 -1;45604 -1;46179 -1;46845 -1;47143 -1;39797 -1;41900 -1;45620 -1;46185 -1;42767 -1;43356 -1;46848 -1;47147 -1;46550 -1;47330 -1;47488 -1;47587 -1;47491 -1;47592 -1;47703 -1;47733 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15400 B17472.131;27285 B17472.134;30293 B17472.75;34387 B17472.108;36663 B17472.77;34374 B17472.135;36669 B17472.79;42057 B17472.110;42862 B17472.81;39766 B17472.124;41883 B17472.141;42773 B17472.112;43341 B17472.85;45604 B17472.174;46179 B17472.87;46845 B17472.114;47143 B17472.89;39797 B17472.136;41900 B17472.142;45620 B17472.116;46185 B17472.93;42767 B17472.137;43356 B17472.95;46848 B17472.118;47147 B17472.97;46550 B17472.128;47330 B17472.99;47488 B17472.120;47587 B17472.101;47491 B17472.176;47592 B17472.103;47703 B17472.122;47733 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-309667) 16777216, degreeTerms% "15395 1;15399 -1;31145 -1;34335 -1;34387 -1;36663 -1;39880 -1;42046 -1;42057 -1;42862 -1;40240 -1;42705 -1;42773 -1;43341 -1;46318 -1;46815 -1;46845 -1;47143 -1;44292 -1;45599 -1;45620 -1;46185 -1;46294 -1;46822 -1;46848 -1;47147 -1;46928 -1;47460 -1;47488 -1;47587 -1;47639 -1;47685 -1;47703 -1;47733 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15399 B17472.131;31145 B17472.107;34335 B17472.76;34387 B17472.108;36663 B17472.77;39880 B17472.186;42046 B17472.158;42057 B17472.110;42862 B17472.81;40240 B17472.111;42705 B17472.84;42773 B17472.112;43341 B17472.85;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.89;44292 B17472.115;45599 B17472.151;45620 B17472.116;46185 B17472.93;46294 B17472.117;46822 B17472.155;46848 B17472.118;47147 B17472.97;46928 B17472.119;47460 B17472.152;47488 B17472.120;47587 B17472.101;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5597) 262144, degreeTerms% "15395 1;15398 -1;31121 -1;34340 -1;34374 -1;36669 -1;39880 -1;42046 -1;42057 -1;42862 -1;44233 -1;45580 -1;45604 -1;46179 -1;46318 -1;46815 -1;46845 -1;47143 -1;40230 -1;42734 -1;42767 -1;43356 -1;46294 -1;46822 -1;46848 -1;47147 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;47733 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15398 B17472.131;31121 B17472.138;34340 B17472.78;34374 B17472.135;36669 B17472.79;39880 B17472.186;42046 B17472.158;42057 B17472.110;42862 B17472.81;44233 B17472.125;45580 B17472.154;45604 B17472.174;46179 B17472.87;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.89;40230 B17472.139;42734 B17472.94;42767 B17472.137;43356 B17472.95;46294 B17472.117;46822 B17472.155;46848 B17472.118;47147 B17472.97;46891 B17472.129;47466 B17472.156;47491 B17472.176;47592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-412929) 16777216, degreeTerms% "15395 1;15397 -1;37926 -1;39703 -1;39766 -1;41883 -1;40240 -1;42705 -1;42773 -1;43341 -1;44233 -1;45580 -1;45604 -1;46179 -1;46318 -1;46815 -1;46845 -1;47143 -1;44600 -1;46515 -1;46550 -1;47330 -1;46928 -1;47460 -1;47488 -1;47587 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;47733 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15397 B17472.131;37926 B17472.123;39703 B17472.82;39766 B17472.124;41883 B17472.141;40240 B17472.111;42705 B17472.84;42773 B17472.112;43341 B17472.85;44233 B17472.125;45580 B17472.154;45604 B17472.174;46179 B17472.87;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.89;44600 B17472.127;46515 B17472.98;46550 B17472.128;47330 B17472.99;46928 B17472.119;47460 B17472.152;47488 B17472.120;47587 B17472.101;46891 B17472.129;47466 B17472.156;47491 B17472.176;47592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-693175) 33554432, degreeTerms% "15395 1;15396 -1;37975 -1;39755 -1;39797 -1;41900 -1;44292 -1;45599 -1;45620 -1;46185 -1;40230 -1;42734 -1;42767 -1;43356 -1;46294 -1;46822 -1;46848 -1;47147 -1;44600 -1;46515 -1;46550 -1;47330 -1;46928 -1;47460 -1;47488 -1;47587 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;47733 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15396 B17472.131;37975 B17472.140;39755 B17472.90;39797 B17472.136;41900 B17472.142;44292 B17472.115;45599 B17472.151;45620 B17472.116;46185 B17472.93;40230 B17472.139;42734 B17472.94;42767 B17472.137;43356 B17472.95;46294 B17472.117;46822 B17472.155;46848 B17472.118;47147 B17472.97;44600 B17472.127;46515 B17472.98;46550 B17472.128;47330 B17472.99;46928 B17472.119;47460 B17472.152;47488 B17472.120;47587 B17472.101;46891 B17472.129;47466 B17472.156;47491 B17472.176;47592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-488987) 33554432, degreeTerms% "15402 1;15405 -1;27286 -1;30298 -1;34363 -2;36672 -2;42048 -1;42863 -1;39798 -2;41901 -2;42749 -2;43358 -2;45613 -2;46188 -2;46831 -2;47150 -2;46573 -1;47333 -1;47496 -2;47598 -2;47704 -1;47734 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15405 B17472.73;27286 B17472.74;30298 B17472.75;34363 B17472.76;36672 B17472.77;34363 B17472.78;36672 B17472.79;42048 B17472.153;42863 B17472.81;39798 B17472.82;41901 B17472.83;42749 B17472.84;43358 B17472.85;45613 B17472.154;46188 B17472.87;46831 B17472.150;47150 B17472.89;39798 B17472.90;41901 B17472.91;45613 B17472.151;46188 B17472.93;42749 B17472.94;43358 B17472.95;46831 B17472.155;47150 B17472.97;46573 B17472.98;47333 B17472.143;47496 B17472.152;47598 B17472.101;47496 B17472.156;47598 B17472.103;47704 B17472.104;47734 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-488987) 33554432, degreeTerms% "15402 1;15405 -1;27286 -1;30298 -1;34363 -2;36672 -2;42048 -1;42863 -1;39798 -2;41901 -2;42749 -2;43358 -2;45613 -2;46188 -2;46831 -2;47150 -2;46573 -1;47333 -1;47496 -2;47598 -2;47704 -1;47734 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-170669) 16777216, degreeTerms% "15402 1;15404 -1;31108 -1;34363 -2;36672 -1;39855 -1;42048 -2;42863 -1;40214 -1;42749 -2;43358 -1;46271 -2;46831 -4;47150 -2;44252 -1;45613 -2;46188 -1;46909 -1;47496 -2;47598 -1;47652 -1;47704 -2;47734 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15404 B17472.106;31108 B17472.107;34363 B17472.76;34363 B17472.108;36672 B17472.77;39855 B17472.109;42048 B17472.153;42048 B17472.187;42863 B17472.81;40214 B17472.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.89;44252 B17472.115;45613 B17472.151;45613 B17472.161;46188 B17472.93;46271 B17472.117;46831 B17472.155;46831 B17472.171;47150 B17472.97;46909 B17472.119;47496 B17472.152;47496 B17472.162;47598 B17472.101;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-170669) 16777216, degreeTerms% "15402 1;15404 -1;31108 -1;34363 -2;36672 -1;39855 -1;42048 -2;42863 -1;44252 -1;45613 -2;46188 -1;46271 -2;46831 -4;47150 -2;40214 -1;42749 -2;43358 -1;46909 -1;47496 -2;47598 -1;47652 -1;47704 -2;47734 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15404 B17472.106;31108 B17472.107;34363 B17472.76;34363 B17472.108;36672 B17472.77;39855 B17472.109;42048 B17472.153;42048 B17472.187;42863 B17472.81;40214 B17472.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.89;44252 B17472.115;45613 B17472.151;45613 B17472.161;46188 B17472.93;46271 B17472.117;46831 B17472.155;46831 B17472.171;47150 B17472.97;46909 B17472.119;47496 B17472.152;47496 B17472.162;47598 B17472.101;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-213825) 16777216, degreeTerms% "15402 1;15403 -1;37976 -1;39798 -2;41901 -1;40214 -1;42749 -2;43358 -1;44252 -1;45613 -2;46188 -1;46271 -1;46831 -2;47150 -1;44634 -1;46573 -2;47333 -1;46909 -2;47496 -4;47598 -2;47652 -1;47704 -2;47734 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15403 B17472.106;37976 B17472.123;39798 B17472.82;39798 B17472.124;41901 B17472.83;40214 B17472.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;44252 B17472.125;45613 B17472.154;45613 B17472.174;46188 B17472.87;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.89;44634 B17472.127;46573 B17472.98;46573 B17472.128;47333 B17472.143;46909 B17472.119;47496 B17472.152;47496 B17472.162;47598 B17472.101;46909 B17472.129;47496 B17472.156;47496 B17472.176;47598 B17472.103;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-213825) 16777216, degreeTerms% "15402 1;15403 -1;37976 -1;39798 -2;41901 -1;44252 -1;45613 -2;46188 -1;40214 -1;42749 -2;43358 -1;46271 -1;46831 -2;47150 -1;44634 -1;46573 -2;47333 -1;46909 -2;47496 -4;47598 -2;47652 -1;47704 -2;47734 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15403 B17472.106;37976 B17472.123;39798 B17472.82;39798 B17472.124;41901 B17472.83;40214 B17472.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;44252 B17472.125;45613 B17472.154;45613 B17472.174;46188 B17472.87;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.89;44634 B17472.127;46573 B17472.98;46573 B17472.128;47333 B17472.143;46909 B17472.119;47496 B17472.152;47496 B17472.162;47598 B17472.101;46909 B17472.129;47496 B17472.156;47496 B17472.176;47598 B17472.103;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows17616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-345225) 33554432, degreeTerms% "15406 1;15411 -1;27287 -1;30299 -1;34364 -1;36673 -1;34369 -1;36674 -1;42050 -1;42865 -1;39799 -1;41902 -1;42751 -1;43360 -1;45618 -1;46189 -1;46833 -1;47152 -1;39778 -1;41903 -1;45602 -1;46190 -1;42755 -1;43361 -1;46837 -1;47154 -1;46564 -1;47334 -1;47490 -1;47599 -1;47499 -1;47602 -1;47705 -1;47735 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15411 B17472.144;27287 B17472.74;30299 B17472.75;34364 B17472.76;36673 B17472.77;34369 B17472.78;36674 B17472.79;42050 B17472.158;42865 B17472.81;39799 B17472.82;41902 B17472.83;42751 B17472.84;43360 B17472.85;45618 B17472.154;46189 B17472.87;46833 B17472.150;47152 B17472.89;39778 B17472.90;41903 B17472.91;45602 B17472.151;46190 B17472.93;42755 B17472.94;43361 B17472.95;46837 B17472.155;47154 B17472.97;46564 B17472.145;47334 B17472.132;47490 B17472.152;47599 B17472.101;47499 B17472.156;47602 B17472.103;47705 B17472.104;47735 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-345225) 33554432, degreeTerms% "15406 1;15411 -1;27287 -1;30299 -1;34364 -1;36673 -1;34369 -1;36674 -1;42050 -1;42865 -1;39799 -1;41902 -1;42751 -1;43360 -1;45618 -1;46189 -1;46833 -1;47152 -1;39778 -1;41903 -1;45602 -1;46190 -1;42755 -1;43361 -1;46837 -1;47154 -1;46564 -1;47334 -1;47490 -1;47599 -1;47499 -1;47602 -1;47705 -1;47735 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-580821) 67108864, degreeTerms% "15406 1;15410 -1;31109 -1;34364 -2;36673 -1;39857 -1;42050 -2;42865 -1;40215 -1;42751 -2;43360 -1;46273 -1;46833 -2;47152 -1;44231 -1;45602 -2;46190 -1;46278 -1;46837 -2;47154 -1;46886 -1;47490 -2;47599 -1;47653 -1;47705 -2;47735 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15410 B17472.131;31109 B17472.107;34364 B17472.76;34364 B17472.108;36673 B17472.77;39857 B17472.109;42050 B17472.158;42050 B17472.185;42865 B17472.81;40215 B17472.111;42751 B17472.84;42751 B17472.112;43360 B17472.85;46273 B17472.113;46833 B17472.150;46833 B17472.160;47152 B17472.89;44231 B17472.115;45602 B17472.151;45602 B17472.161;46190 B17472.93;46278 B17472.117;46837 B17472.155;46837 B17472.171;47154 B17472.97;46886 B17472.119;47490 B17472.152;47490 B17472.162;47599 B17472.101;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-223713) 33554432, degreeTerms% "15406 1;15409 -1;31115 -1;34369 -2;36674 -1;39857 -1;42050 -2;42865 -1;44259 -1;45618 -2;46189 -1;46273 -1;46833 -2;47152 -1;40218 -1;42755 -2;43361 -1;46278 -1;46837 -2;47154 -1;46912 -1;47499 -2;47602 -1;47653 -1;47705 -2;47735 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15409 B17472.131;31115 B17472.138;34369 B17472.78;34369 B17472.135;36674 B17472.79;39857 B17472.109;42050 B17472.158;42050 B17472.185;42865 B17472.81;44259 B17472.125;45618 B17472.154;45618 B17472.174;46189 B17472.87;46273 B17472.113;46833 B17472.150;46833 B17472.160;47152 B17472.89;40218 B17472.139;42755 B17472.94;42755 B17472.137;43361 B17472.95;46278 B17472.117;46837 B17472.155;46837 B17472.171;47154 B17472.97;46912 B17472.129;47499 B17472.156;47499 B17472.176;47602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-501553) 33554432, degreeTerms% "15406 1;15408 -1;37977 -1;39799 -2;41902 -1;40215 -1;42751 -2;43360 -1;44259 -1;45618 -2;46189 -1;46273 -1;46833 -2;47152 -1;44619 -1;46564 -2;47334 -1;46886 -1;47490 -2;47599 -1;46912 -1;47499 -2;47602 -1;47653 -1;47705 -2;47735 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15408 B17472.131;37977 B17472.123;39799 B17472.82;39799 B17472.124;41902 B17472.83;40215 B17472.111;42751 B17472.84;42751 B17472.112;43360 B17472.85;44259 B17472.125;45618 B17472.154;45618 B17472.174;46189 B17472.87;46273 B17472.113;46833 B17472.150;46833 B17472.160;47152 B17472.89;44619 B17472.147;46564 B17472.145;46564 B17472.148;47334 B17472.132;46886 B17472.119;47490 B17472.152;47490 B17472.162;47599 B17472.101;46912 B17472.129;47499 B17472.156;47499 B17472.176;47602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-758009) 67108864, degreeTerms% "15406 1;15407 -1;37943 -1;39778 -2;41903 -1;44231 -1;45602 -2;46190 -1;40218 -1;42755 -2;43361 -1;46278 -1;46837 -2;47154 -1;44619 -1;46564 -2;47334 -1;46886 -1;47490 -2;47599 -1;46912 -1;47499 -2;47602 -1;47653 -1;47705 -2;47735 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15407 B17472.131;37943 B17472.140;39778 B17472.90;39778 B17472.136;41903 B17472.91;44231 B17472.115;45602 B17472.151;45602 B17472.161;46190 B17472.93;40218 B17472.139;42755 B17472.94;42755 B17472.137;43361 B17472.95;46278 B17472.117;46837 B17472.155;46837 B17472.171;47154 B17472.97;44619 B17472.147;46564 B17472.145;46564 B17472.148;47334 B17472.132;46886 B17472.119;47490 B17472.152;47490 B17472.162;47599 B17472.101;46912 B17472.129;47499 B17472.156;47499 B17472.176;47602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-668189) 33554432, degreeTerms% "15412 1;15417 -1;27288 -1;30300 -1;34370 -1;36675 -1;34390 -1;36678 -1;42053 -1;42870 -1;39800 -1;41905 -1;42764 -1;43363 -1;45623 -1;46192 -1;46847 -1;47156 -1;39773 -1;41901 -1;45600 -1;46195 -1;42782 -1;43365 -1;46852 -1;47161 -1;46558 -1;47333 -1;47489 -1;47603 -1;47503 -1;47606 -1;47706 -1;47736 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15417 B17472.144;27288 B17472.74;30300 B17472.75;34370 B17472.76;36675 B17472.77;34390 B17472.78;36678 B17472.79;42053 B17472.158;42870 B17472.81;39800 B17472.82;41905 B17472.83;42764 B17472.84;43363 B17472.85;45623 B17472.86;46192 B17472.87;46847 B17472.150;47156 B17472.89;39773 B17472.90;41901 B17472.142;45600 B17472.151;46195 B17472.93;42782 B17472.94;43365 B17472.95;46852 B17472.155;47161 B17472.97;46558 B17472.145;47333 B17472.146;47489 B17472.152;47603 B17472.101;47503 B17472.156;47606 B17472.103;47706 B17472.104;47736 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-668189) 33554432, degreeTerms% "15412 1;15417 -1;27288 -1;30300 -1;34370 -1;36675 -1;34390 -1;36678 -1;42053 -1;42870 -1;39800 -1;41905 -1;42764 -1;43363 -1;45623 -1;46192 -1;46847 -1;47156 -1;39773 -1;41901 -1;45600 -1;46195 -1;42782 -1;43365 -1;46852 -1;47161 -1;46558 -1;47333 -1;47489 -1;47603 -1;47503 -1;47606 -1;47706 -1;47736 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-256779) 16777216, degreeTerms% "15412 1;15416 -1;31116 -1;34370 -2;36675 -1;39874 -1;42053 -2;42870 -1;40223 -1;42764 -2;43363 -1;46290 -1;46847 -2;47156 -1;44229 -1;45600 -2;46195 -1;46326 -1;46852 -2;47161 -1;46884 -1;47489 -2;47603 -1;47654 -1;47706 -2;47736 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15416 B17472.131;31116 B17472.107;34370 B17472.76;34370 B17472.108;36675 B17472.77;39874 B17472.109;42053 B17472.158;42053 B17472.185;42870 B17472.81;40223 B17472.111;42764 B17472.84;42764 B17472.112;43363 B17472.85;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.89;44229 B17472.115;45600 B17472.151;45600 B17472.161;46195 B17472.93;46326 B17472.117;46852 B17472.155;46852 B17472.171;47161 B17472.97;46884 B17472.119;47489 B17472.152;47489 B17472.162;47603 B17472.101;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-224329) 16777216, degreeTerms% "15412 1;15415 -1;31149 -1;34390 -2;36678 -1;39874 -1;42053 -2;42870 -1;44293 -1;45623 -2;46192 -1;46290 -1;46847 -2;47156 -1;40247 -1;42782 -2;43365 -1;46326 -1;46852 -2;47161 -1;46936 -1;47503 -2;47606 -1;47654 -1;47706 -2;47736 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15415 B17472.131;31149 B17472.138;34390 B17472.78;34390 B17472.135;36678 B17472.79;39874 B17472.109;42053 B17472.158;42053 B17472.185;42870 B17472.81;44293 B17472.125;45623 B17472.86;45623 B17472.126;46192 B17472.87;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.89;40247 B17472.139;42782 B17472.94;42782 B17472.137;43365 B17472.95;46326 B17472.117;46852 B17472.155;46852 B17472.171;47161 B17472.97;46936 B17472.129;47503 B17472.156;47503 B17472.176;47606 B17472.103;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-282681) 16777216, degreeTerms% "15412 1;15414 -1;37978 -1;39800 -2;41905 -1;40223 -1;42764 -2;43363 -1;44293 -1;45623 -2;46192 -1;46290 -1;46847 -2;47156 -1;44612 -1;46558 -2;47333 -1;46884 -1;47489 -2;47603 -1;46936 -1;47503 -2;47606 -1;47654 -1;47706 -2;47736 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15414 B17472.131;37978 B17472.123;39800 B17472.82;39800 B17472.124;41905 B17472.83;40223 B17472.111;42764 B17472.84;42764 B17472.112;43363 B17472.85;44293 B17472.125;45623 B17472.86;45623 B17472.126;46192 B17472.87;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.89;44612 B17472.147;46558 B17472.145;46558 B17472.148;47333 B17472.146;46884 B17472.119;47489 B17472.152;47489 B17472.162;47603 B17472.101;46936 B17472.129;47503 B17472.156;47503 B17472.176;47606 B17472.103;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-86173) 4194304, degreeTerms% "15412 1;15413 -1;37937 -1;39773 -2;41901 -1;44229 -1;45600 -2;46195 -1;40247 -1;42782 -2;43365 -1;46326 -1;46852 -2;47161 -1;44612 -1;46558 -2;47333 -1;46884 -1;47489 -2;47603 -1;46936 -1;47503 -2;47606 -1;47654 -1;47706 -2;47736 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15413 B17472.131;37937 B17472.140;39773 B17472.90;39773 B17472.136;41901 B17472.142;44229 B17472.115;45600 B17472.151;45600 B17472.161;46195 B17472.93;40247 B17472.139;42782 B17472.94;42782 B17472.137;43365 B17472.95;46326 B17472.117;46852 B17472.155;46852 B17472.171;47161 B17472.97;44612 B17472.147;46558 B17472.145;46558 B17472.148;47333 B17472.146;46884 B17472.119;47489 B17472.152;47489 B17472.162;47603 B17472.101;46936 B17472.129;47503 B17472.156;47503 B17472.176;47606 B17472.103;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-31831) 2097152, degreeTerms% "15418 1;15421 -1;27289 -1;30301 -1;34375 -2;36677 -2;42055 -1;42871 -1;39779 -2;41904 -2;42768 -2;43364 -2;45608 -2;46193 -2;46849 -2;47158 -2;46560 -1;47335 -1;47494 -2;47605 -2;47707 -1;47737 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15421 B17472.73;27289 B17472.74;30301 B17472.75;34375 B17472.76;36677 B17472.77;34375 B17472.78;36677 B17472.79;42055 B17472.153;42871 B17472.81;39779 B17472.82;41904 B17472.141;42768 B17472.84;43364 B17472.85;45608 B17472.154;46193 B17472.87;46849 B17472.150;47158 B17472.89;39779 B17472.90;41904 B17472.142;45608 B17472.151;46193 B17472.93;42768 B17472.94;43364 B17472.95;46849 B17472.155;47158 B17472.97;46560 B17472.98;47335 B17472.99;47494 B17472.152;47605 B17472.101;47494 B17472.156;47605 B17472.103;47707 B17472.104;47737 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-31831) 2097152, degreeTerms% "15418 1;15421 -1;27289 -1;30301 -1;34375 -2;36677 -2;42055 -1;42871 -1;39779 -2;41904 -2;42768 -2;43364 -2;45608 -2;46193 -2;46849 -2;47158 -2;46560 -1;47335 -1;47494 -2;47605 -2;47707 -1;47737 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-51557) 8388608, degreeTerms% "15418 1;15420 -1;31122 -1;34375 -2;36677 -1;39876 -1;42055 -2;42871 -1;40226 -1;42768 -2;43364 -1;46295 -2;46849 -4;47158 -2;44238 -1;45608 -2;46193 -1;46889 -1;47494 -2;47605 -1;47655 -1;47707 -2;47737 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15420 B17472.106;31122 B17472.107;34375 B17472.76;34375 B17472.108;36677 B17472.77;39876 B17472.109;42055 B17472.153;42055 B17472.187;42871 B17472.81;40226 B17472.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.89;44238 B17472.115;45608 B17472.151;45608 B17472.161;46193 B17472.93;46295 B17472.117;46849 B17472.155;46849 B17472.171;47158 B17472.97;46889 B17472.119;47494 B17472.152;47494 B17472.162;47605 B17472.101;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-51557) 8388608, degreeTerms% "15418 1;15420 -1;31122 -1;34375 -2;36677 -1;39876 -1;42055 -2;42871 -1;44238 -1;45608 -2;46193 -1;46295 -2;46849 -4;47158 -2;40226 -1;42768 -2;43364 -1;46889 -1;47494 -2;47605 -1;47655 -1;47707 -2;47737 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15420 B17472.106;31122 B17472.107;34375 B17472.76;34375 B17472.108;36677 B17472.77;39876 B17472.109;42055 B17472.153;42055 B17472.187;42871 B17472.81;40226 B17472.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.89;44238 B17472.115;45608 B17472.151;45608 B17472.161;46193 B17472.93;46295 B17472.117;46849 B17472.155;46849 B17472.171;47158 B17472.97;46889 B17472.119;47494 B17472.152;47494 B17472.162;47605 B17472.101;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-443711) 67108864, degreeTerms% "15418 1;15419 -1;37944 -1;39779 -2;41904 -1;40226 -1;42768 -2;43364 -1;44238 -1;45608 -2;46193 -1;46295 -1;46849 -2;47158 -1;44614 -1;46560 -2;47335 -1;46889 -2;47494 -4;47605 -2;47655 -1;47707 -2;47737 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15419 B17472.106;37944 B17472.123;39779 B17472.82;39779 B17472.124;41904 B17472.141;40226 B17472.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;44238 B17472.125;45608 B17472.154;45608 B17472.174;46193 B17472.87;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.89;44614 B17472.127;46560 B17472.98;46560 B17472.128;47335 B17472.99;46889 B17472.119;47494 B17472.152;47494 B17472.162;47605 B17472.101;46889 B17472.129;47494 B17472.156;47494 B17472.176;47605 B17472.103;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-443711) 67108864, degreeTerms% "15418 1;15419 -1;37944 -1;39779 -2;41904 -1;44238 -1;45608 -2;46193 -1;40226 -1;42768 -2;43364 -1;46295 -1;46849 -2;47158 -1;44614 -1;46560 -2;47335 -1;46889 -2;47494 -4;47605 -2;47655 -1;47707 -2;47737 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15419 B17472.106;37944 B17472.123;39779 B17472.82;39779 B17472.124;41904 B17472.141;40226 B17472.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;44238 B17472.125;45608 B17472.154;45608 B17472.174;46193 B17472.87;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.89;44614 B17472.127;46560 B17472.98;46560 B17472.128;47335 B17472.99;46889 B17472.119;47494 B17472.152;47494 B17472.162;47605 B17472.101;46889 B17472.129;47494 B17472.156;47494 B17472.176;47605 B17472.103;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-86877) 4194304, degreeTerms% "15422 1;15426 -1;30659 -1;34422 -1;34460 -1;36692 -1;37653 -2;42389 -2;42574 -2;43387 -2;42444 -1;46856 -1;46884 -1;47163 -1;39986 -1;45728 -1;45895 -1;47248 -1;42655 -2;46956 -2;47389 -2;47607 -2;43434 -1;47192 -1;47654 -1;47759 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15426 B17472.188;30659 B17472.189;34422 B17472.190;34460 B17472.191;36692 B17472.192;37653 B17472.193;42389 B17472.194;42574 B17472.195;43387 B17472.196;37653 B17472.197;42389 B17472.198;42574 B17472.199;43387 B17472.200;42444 B17472.201;46856 B17472.202;46884 B17472.203;47163 B17472.204;39986 B17472.205;45728 B17472.206;45895 B17472.207;47248 B17472.208;42655 B17472.209;46956 B17472.210;47389 B17472.211;47607 B17472.212;42655 B17472.213;46956 B17472.214;47389 B17472.215;47607 B17472.216;43434 B17472.217;47192 B17472.218;47654 B17472.219;47759 B17472.220"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-86877) 4194304, degreeTerms% "15422 1;15426 -1;30659 -1;34422 -1;34460 -1;36692 -1;37653 -2;42389 -2;42574 -2;43387 -2;42444 -1;46856 -1;46884 -1;47163 -1;39986 -1;45728 -1;45895 -1;47248 -1;42655 -2;46956 -2;47389 -2;47607 -2;43434 -1;47192 -1;47654 -1;47759 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1606925) 67108864, degreeTerms% "15422 1;15425 -1;31170 -1;34460 -2;36692 -1;39995 -2;42574 -4;43387 -2;45773 -1;46884 -2;47163 -1;44333 -1;45895 -2;47248 -1;45955 -2;47389 -4;47607 -2;47268 -1;47654 -2;47759 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15425 B17472.221;31170 B17472.222;34460 B17472.191;34460 B17472.223;36692 B17472.192;39995 B17472.224;42574 B17472.195;42574 B17472.225;43387 B17472.196;39995 B17472.226;42574 B17472.199;42574 B17472.227;43387 B17472.200;45773 B17472.228;46884 B17472.203;46884 B17472.229;47163 B17472.204;44333 B17472.230;45895 B17472.207;45895 B17472.231;47248 B17472.208;45955 B17472.232;47389 B17472.211;47389 B17472.233;47607 B17472.212;45955 B17472.234;47389 B17472.215;47389 B17472.235;47607 B17472.216;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1227189) 67108864, degreeTerms% "15422 1;15424 -1;30709 -1;37653 -2;42389 -1;39995 -1;42574 -2;43387 -1;34459 -1;42444 -2;46856 -1;45773 -1;46884 -2;47163 -1;34520 -1;42655 -2;46956 -1;45955 -1;47389 -2;47607 -1;36723 -1;43434 -2;47192 -1;47268 -1;47654 -2;47759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15424 B17472.238;30709 B17472.239;37653 B17472.193;37653 B17472.240;42389 B17472.194;39995 B17472.224;42574 B17472.195;42574 B17472.225;43387 B17472.196;34459 B17472.241;42444 B17472.201;42444 B17472.242;46856 B17472.202;45773 B17472.228;46884 B17472.203;46884 B17472.229;47163 B17472.204;34520 B17472.243;42655 B17472.209;42655 B17472.244;46956 B17472.210;45955 B17472.232;47389 B17472.211;47389 B17472.233;47607 B17472.212;36723 B17472.245;43434 B17472.217;43434 B17472.246;47192 B17472.218;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1227189) 67108864, degreeTerms% "15422 1;15424 -1;30709 -1;37653 -2;42389 -1;39995 -1;42574 -2;43387 -1;34459 -1;42444 -2;46856 -1;45773 -1;46884 -2;47163 -1;34520 -1;42655 -2;46956 -1;45955 -1;47389 -2;47607 -1;36723 -1;43434 -2;47192 -1;47268 -1;47654 -2;47759 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-410569) 16777216, degreeTerms% "15422 1;15423 -1;31184 -1;39986 -2;45728 -1;44333 -1;45895 -2;47248 -1;34520 -2;42655 -4;46956 -2;45955 -2;47389 -4;47607 -2;36723 -1;43434 -2;47192 -1;47268 -1;47654 -2;47759 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15423 B17472.221;31184 B17472.247;39986 B17472.205;39986 B17472.248;45728 B17472.206;44333 B17472.230;45895 B17472.207;45895 B17472.231;47248 B17472.208;34520 B17472.243;42655 B17472.209;42655 B17472.244;46956 B17472.210;45955 B17472.232;47389 B17472.211;47389 B17472.233;47607 B17472.212;34520 B17472.249;42655 B17472.213;42655 B17472.250;46956 B17472.214;45955 B17472.234;47389 B17472.215;47389 B17472.235;47607 B17472.216;36723 B17472.245;43434 B17472.217;43434 B17472.246;47192 B17472.218;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1397845) 67108864, degreeTerms% "15427 1;15433 -1;30660 -1;34423 -1;34461 -1;36693 -1;37646 -1;42390 -1;42561 -1;43388 -1;37654 -1;42391 -1;42575 -1;43389 -1;42408 -1;46857 -1;46885 -1;47164 -1;39979 -1;45730 -1;45896 -1;47249 -1;42570 -1;46906 -1;47368 -1;47608 -1;42651 -1;46950 -1;47390 -1;47609 -1;43404 -1;47178 -1;47627 -1;47760 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15433 B17472.221;30660 B17472.189;34423 B17472.190;34461 B17472.191;36693 B17472.192;37646 B17472.193;42390 B17472.194;42561 B17472.195;43388 B17472.196;37654 B17472.197;42391 B17472.198;42575 B17472.199;43389 B17472.200;42408 B17472.201;46857 B17472.202;46885 B17472.203;47164 B17472.204;39979 B17472.205;45730 B17472.206;45896 B17472.207;47249 B17472.251;42570 B17472.209;46906 B17472.210;47368 B17472.211;47608 B17472.212;42651 B17472.213;46950 B17472.214;47390 B17472.215;47609 B17472.252;43404 B17472.217;47178 B17472.218;47627 B17472.219;47760 B17472.220"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-69155) 8388608, degreeTerms% "15427 1;15432 -1;30663 -1;34423 -1;34467 -1;36693 -1;37657 -1;42390 -1;42582 -1;43388 -1;37661 -1;42391 -1;42585 -1;43389 -1;42419 -1;46857 -1;46891 -1;47164 -1;39989 -1;45730 -1;45903 -1;47249 -1;42595 -1;46906 -1;47392 -1;47608 -1;42657 -1;46950 -1;47400 -1;47609 -1;43415 -1;47178 -1;47639 -1;47760 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15432 B17472.221;30663 B17472.253;34423 B17472.190;34467 B17472.223;36693 B17472.192;37657 B17472.240;42390 B17472.194;42582 B17472.225;43388 B17472.196;37661 B17472.254;42391 B17472.198;42585 B17472.227;43389 B17472.200;42419 B17472.242;46857 B17472.202;46891 B17472.229;47164 B17472.204;39989 B17472.248;45730 B17472.206;45903 B17472.231;47249 B17472.251;42595 B17472.244;46906 B17472.210;47392 B17472.233;47608 B17472.212;42657 B17472.250;46950 B17472.214;47400 B17472.235;47609 B17472.252;43415 B17472.246;47178 B17472.218;47639 B17472.255;47760 B17472.220"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-197379) 16777216, degreeTerms% "15427 1;15431 -1;31171 -1;34461 -1;34467 -1;36693 -1;39981 -1;42561 -1;42582 -1;43388 -1;39996 -1;42575 -1;42585 -1;43389 -1;45756 -1;46885 -1;46891 -1;47164 -1;44334 -1;45896 -1;45903 -1;47249 -1;45916 -1;47368 -1;47392 -1;47608 -1;45954 -1;47390 -1;47400 -1;47609 -1;47261 -1;47627 -1;47639 -1;47760 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15431 B17472.221;31171 B17472.222;34461 B17472.191;34467 B17472.223;36693 B17472.192;39981 B17472.224;42561 B17472.195;42582 B17472.225;43388 B17472.196;39996 B17472.226;42575 B17472.199;42585 B17472.227;43389 B17472.200;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B17472.204;44334 B17472.230;45896 B17472.207;45903 B17472.231;47249 B17472.251;45916 B17472.232;47368 B17472.211;47392 B17472.233;47608 B17472.212;45954 B17472.234;47390 B17472.215;47400 B17472.235;47609 B17472.252;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-797719) 67108864, degreeTerms% "15427 1;15430 -1;30678 -1;37646 -1;37657 -1;42390 -1;39981 -1;42561 -1;42582 -1;43388 -1;34440 -1;42408 -1;42419 -1;46857 -1;45756 -1;46885 -1;46891 -1;47164 -1;34481 -1;42570 -1;42595 -1;46906 -1;45916 -1;47368 -1;47392 -1;47608 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;47627 -1;47639 -1;47760 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15430 B17472.221;30678 B17472.239;37646 B17472.193;37657 B17472.240;42390 B17472.194;39981 B17472.224;42561 B17472.195;42582 B17472.225;43388 B17472.196;34440 B17472.241;42408 B17472.201;42419 B17472.242;46857 B17472.202;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B17472.204;34481 B17472.243;42570 B17472.209;42595 B17472.244;46906 B17472.210;45916 B17472.232;47368 B17472.211;47392 B17472.233;47608 B17472.212;36707 B17472.245;43404 B17472.217;43415 B17472.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-754235) 67108864, degreeTerms% "15427 1;15429 -1;30698 -1;37654 -1;37661 -1;42391 -1;39996 -1;42575 -1;42585 -1;43389 -1;34440 -1;42408 -1;42419 -1;46857 -1;45756 -1;46885 -1;46891 -1;47164 -1;34517 -1;42651 -1;42657 -1;46950 -1;45954 -1;47390 -1;47400 -1;47609 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;47627 -1;47639 -1;47760 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15429 B17472.221;30698 B17472.256;37654 B17472.197;37661 B17472.254;42391 B17472.198;39996 B17472.226;42575 B17472.199;42585 B17472.227;43389 B17472.200;34440 B17472.241;42408 B17472.201;42419 B17472.242;46857 B17472.202;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B17472.204;34517 B17472.249;42651 B17472.213;42657 B17472.250;46950 B17472.214;45954 B17472.234;47390 B17472.215;47400 B17472.235;47609 B17472.252;36707 B17472.245;43404 B17472.217;43415 B17472.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1336949) 67108864, degreeTerms% "15427 1;15428 -1;31180 -1;39979 -1;39989 -1;45730 -1;44334 -1;45896 -1;45903 -1;47249 -1;34481 -1;42570 -1;42595 -1;46906 -1;45916 -1;47368 -1;47392 -1;47608 -1;34517 -1;42651 -1;42657 -1;46950 -1;45954 -1;47390 -1;47400 -1;47609 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;47627 -1;47639 -1;47760 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15428 B17472.221;31180 B17472.247;39979 B17472.205;39989 B17472.248;45730 B17472.206;44334 B17472.230;45896 B17472.207;45903 B17472.231;47249 B17472.251;34481 B17472.243;42570 B17472.209;42595 B17472.244;46906 B17472.210;45916 B17472.232;47368 B17472.211;47392 B17472.233;47608 B17472.212;34517 B17472.249;42651 B17472.213;42657 B17472.250;46950 B17472.214;45954 B17472.234;47390 B17472.215;47400 B17472.235;47609 B17472.252;36707 B17472.245;43404 B17472.217;43415 B17472.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-176773) 67108864, degreeTerms% "15434 1;15439 -1;30661 -1;34424 -1;34462 -1;36694 -1;37655 -2;42392 -2;42576 -2;43390 -2;42440 -1;46859 -1;46887 -1;47165 -1;39948 -1;45729 -1;45885 -1;47249 -1;42625 -2;46933 -2;47376 -2;47609 -2;43426 -1;47188 -1;47645 -1;47761 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15439 B17472.221;30661 B17472.189;34424 B17472.190;34462 B17472.191;36694 B17472.192;37655 B17472.193;42392 B17472.194;42576 B17472.195;43390 B17472.196;37655 B17472.197;42392 B17472.198;42576 B17472.199;43390 B17472.200;42440 B17472.201;46859 B17472.202;46887 B17472.203;47165 B17472.204;39948 B17472.205;45729 B17472.206;45885 B17472.207;47249 B17472.208;42625 B17472.209;46933 B17472.210;47376 B17472.211;47609 B17472.212;42625 B17472.213;46933 B17472.214;47376 B17472.215;47609 B17472.216;43426 B17472.217;47188 B17472.218;47645 B17472.219;47761 B17472.220"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-45277) 16777216, degreeTerms% "15434 1;15438 -1;30664 -1;34424 -1;34468 -1;36694 -1;37662 -2;42392 -2;42586 -2;43390 -2;42446 -1;46859 -1;46892 -1;47165 -1;39957 -1;45729 -1;45901 -1;47249 -1;42633 -2;46933 -2;47398 -2;47609 -2;43430 -1;47188 -1;47651 -1;47761 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15438 B17472.221;30664 B17472.253;34424 B17472.190;34468 B17472.223;36694 B17472.192;37662 B17472.240;42392 B17472.194;42586 B17472.225;43390 B17472.196;37662 B17472.254;42392 B17472.198;42586 B17472.227;43390 B17472.200;42446 B17472.242;46859 B17472.202;46892 B17472.229;47165 B17472.204;39957 B17472.248;45729 B17472.206;45901 B17472.231;47249 B17472.208;42633 B17472.244;46933 B17472.210;47398 B17472.233;47609 B17472.212;42633 B17472.250;46933 B17472.214;47398 B17472.235;47609 B17472.216;43430 B17472.246;47188 B17472.218;47651 B17472.255;47761 B17472.220"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17648
end
