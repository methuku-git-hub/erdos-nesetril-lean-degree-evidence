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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16896
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1122441) 67108864, degreeTerms% "14702 1;14708 -1;26319 -1;30027 -1;30070 -1;36285 -1;33453 -1;36287 -1;41359 -1;42507 -1;33597 -1;41267 -1;36465 -1;42564 -1;45197 -1;45815 -1;45887 -1;46664 -1;37317 -1;41269 -1;41639 -1;45817 -1;41951 -1;42569 -1;46397 -1;46667 -1;42146 -1;46466 -1;43139 -1;46897 -1;46638 -1;46903 -1;47378 -1;47477 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14708 B16896.165;26319 B16896.109;30027 B16896.110;30070 B16896.111;36285 B16896.112;33453 B16896.113;36287 B16896.114;41359 B16896.115;42507 B16896.116;33597 B16896.117;41267 B16896.118;36465 B16896.119;42564 B16896.120;45197 B16896.121;45815 B16896.122;45887 B16896.123;46664 B16896.124;37317 B16896.125;41269 B16896.126;41639 B16896.127;45817 B16896.128;41951 B16896.129;42569 B16896.130;46397 B16896.131;46667 B16896.132;42146 B16896.133;46466 B16896.134;43139 B16896.135;46897 B16896.136;46638 B16896.137;46903 B16896.138;47378 B16896.139;47477 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-275421) 16777216, degreeTerms% "14702 1;14707 -1;26322 -1;30027 -1;33461 -1;36285 -1;30076 -1;36287 -1;41364 -1;42507 -1;37336 -1;41267 -1;41956 -1;42564 -1;41671 -1;45815 -1;46401 -1;46664 -1;33600 -1;41269 -1;45202 -1;45817 -1;36470 -1;42569 -1;45891 -1;46667 -1;42160 -1;46466 -1;46636 -1;46897 -1;43154 -1;46903 -1;47386 -1;47477 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14707 B16896.165;26322 B16896.166;30027 B16896.110;33461 B16896.142;36285 B16896.112;30076 B16896.167;36287 B16896.114;41364 B16896.144;42507 B16896.116;37336 B16896.158;41267 B16896.118;41956 B16896.146;42564 B16896.120;41671 B16896.160;45815 B16896.122;46401 B16896.148;46664 B16896.124;33600 B16896.168;41269 B16896.126;45202 B16896.150;45817 B16896.128;36470 B16896.169;42569 B16896.130;45891 B16896.152;46667 B16896.132;42160 B16896.162;46466 B16896.134;46636 B16896.154;46897 B16896.136;43154 B16896.164;46903 B16896.138;47386 B16896.156;47477 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-539185) 33554432, degreeTerms% "14702 1;14706 -1;27093 -1;30070 -1;33461 -1;36285 -1;38947 -1;41359 -1;41364 -1;42507 -1;34095 -1;36465 -1;41956 -1;42564 -1;45434 -1;45887 -1;46401 -1;46664 -1;39235 -1;41639 -1;45202 -1;45817 -1;45435 -1;46397 -1;45891 -1;46667 -1;42495 -1;43139 -1;46636 -1;46897 -1;47357 -1;47378 -1;47386 -1;47477 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14706 B16896.165;27093 B16896.141;30070 B16896.111;33461 B16896.142;36285 B16896.112;38947 B16896.143;41359 B16896.115;41364 B16896.144;42507 B16896.116;34095 B16896.145;36465 B16896.119;41956 B16896.146;42564 B16896.120;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B16896.124;39235 B16896.149;41639 B16896.127;45202 B16896.150;45817 B16896.128;45435 B16896.151;46397 B16896.131;45891 B16896.152;46667 B16896.132;42495 B16896.153;43139 B16896.135;46636 B16896.154;46897 B16896.136;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-482909) 33554432, degreeTerms% "14702 1;14705 -1;27094 -1;33453 -1;30076 -1;36287 -1;38947 -1;41359 -1;41364 -1;42507 -1;39259 -1;45197 -1;41671 -1;45815 -1;45434 -1;45887 -1;46401 -1;46664 -1;34079 -1;41951 -1;36470 -1;42569 -1;45435 -1;46397 -1;45891 -1;46667 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47378 -1;47386 -1;47477 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14705 B16896.165;27094 B16896.171;33453 B16896.113;30076 B16896.167;36287 B16896.114;38947 B16896.143;41359 B16896.115;41364 B16896.144;42507 B16896.116;39259 B16896.159;45197 B16896.121;41671 B16896.160;45815 B16896.122;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B16896.124;34079 B16896.172;41951 B16896.129;36470 B16896.169;42569 B16896.130;45435 B16896.151;46397 B16896.131;45891 B16896.152;46667 B16896.132;42476 B16896.176;46638 B16896.137;43154 B16896.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1206223) 67108864, degreeTerms% "14702 1;14704 -1;30558 -1;33597 -1;37336 -1;41267 -1;34095 -1;36465 -1;41956 -1;42564 -1;39259 -1;45197 -1;41671 -1;45815 -1;45434 -1;45887 -1;46401 -1;46664 -1;37620 -1;42146 -1;42160 -1;46466 -1;42495 -1;43139 -1;46636 -1;46897 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47378 -1;47386 -1;47477 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14704 B16896.165;30558 B16896.157;33597 B16896.117;37336 B16896.158;41267 B16896.118;34095 B16896.145;36465 B16896.119;41956 B16896.146;42564 B16896.120;39259 B16896.159;45197 B16896.121;41671 B16896.160;45815 B16896.122;45434 B16896.147;45887 B16896.123;46401 B16896.148;46664 B16896.124;37620 B16896.177;42146 B16896.133;42160 B16896.162;46466 B16896.134;42495 B16896.153;43139 B16896.135;46636 B16896.154;46897 B16896.136;42476 B16896.176;46638 B16896.137;43154 B16896.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14702 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-804927) 67108864, degreeTerms% "14702 1;14703 -1;30533 -1;37317 -1;33600 -1;41269 -1;39235 -1;41639 -1;45202 -1;45817 -1;34079 -1;41951 -1;36470 -1;42569 -1;45435 -1;46397 -1;45891 -1;46667 -1;37620 -1;42146 -1;42160 -1;46466 -1;42495 -1;43139 -1;46636 -1;46897 -1;42476 -1;46638 -1;43154 -1;46903 -1;47357 -1;47378 -1;47386 -1;47477 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14703 B16896.165;30533 B16896.173;37317 B16896.125;33600 B16896.168;41269 B16896.126;39235 B16896.149;41639 B16896.127;45202 B16896.150;45817 B16896.128;34079 B16896.172;41951 B16896.129;36470 B16896.169;42569 B16896.130;45435 B16896.151;46397 B16896.131;45891 B16896.152;46667 B16896.132;37620 B16896.177;42146 B16896.133;42160 B16896.162;46466 B16896.134;42495 B16896.153;43139 B16896.135;46636 B16896.154;46897 B16896.136;42476 B16896.176;46638 B16896.137;43154 B16896.164;46903 B16896.138;47357 B16896.155;47378 B16896.139;47386 B16896.156;47477 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-554983) 33554432, degreeTerms% "14709 1;14712 -1;26324 -1;30029 -1;30073 -1;36289 -2;33456 -1;41361 -1;42508 -1;33605 -1;41275 -2;36469 -1;42567 -2;45200 -1;45819 -2;45889 -1;46670 -2;37337 -1;41667 -1;41934 -1;46402 -1;42167 -1;46471 -1;43153 -1;46902 -2;46624 -1;47384 -1;47478 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14712 B16896.108;26324 B16896.109;30029 B16896.110;30073 B16896.111;36289 B16896.112;33456 B16896.113;36289 B16896.114;41361 B16896.115;42508 B16896.116;33605 B16896.117;41275 B16896.118;36469 B16896.119;42567 B16896.120;45200 B16896.121;45819 B16896.122;45889 B16896.123;46670 B16896.124;37337 B16896.125;41275 B16896.126;41667 B16896.127;45819 B16896.128;41934 B16896.129;42567 B16896.130;46402 B16896.131;46670 B16896.132;42167 B16896.133;46471 B16896.134;43153 B16896.135;46902 B16896.136;46624 B16896.137;46902 B16896.138;47384 B16896.139;47478 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-554983) 33554432, degreeTerms% "14709 1;14712 -1;26324 -1;30029 -1;33456 -1;36289 -2;30073 -1;41361 -1;42508 -1;37337 -1;41275 -2;41934 -1;42567 -2;41667 -1;45819 -2;46402 -1;46670 -2;33605 -1;45200 -1;36469 -1;45889 -1;42167 -1;46471 -1;46624 -1;46902 -2;43153 -1;47384 -1;47478 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14712 B16896.108;26324 B16896.109;30029 B16896.110;30073 B16896.111;36289 B16896.112;33456 B16896.113;36289 B16896.114;41361 B16896.115;42508 B16896.116;33605 B16896.117;41275 B16896.118;36469 B16896.119;42567 B16896.120;45200 B16896.121;45819 B16896.122;45889 B16896.123;46670 B16896.124;37337 B16896.125;41275 B16896.126;41667 B16896.127;45819 B16896.128;41934 B16896.129;42567 B16896.130;46402 B16896.131;46670 B16896.132;42167 B16896.133;46471 B16896.134;43153 B16896.135;46902 B16896.136;46624 B16896.137;46902 B16896.138;47384 B16896.139;47478 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-357143) 33554432, degreeTerms% "14709 1;14711 -1;27066 -1;30073 -1;33456 -1;36289 -1;38915 -1;41361 -2;42508 -1;34055 -1;36469 -1;41934 -1;42567 -1;45417 -2;45889 -2;46402 -2;46670 -2;39218 -1;41667 -1;45200 -1;45819 -1;42490 -1;43153 -1;46624 -1;46902 -1;47360 -1;47384 -2;47478 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14711 B16896.108;27066 B16896.141;30073 B16896.111;33456 B16896.142;36289 B16896.112;38915 B16896.143;41361 B16896.115;41361 B16896.144;42508 B16896.116;34055 B16896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B16896.124;39218 B16896.149;41667 B16896.127;45200 B16896.150;45819 B16896.128;45417 B16896.179;46402 B16896.131;45889 B16896.152;46670 B16896.132;42490 B16896.153;43153 B16896.135;46624 B16896.154;46902 B16896.136;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-357143) 33554432, degreeTerms% "14709 1;14711 -1;27066 -1;33456 -1;30073 -1;36289 -1;38915 -1;41361 -2;42508 -1;39218 -1;45200 -1;41667 -1;45819 -1;45417 -2;45889 -2;46402 -2;46670 -2;34055 -1;41934 -1;36469 -1;42567 -1;42490 -1;46624 -1;43153 -1;46902 -1;47360 -1;47384 -2;47478 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14711 B16896.108;27066 B16896.141;30073 B16896.111;33456 B16896.142;36289 B16896.112;38915 B16896.143;41361 B16896.115;41361 B16896.144;42508 B16896.116;34055 B16896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B16896.124;39218 B16896.149;41667 B16896.127;45200 B16896.150;45819 B16896.128;45417 B16896.179;46402 B16896.131;45889 B16896.152;46670 B16896.132;42490 B16896.153;43153 B16896.135;46624 B16896.154;46902 B16896.136;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-456721) 33554432, degreeTerms% "14709 1;14710 -1;30562 -1;33605 -1;37337 -1;41275 -1;34055 -1;36469 -1;41934 -1;42567 -1;39218 -1;45200 -1;41667 -1;45819 -1;45417 -1;45889 -1;46402 -1;46670 -1;37640 -1;42167 -2;46471 -1;42490 -2;43153 -2;46624 -2;46902 -2;47360 -1;47384 -2;47478 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14710 B16896.108;30562 B16896.157;33605 B16896.117;37337 B16896.158;41275 B16896.118;34055 B16896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;39218 B16896.159;45200 B16896.121;41667 B16896.160;45819 B16896.122;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B16896.124;37640 B16896.161;42167 B16896.133;42167 B16896.162;46471 B16896.134;42490 B16896.153;43153 B16896.135;46624 B16896.154;46902 B16896.136;42490 B16896.163;46624 B16896.137;43153 B16896.164;46902 B16896.138;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14709 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-456721) 33554432, degreeTerms% "14709 1;14710 -1;30562 -1;37337 -1;33605 -1;41275 -1;39218 -1;41667 -1;45200 -1;45819 -1;34055 -1;41934 -1;36469 -1;42567 -1;45417 -1;46402 -1;45889 -1;46670 -1;37640 -1;42167 -2;46471 -1;42490 -2;43153 -2;46624 -2;46902 -2;47360 -1;47384 -2;47478 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14710 B16896.108;30562 B16896.157;33605 B16896.117;37337 B16896.158;41275 B16896.118;34055 B16896.145;36469 B16896.119;41934 B16896.146;42567 B16896.120;39218 B16896.159;45200 B16896.121;41667 B16896.160;45819 B16896.122;45417 B16896.178;45889 B16896.123;46402 B16896.148;46670 B16896.124;37640 B16896.161;42167 B16896.133;42167 B16896.162;46471 B16896.134;42490 B16896.153;43153 B16896.135;46624 B16896.154;46902 B16896.136;42490 B16896.163;46624 B16896.137;43153 B16896.164;46902 B16896.138;47360 B16896.155;47384 B16896.139;47384 B16896.156;47478 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-760531) 67108864, degreeTerms% "14713 1;14719 -1;26325 -1;30030 -1;30074 -1;36290 -1;33462 -1;36291 -1;41363 -1;42510 -1;33604 -1;41276 -1;36468 -1;42568 -1;45206 -1;45820 -1;45890 -1;46671 -1;37333 -1;41273 -1;41665 -1;45821 -1;41957 -1;42573 -1;46406 -1;46674 -1;42163 -1;46470 -1;43150 -1;46901 -1;46640 -1;46905 -1;47385 -1;47479 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14719 B16896.165;26325 B16896.109;30030 B16896.110;30074 B16896.111;36290 B16896.112;33462 B16896.113;36291 B16896.114;41363 B16896.115;42510 B16896.116;33604 B16896.117;41276 B16896.118;36468 B16896.119;42568 B16896.120;45206 B16896.121;45820 B16896.122;45890 B16896.123;46671 B16896.124;37333 B16896.125;41273 B16896.126;41665 B16896.127;45821 B16896.128;41957 B16896.129;42573 B16896.130;46406 B16896.131;46674 B16896.132;42163 B16896.133;46470 B16896.180;43150 B16896.135;46901 B16896.136;46640 B16896.137;46905 B16896.138;47385 B16896.139;47479 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-285599) 16777216, degreeTerms% "14713 1;14718 -1;26326 -1;30030 -1;33457 -1;36290 -1;30078 -1;36291 -1;41366 -1;42510 -1;37338 -1;41276 -1;41942 -1;42568 -1;41672 -1;45820 -1;46404 -1;46671 -1;33601 -1;41273 -1;45199 -1;45821 -1;36471 -1;42573 -1;45893 -1;46674 -1;42161 -1;46470 -1;46616 -1;46901 -1;43156 -1;46905 -1;47388 -1;47479 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14718 B16896.165;26326 B16896.166;30030 B16896.110;33457 B16896.142;36290 B16896.112;30078 B16896.167;36291 B16896.114;41366 B16896.144;42510 B16896.116;37338 B16896.158;41276 B16896.118;41942 B16896.181;42568 B16896.120;41672 B16896.160;45820 B16896.122;46404 B16896.148;46671 B16896.124;33601 B16896.168;41273 B16896.126;45199 B16896.150;45821 B16896.128;36471 B16896.169;42573 B16896.130;45893 B16896.152;46674 B16896.132;42161 B16896.162;46470 B16896.180;46616 B16896.182;46901 B16896.136;43156 B16896.164;46905 B16896.138;47388 B16896.156;47479 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1023811) 67108864, degreeTerms% "14713 1;14717 -1;27075 -1;30074 -1;33457 -1;36290 -1;38933 -1;41363 -1;41366 -1;42510 -1;34045 -1;36468 -1;41942 -1;42568 -1;45428 -1;45890 -1;46404 -1;46671 -1;39197 -1;41665 -1;45199 -1;45821 -1;45437 -1;46406 -1;45893 -1;46674 -1;42463 -1;43150 -1;46616 -1;46901 -1;47361 -1;47385 -1;47388 -1;47479 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14717 B16896.165;27075 B16896.141;30074 B16896.111;33457 B16896.142;36290 B16896.112;38933 B16896.143;41363 B16896.115;41366 B16896.144;42510 B16896.116;34045 B16896.145;36468 B16896.119;41942 B16896.181;42568 B16896.120;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B16896.124;39197 B16896.149;41665 B16896.127;45199 B16896.150;45821 B16896.128;45437 B16896.151;46406 B16896.131;45893 B16896.152;46674 B16896.132;42463 B16896.153;43150 B16896.135;46616 B16896.182;46901 B16896.136;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32783) 2097152, degreeTerms% "14713 1;14716 -1;27096 -1;33462 -1;30078 -1;36291 -1;38933 -1;41363 -1;41366 -1;42510 -1;39260 -1;45206 -1;41672 -1;45820 -1;45428 -1;45890 -1;46404 -1;46671 -1;34085 -1;41957 -1;36471 -1;42573 -1;45437 -1;46406 -1;45893 -1;46674 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;47385 -1;47388 -1;47479 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14716 B16896.165;27096 B16896.171;33462 B16896.113;30078 B16896.167;36291 B16896.114;38933 B16896.143;41363 B16896.115;41366 B16896.144;42510 B16896.116;39260 B16896.159;45206 B16896.121;41672 B16896.160;45820 B16896.122;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B16896.124;34085 B16896.172;41957 B16896.129;36471 B16896.169;42573 B16896.130;45437 B16896.151;46406 B16896.131;45893 B16896.152;46674 B16896.132;42485 B16896.176;46640 B16896.137;43156 B16896.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows16960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1010463) 67108864, degreeTerms% "14713 1;14715 -1;30561 -1;33604 -1;37338 -1;41276 -1;34045 -1;36468 -1;41942 -1;42568 -1;39260 -1;45206 -1;41672 -1;45820 -1;45428 -1;45890 -1;46404 -1;46671 -1;37628 -1;42163 -1;42161 -1;46470 -1;42463 -1;43150 -1;46616 -1;46901 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;47385 -1;47388 -1;47479 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14715 B16896.165;30561 B16896.157;33604 B16896.117;37338 B16896.158;41276 B16896.118;34045 B16896.145;36468 B16896.119;41942 B16896.181;42568 B16896.120;39260 B16896.159;45206 B16896.121;41672 B16896.160;45820 B16896.122;45428 B16896.178;45890 B16896.123;46404 B16896.148;46671 B16896.124;37628 B16896.177;42163 B16896.133;42161 B16896.162;46470 B16896.180;42463 B16896.153;43150 B16896.135;46616 B16896.182;46901 B16896.136;42485 B16896.176;46640 B16896.137;43156 B16896.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-872191) 67108864, degreeTerms% "14713 1;14714 -1;30542 -1;37333 -1;33601 -1;41273 -1;39197 -1;41665 -1;45199 -1;45821 -1;34085 -1;41957 -1;36471 -1;42573 -1;45437 -1;46406 -1;45893 -1;46674 -1;37628 -1;42163 -1;42161 -1;46470 -1;42463 -1;43150 -1;46616 -1;46901 -1;42485 -1;46640 -1;43156 -1;46905 -1;47361 -1;47385 -1;47388 -1;47479 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14714 B16896.165;30542 B16896.173;37333 B16896.125;33601 B16896.168;41273 B16896.126;39197 B16896.149;41665 B16896.127;45199 B16896.150;45821 B16896.128;34085 B16896.172;41957 B16896.129;36471 B16896.169;42573 B16896.130;45437 B16896.151;46406 B16896.131;45893 B16896.152;46674 B16896.132;37628 B16896.177;42163 B16896.133;42161 B16896.162;46470 B16896.180;42463 B16896.153;43150 B16896.135;46616 B16896.182;46901 B16896.136;42485 B16896.176;46640 B16896.137;43156 B16896.164;46905 B16896.138;47361 B16896.183;47385 B16896.139;47388 B16896.156;47479 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-248835) 16777216, degreeTerms% "14720 1;14726 -1;26327 -1;30031 -1;30090 -1;36292 -1;33440 -1;36319 -1;41355 -1;42511 -1;33617 -1;41289 -1;36481 -1;42599 -1;45171 -1;45823 -1;45905 -1;46689 -1;37339 -1;41327 -1;41673 -1;45853 -1;41924 -1;42620 -1;46394 -1;46725 -1;42168 -1;46492 -1;43159 -1;46918 -1;46600 -1;46926 -1;47401 -1;47480 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14726 B16896.165;26327 B16896.109;30031 B16896.110;30090 B16896.111;36292 B16896.112;33440 B16896.113;36319 B16896.114;41355 B16896.184;42511 B16896.116;33617 B16896.117;41289 B16896.118;36481 B16896.119;42599 B16896.120;45171 B16896.121;45823 B16896.122;45905 B16896.123;46689 B16896.124;37339 B16896.125;41327 B16896.126;41673 B16896.127;45853 B16896.128;41924 B16896.129;42620 B16896.130;46394 B16896.185;46725 B16896.132;42168 B16896.133;46492 B16896.134;43159 B16896.135;46918 B16896.136;46600 B16896.137;46926 B16896.138;47401 B16896.139;47480 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2686061) 67108864, degreeTerms% "14720 1;14725 -1;26361 -1;30031 -1;33508 -1;36292 -1;30117 -1;36319 -1;41384 -1;42511 -1;37384 -1;41289 -1;41969 -1;42599 -1;41700 -1;45823 -1;46426 -1;46689 -1;33652 -1;41327 -1;45256 -1;45853 -1;36491 -1;42620 -1;45925 -1;46725 -1;42220 -1;46492 -1;46651 -1;46918 -1;43172 -1;46926 -1;47419 -1;47480 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14725 B16896.165;26361 B16896.166;30031 B16896.110;33508 B16896.142;36292 B16896.112;30117 B16896.167;36319 B16896.114;41384 B16896.144;42511 B16896.116;37384 B16896.158;41289 B16896.118;41969 B16896.146;42599 B16896.120;41700 B16896.160;45823 B16896.122;46426 B16896.148;46689 B16896.124;33652 B16896.168;41327 B16896.126;45256 B16896.150;45853 B16896.128;36491 B16896.169;42620 B16896.130;45925 B16896.152;46725 B16896.132;42220 B16896.162;46492 B16896.134;46651 B16896.154;46918 B16896.136;43172 B16896.164;46926 B16896.138;47419 B16896.156;47480 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1204131) 67108864, degreeTerms% "14720 1;14724 -1;27103 -1;30090 -1;33508 -1;36292 -1;38918 -1;41355 -1;41384 -1;42511 -1;34101 -1;36481 -1;41969 -1;42599 -1;45444 -1;45905 -1;46426 -1;46689 -1;39261 -1;41673 -1;45256 -1;45853 -1;45407 -1;46394 -1;45925 -1;46725 -1;42501 -1;43159 -1;46651 -1;46918 -1;47362 -1;47401 -1;47419 -1;47480 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14724 B16896.165;27103 B16896.141;30090 B16896.111;33508 B16896.142;36292 B16896.112;38918 B16896.170;41355 B16896.184;41384 B16896.144;42511 B16896.116;34101 B16896.145;36481 B16896.119;41969 B16896.146;42599 B16896.120;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B16896.124;39261 B16896.149;41673 B16896.127;45256 B16896.150;45853 B16896.128;45407 B16896.151;46394 B16896.185;45925 B16896.152;46725 B16896.132;42501 B16896.153;43159 B16896.135;46651 B16896.154;46918 B16896.136;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-817359) 67108864, degreeTerms% "14720 1;14723 -1;27052 -1;33440 -1;30117 -1;36319 -1;38918 -1;41355 -1;41384 -1;42511 -1;39201 -1;45171 -1;41700 -1;45823 -1;45444 -1;45905 -1;46426 -1;46689 -1;34026 -1;41924 -1;36491 -1;42620 -1;45407 -1;46394 -1;45925 -1;46725 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;47401 -1;47419 -1;47480 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14723 B16896.165;27052 B16896.171;33440 B16896.113;30117 B16896.167;36319 B16896.114;38918 B16896.170;41355 B16896.184;41384 B16896.144;42511 B16896.116;39201 B16896.159;45171 B16896.121;41700 B16896.160;45823 B16896.122;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B16896.124;34026 B16896.172;41924 B16896.129;36491 B16896.169;42620 B16896.130;45407 B16896.151;46394 B16896.185;45925 B16896.152;46725 B16896.132;42467 B16896.163;46600 B16896.137;43172 B16896.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-139341) 8388608, degreeTerms% "14720 1;14722 -1;30570 -1;33617 -1;37384 -1;41289 -1;34101 -1;36481 -1;41969 -1;42599 -1;39201 -1;45171 -1;41700 -1;45823 -1;45444 -1;45905 -1;46426 -1;46689 -1;37641 -1;42168 -1;42220 -1;46492 -1;42501 -1;43159 -1;46651 -1;46918 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;47401 -1;47419 -1;47480 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14722 B16896.165;30570 B16896.157;33617 B16896.117;37384 B16896.158;41289 B16896.118;34101 B16896.145;36481 B16896.119;41969 B16896.146;42599 B16896.120;39201 B16896.159;45171 B16896.121;41700 B16896.160;45823 B16896.122;45444 B16896.147;45905 B16896.123;46426 B16896.148;46689 B16896.124;37641 B16896.161;42168 B16896.133;42220 B16896.162;46492 B16896.134;42501 B16896.153;43159 B16896.135;46651 B16896.154;46918 B16896.136;42467 B16896.163;46600 B16896.137;43172 B16896.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14720 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1250283) 67108864, degreeTerms% "14720 1;14721 -1;30575 -1;37339 -1;33652 -1;41327 -1;39261 -1;41673 -1;45256 -1;45853 -1;34026 -1;41924 -1;36491 -1;42620 -1;45407 -1;46394 -1;45925 -1;46725 -1;37641 -1;42168 -1;42220 -1;46492 -1;42501 -1;43159 -1;46651 -1;46918 -1;42467 -1;46600 -1;43172 -1;46926 -1;47362 -1;47401 -1;47419 -1;47480 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14721 B16896.165;30575 B16896.173;37339 B16896.125;33652 B16896.168;41327 B16896.126;39261 B16896.149;41673 B16896.127;45256 B16896.150;45853 B16896.128;34026 B16896.172;41924 B16896.129;36491 B16896.169;42620 B16896.130;45407 B16896.151;46394 B16896.185;45925 B16896.152;46725 B16896.132;37641 B16896.161;42168 B16896.133;42220 B16896.162;46492 B16896.134;42501 B16896.153;43159 B16896.135;46651 B16896.154;46918 B16896.136;42467 B16896.163;46600 B16896.137;43172 B16896.164;46926 B16896.138;47362 B16896.186;47401 B16896.139;47419 B16896.156;47480 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-173135) 67108864, degreeTerms% "14727 1;14733 -1;26328 -1;30032 -1;30080 -1;36293 -1;33443 -1;36321 -1;41357 -1;42513 -1;33587 -1;41278 -1;36457 -1;42576 -1;45172 -1;45824 -1;45896 -1;46690 -1;37340 -1;41328 -1;41652 -1;45855 -1;41928 -1;42626 -1;46398 -1;46728 -1;42135 -1;46455 -1;43131 -1;46887 -1;46607 -1;46934 -1;47390 -1;47481 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14733 B16896.165;26328 B16896.109;30032 B16896.110;30080 B16896.111;36293 B16896.112;33443 B16896.113;36321 B16896.114;41357 B16896.184;42513 B16896.116;33587 B16896.117;41278 B16896.118;36457 B16896.119;42576 B16896.120;45172 B16896.121;45824 B16896.122;45896 B16896.123;46690 B16896.124;37340 B16896.125;41328 B16896.126;41652 B16896.127;45855 B16896.128;41928 B16896.187;42626 B16896.130;46398 B16896.185;46728 B16896.132;42135 B16896.133;46455 B16896.134;43131 B16896.135;46887 B16896.136;46607 B16896.188;46934 B16896.138;47390 B16896.139;47481 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-976855) 67108864, degreeTerms% "14727 1;14732 -1;26363 -1;30032 -1;33509 -1;36293 -1;30122 -1;36321 -1;41389 -1;42513 -1;37369 -1;41278 -1;41967 -1;42576 -1;41703 -1;45824 -1;46427 -1;46690 -1;33655 -1;41328 -1;45257 -1;45855 -1;36496 -1;42626 -1;45929 -1;46728 -1;42215 -1;46455 -1;46632 -1;46887 -1;43178 -1;46934 -1;47421 -1;47481 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14732 B16896.165;26363 B16896.166;30032 B16896.110;33509 B16896.142;36293 B16896.112;30122 B16896.167;36321 B16896.114;41389 B16896.144;42513 B16896.116;37369 B16896.158;41278 B16896.118;41967 B16896.146;42576 B16896.120;41703 B16896.160;45824 B16896.122;46427 B16896.148;46690 B16896.124;33655 B16896.168;41328 B16896.126;45257 B16896.150;45855 B16896.128;36496 B16896.169;42626 B16896.130;45929 B16896.152;46728 B16896.132;42215 B16896.162;46455 B16896.134;46632 B16896.154;46887 B16896.136;43178 B16896.164;46934 B16896.138;47421 B16896.189;47481 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-174043) 8388608, degreeTerms% "14727 1;14731 -1;27098 -1;30080 -1;33509 -1;36293 -1;38928 -1;41357 -1;41389 -1;42513 -1;34074 -1;36457 -1;41967 -1;42576 -1;45441 -1;45896 -1;46427 -1;46690 -1;39254 -1;41652 -1;45257 -1;45855 -1;45416 -1;46398 -1;45929 -1;46728 -1;42466 -1;43131 -1;46632 -1;46887 -1;47357 -1;47390 -1;47421 -1;47481 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14731 B16896.165;27098 B16896.141;30080 B16896.111;33509 B16896.142;36293 B16896.112;38928 B16896.170;41357 B16896.184;41389 B16896.144;42513 B16896.116;34074 B16896.145;36457 B16896.119;41967 B16896.146;42576 B16896.120;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B16896.124;39254 B16896.149;41652 B16896.127;45257 B16896.150;45855 B16896.128;45416 B16896.151;46398 B16896.185;45929 B16896.152;46728 B16896.132;42466 B16896.174;43131 B16896.135;46632 B16896.154;46887 B16896.136;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-319271) 67108864, degreeTerms% "14727 1;14730 -1;27061 -1;33443 -1;30122 -1;36321 -1;38928 -1;41357 -1;41389 -1;42513 -1;39205 -1;45172 -1;41703 -1;45824 -1;45441 -1;45896 -1;46427 -1;46690 -1;34037 -1;41928 -1;36496 -1;42626 -1;45416 -1;46398 -1;45929 -1;46728 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47390 -1;47421 -1;47481 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14730 B16896.165;27061 B16896.171;33443 B16896.113;30122 B16896.167;36321 B16896.114;38928 B16896.170;41357 B16896.184;41389 B16896.144;42513 B16896.116;39205 B16896.159;45172 B16896.121;41703 B16896.160;45824 B16896.122;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B16896.124;34037 B16896.172;41928 B16896.187;36496 B16896.169;42626 B16896.130;45416 B16896.151;46398 B16896.185;45929 B16896.152;46728 B16896.132;42476 B16896.163;46607 B16896.188;43178 B16896.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-426643) 33554432, degreeTerms% "14727 1;14729 -1;30525 -1;33587 -1;37369 -1;41278 -1;34074 -1;36457 -1;41967 -1;42576 -1;39205 -1;45172 -1;41703 -1;45824 -1;45441 -1;45896 -1;46427 -1;46690 -1;37611 -1;42135 -1;42215 -1;46455 -1;42466 -1;43131 -1;46632 -1;46887 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47390 -1;47421 -1;47481 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14729 B16896.165;30525 B16896.157;33587 B16896.117;37369 B16896.158;41278 B16896.118;34074 B16896.145;36457 B16896.119;41967 B16896.146;42576 B16896.120;39205 B16896.159;45172 B16896.121;41703 B16896.160;45824 B16896.122;45441 B16896.147;45896 B16896.123;46427 B16896.148;46690 B16896.124;37611 B16896.161;42135 B16896.133;42215 B16896.162;46455 B16896.134;42466 B16896.174;43131 B16896.135;46632 B16896.154;46887 B16896.136;42476 B16896.163;46607 B16896.188;43178 B16896.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14727 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-440539) 33554432, degreeTerms% "14727 1;14728 -1;30578 -1;37340 -1;33655 -1;41328 -1;39254 -1;41652 -1;45257 -1;45855 -1;34037 -1;41928 -1;36496 -1;42626 -1;45416 -1;46398 -1;45929 -1;46728 -1;37611 -1;42135 -1;42215 -1;46455 -1;42466 -1;43131 -1;46632 -1;46887 -1;42476 -1;46607 -1;43178 -1;46934 -1;47357 -1;47390 -1;47421 -1;47481 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14728 B16896.165;30578 B16896.173;37340 B16896.125;33655 B16896.168;41328 B16896.126;39254 B16896.149;41652 B16896.127;45257 B16896.150;45855 B16896.128;34037 B16896.172;41928 B16896.187;36496 B16896.169;42626 B16896.130;45416 B16896.151;46398 B16896.185;45929 B16896.152;46728 B16896.132;37611 B16896.161;42135 B16896.133;42215 B16896.162;46455 B16896.134;42466 B16896.174;43131 B16896.135;46632 B16896.154;46887 B16896.136;42476 B16896.163;46607 B16896.188;43178 B16896.164;46934 B16896.138;47357 B16896.175;47390 B16896.139;47421 B16896.189;47481 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-724491) 67108864, degreeTerms% "14734 1;14740 -1;26329 -1;30033 -1;30091 -1;36294 -1;33442 -1;36320 -1;41358 -1;42514 -1;33608 -1;41290 -1;36474 -1;42600 -1;45174 -1;45825 -1;45907 -1;46691 -1;37318 -1;41320 -1;41640 -1;45854 -1;41927 -1;42624 -1;46396 -1;46727 -1;42147 -1;46474 -1;43140 -1;46910 -1;46604 -1;46930 -1;47402 -1;47482 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14740 B16896.165;26329 B16896.109;30033 B16896.110;30091 B16896.111;36294 B16896.112;33442 B16896.113;36320 B16896.114;41358 B16896.184;42514 B16896.116;33608 B16896.117;41290 B16896.118;36474 B16896.119;42600 B16896.120;45174 B16896.121;45825 B16896.122;45907 B16896.123;46691 B16896.124;37318 B16896.125;41320 B16896.126;41640 B16896.127;45854 B16896.128;41927 B16896.187;42624 B16896.130;46396 B16896.185;46727 B16896.132;42147 B16896.133;46474 B16896.134;43140 B16896.135;46910 B16896.136;46604 B16896.188;46930 B16896.138;47402 B16896.139;47482 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-110551) 8388608, degreeTerms% "14734 1;14739 -1;26362 -1;30033 -1;33510 -1;36294 -1;30121 -1;36320 -1;41388 -1;42514 -1;37385 -1;41290 -1;41970 -1;42600 -1;41705 -1;45825 -1;46428 -1;46691 -1;33637 -1;41320 -1;45249 -1;45854 -1;36494 -1;42624 -1;45928 -1;46727 -1;42193 -1;46474 -1;46645 -1;46910 -1;43175 -1;46930 -1;47420 -1;47482 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14739 B16896.165;26362 B16896.166;30033 B16896.110;33510 B16896.142;36294 B16896.112;30121 B16896.167;36320 B16896.114;41388 B16896.144;42514 B16896.116;37385 B16896.158;41290 B16896.118;41970 B16896.146;42600 B16896.120;41705 B16896.160;45825 B16896.122;46428 B16896.148;46691 B16896.124;33637 B16896.168;41320 B16896.126;45249 B16896.150;45854 B16896.128;36494 B16896.169;42624 B16896.130;45928 B16896.152;46727 B16896.132;42193 B16896.162;46474 B16896.134;46645 B16896.154;46910 B16896.136;43175 B16896.164;46930 B16896.138;47420 B16896.189;47482 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-499905) 33554432, degreeTerms% "14734 1;14738 -1;27104 -1;30091 -1;33510 -1;36294 -1;38927 -1;41358 -1;41388 -1;42514 -1;34099 -1;36474 -1;41970 -1;42600 -1;45445 -1;45907 -1;46428 -1;46691 -1;39236 -1;41640 -1;45249 -1;45854 -1;45415 -1;46396 -1;45928 -1;46727 -1;42496 -1;43140 -1;46645 -1;46910 -1;47363 -1;47402 -1;47420 -1;47482 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14738 B16896.165;27104 B16896.141;30091 B16896.111;33510 B16896.142;36294 B16896.112;38927 B16896.170;41358 B16896.184;41388 B16896.144;42514 B16896.116;34099 B16896.145;36474 B16896.119;41970 B16896.146;42600 B16896.120;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B16896.124;39236 B16896.149;41640 B16896.127;45249 B16896.150;45854 B16896.128;45415 B16896.151;46396 B16896.185;45928 B16896.152;46727 B16896.132;42496 B16896.153;43140 B16896.135;46645 B16896.154;46910 B16896.136;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-800365) 67108864, degreeTerms% "14734 1;14737 -1;27060 -1;33442 -1;30121 -1;36320 -1;38927 -1;41358 -1;41388 -1;42514 -1;39210 -1;45174 -1;41705 -1;45825 -1;45445 -1;45907 -1;46428 -1;46691 -1;34031 -1;41927 -1;36494 -1;42624 -1;45415 -1;46396 -1;45928 -1;46727 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;47402 -1;47420 -1;47482 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14737 B16896.165;27060 B16896.171;33442 B16896.113;30121 B16896.167;36320 B16896.114;38927 B16896.170;41358 B16896.184;41388 B16896.144;42514 B16896.116;39210 B16896.159;45174 B16896.121;41705 B16896.160;45825 B16896.122;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B16896.124;34031 B16896.172;41927 B16896.187;36494 B16896.169;42624 B16896.130;45415 B16896.151;46396 B16896.185;45928 B16896.152;46727 B16896.132;42470 B16896.163;46604 B16896.188;43175 B16896.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210975) 16777216, degreeTerms% "14734 1;14736 -1;30565 -1;33608 -1;37385 -1;41290 -1;34099 -1;36474 -1;41970 -1;42600 -1;39210 -1;45174 -1;41705 -1;45825 -1;45445 -1;45907 -1;46428 -1;46691 -1;37622 -1;42147 -1;42193 -1;46474 -1;42496 -1;43140 -1;46645 -1;46910 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;47402 -1;47420 -1;47482 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14736 B16896.165;30565 B16896.157;33608 B16896.117;37385 B16896.158;41290 B16896.118;34099 B16896.145;36474 B16896.119;41970 B16896.146;42600 B16896.120;39210 B16896.159;45174 B16896.121;41705 B16896.160;45825 B16896.122;45445 B16896.147;45907 B16896.123;46428 B16896.148;46691 B16896.124;37622 B16896.177;42147 B16896.133;42193 B16896.162;46474 B16896.134;42496 B16896.153;43140 B16896.135;46645 B16896.154;46910 B16896.136;42470 B16896.163;46604 B16896.188;43175 B16896.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14734 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-67873) 8388608, degreeTerms% "14734 1;14735 -1;30536 -1;37318 -1;33637 -1;41320 -1;39236 -1;41640 -1;45249 -1;45854 -1;34031 -1;41927 -1;36494 -1;42624 -1;45415 -1;46396 -1;45928 -1;46727 -1;37622 -1;42147 -1;42193 -1;46474 -1;42496 -1;43140 -1;46645 -1;46910 -1;42470 -1;46604 -1;43175 -1;46930 -1;47363 -1;47402 -1;47420 -1;47482 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14735 B16896.165;30536 B16896.173;37318 B16896.125;33637 B16896.168;41320 B16896.126;39236 B16896.149;41640 B16896.127;45249 B16896.150;45854 B16896.128;34031 B16896.172;41927 B16896.187;36494 B16896.169;42624 B16896.130;45415 B16896.151;46396 B16896.185;45928 B16896.152;46727 B16896.132;37622 B16896.177;42147 B16896.133;42193 B16896.162;46474 B16896.134;42496 B16896.153;43140 B16896.135;46645 B16896.154;46910 B16896.136;42470 B16896.163;46604 B16896.188;43175 B16896.164;46930 B16896.138;47363 B16896.175;47402 B16896.139;47420 B16896.189;47482 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-241823) 67108864, degreeTerms% "14741 1;14744 -1;26331 -1;30035 -1;30093 -1;36295 -2;33448 -1;41361 -1;42515 -1;33622 -1;41293 -2;36483 -1;42601 -2;45181 -1;45826 -2;45908 -1;46692 -2;37345 -1;41676 -1;41930 -1;46402 -1;42176 -1;46495 -1;43161 -1;46919 -2;46606 -1;47405 -1;47483 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14744 B16896.108;26331 B16896.109;30035 B16896.110;30093 B16896.111;36295 B16896.112;33448 B16896.113;36295 B16896.114;41361 B16896.184;42515 B16896.116;33622 B16896.117;41293 B16896.118;36483 B16896.119;42601 B16896.120;45181 B16896.121;45826 B16896.122;45908 B16896.123;46692 B16896.124;37345 B16896.125;41293 B16896.126;41676 B16896.127;45826 B16896.128;41930 B16896.129;42601 B16896.130;46402 B16896.185;46692 B16896.132;42176 B16896.133;46495 B16896.134;43161 B16896.135;46919 B16896.136;46606 B16896.137;46919 B16896.138;47405 B16896.139;47483 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-241823) 67108864, degreeTerms% "14741 1;14744 -1;26331 -1;30035 -1;33448 -1;36295 -2;30093 -1;41361 -1;42515 -1;37345 -1;41293 -2;41930 -1;42601 -2;41676 -1;45826 -2;46402 -1;46692 -2;33622 -1;45181 -1;36483 -1;45908 -1;42176 -1;46495 -1;46606 -1;46919 -2;43161 -1;47405 -1;47483 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14744 B16896.108;26331 B16896.109;30035 B16896.110;30093 B16896.111;36295 B16896.112;33448 B16896.113;36295 B16896.114;41361 B16896.184;42515 B16896.116;33622 B16896.117;41293 B16896.118;36483 B16896.119;42601 B16896.120;45181 B16896.121;45826 B16896.122;45908 B16896.123;46692 B16896.124;37345 B16896.125;41293 B16896.126;41676 B16896.127;45826 B16896.128;41930 B16896.129;42601 B16896.130;46402 B16896.185;46692 B16896.132;42176 B16896.133;46495 B16896.134;43161 B16896.135;46919 B16896.136;46606 B16896.137;46919 B16896.138;47405 B16896.139;47483 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (144661) 33554432, degreeTerms% "14741 1;14743 -1;27058 -1;30093 -1;33448 -1;36295 -1;38921 -1;41361 -2;42515 -1;34036 -1;36483 -1;41930 -1;42601 -1;45413 -2;45908 -2;46402 -2;46692 -2;39209 -1;41676 -1;45181 -1;45826 -1;42475 -1;43161 -1;46606 -1;46919 -1;47365 -1;47405 -2;47483 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14743 B16896.108;27058 B16896.141;30093 B16896.111;33448 B16896.142;36295 B16896.112;38921 B16896.143;41361 B16896.184;41361 B16896.190;42515 B16896.116;34036 B16896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B16896.124;39209 B16896.149;41676 B16896.127;45181 B16896.150;45826 B16896.128;45413 B16896.151;46402 B16896.185;45908 B16896.152;46692 B16896.132;42475 B16896.153;43161 B16896.135;46606 B16896.154;46919 B16896.136;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (144661) 33554432, degreeTerms% "14741 1;14743 -1;27058 -1;33448 -1;30093 -1;36295 -1;38921 -1;41361 -2;42515 -1;39209 -1;45181 -1;41676 -1;45826 -1;45413 -2;45908 -2;46402 -2;46692 -2;34036 -1;41930 -1;36483 -1;42601 -1;42475 -1;46606 -1;43161 -1;46919 -1;47365 -1;47405 -2;47483 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14743 B16896.108;27058 B16896.141;30093 B16896.111;33448 B16896.142;36295 B16896.112;38921 B16896.143;41361 B16896.184;41361 B16896.190;42515 B16896.116;34036 B16896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B16896.124;39209 B16896.149;41676 B16896.127;45181 B16896.150;45826 B16896.128;45413 B16896.151;46402 B16896.185;45908 B16896.152;46692 B16896.132;42475 B16896.153;43161 B16896.135;46606 B16896.154;46919 B16896.136;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (255207) 67108864, degreeTerms% "14741 1;14742 -1;30571 -1;33622 -1;37345 -1;41293 -1;34036 -1;36483 -1;41930 -1;42601 -1;39209 -1;45181 -1;41676 -1;45826 -1;45413 -1;45908 -1;46402 -1;46692 -1;37642 -1;42176 -2;46495 -1;42475 -2;43161 -2;46606 -2;46919 -2;47365 -1;47405 -2;47483 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14742 B16896.108;30571 B16896.157;33622 B16896.117;37345 B16896.158;41293 B16896.118;34036 B16896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;39209 B16896.159;45181 B16896.121;41676 B16896.160;45826 B16896.122;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B16896.124;37642 B16896.161;42176 B16896.133;42176 B16896.162;46495 B16896.134;42475 B16896.153;43161 B16896.135;46606 B16896.154;46919 B16896.136;42475 B16896.163;46606 B16896.137;43161 B16896.164;46919 B16896.138;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14741 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (255207) 67108864, degreeTerms% "14741 1;14742 -1;30571 -1;37345 -1;33622 -1;41293 -1;39209 -1;41676 -1;45181 -1;45826 -1;34036 -1;41930 -1;36483 -1;42601 -1;45413 -1;46402 -1;45908 -1;46692 -1;37642 -1;42176 -2;46495 -1;42475 -2;43161 -2;46606 -2;46919 -2;47365 -1;47405 -2;47483 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14742 B16896.108;30571 B16896.157;33622 B16896.117;37345 B16896.158;41293 B16896.118;34036 B16896.145;36483 B16896.119;41930 B16896.146;42601 B16896.120;39209 B16896.159;45181 B16896.121;41676 B16896.160;45826 B16896.122;45413 B16896.147;45908 B16896.123;46402 B16896.191;46692 B16896.124;37642 B16896.161;42176 B16896.133;42176 B16896.162;46495 B16896.134;42475 B16896.153;43161 B16896.135;46606 B16896.154;46919 B16896.136;42475 B16896.163;46606 B16896.137;43161 B16896.164;46919 B16896.138;47365 B16896.192;47405 B16896.139;47405 B16896.156;47483 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1349315) 67108864, degreeTerms% "14745 1;14751 -1;26332 -1;30036 -1;30097 -1;36296 -1;33450 -1;36311 -1;41366 -1;42517 -1;33619 -1;41292 -1;36487 -1;42605 -1;45179 -1;45827 -1;45912 -1;46694 -1;37346 -1;41303 -1;41681 -1;45846 -1;41931 -1;42611 -1;46404 -1;46715 -1;42170 -1;46478 -1;43163 -1;46922 -1;46605 -1;46911 -1;47408 -1;47484 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14751 B16896.165;26332 B16896.109;30036 B16896.110;30097 B16896.111;36296 B16896.112;33450 B16896.113;36311 B16896.114;41366 B16896.184;42517 B16896.116;33619 B16896.117;41292 B16896.118;36487 B16896.119;42605 B16896.120;45179 B16896.121;45827 B16896.122;45912 B16896.123;46694 B16896.124;37346 B16896.125;41303 B16896.126;41681 B16896.127;45846 B16896.128;41931 B16896.129;42611 B16896.130;46404 B16896.185;46715 B16896.132;42170 B16896.133;46478 B16896.180;43163 B16896.135;46922 B16896.136;46605 B16896.137;46911 B16896.138;47408 B16896.139;47484 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1459313) 67108864, degreeTerms% "14745 1;14750 -1;26348 -1;30036 -1;33469 -1;36296 -1;30102 -1;36311 -1;41377 -1;42517 -1;37324 -1;41292 -1;41957 -1;42605 -1;41643 -1;45827 -1;46414 -1;46694 -1;33613 -1;41303 -1;45214 -1;45846 -1;36475 -1;42611 -1;45918 -1;46715 -1;42155 -1;46478 -1;46640 -1;46922 -1;43142 -1;46911 -1;47413 -1;47484 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14750 B16896.165;26348 B16896.166;30036 B16896.110;33469 B16896.142;36296 B16896.112;30102 B16896.167;36311 B16896.114;41377 B16896.190;42517 B16896.116;37324 B16896.158;41292 B16896.118;41957 B16896.181;42605 B16896.120;41643 B16896.160;45827 B16896.122;46414 B16896.191;46694 B16896.124;33613 B16896.168;41303 B16896.126;45214 B16896.150;45846 B16896.128;36475 B16896.169;42611 B16896.130;45918 B16896.152;46715 B16896.132;42155 B16896.162;46478 B16896.180;46640 B16896.182;46922 B16896.136;43142 B16896.164;46911 B16896.138;47413 B16896.156;47484 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2000551) 67108864, degreeTerms% "14745 1;14749 -1;27105 -1;30097 -1;33469 -1;36296 -1;38926 -1;41366 -1;41377 -1;42517 -1;34081 -1;36487 -1;41957 -1;42605 -1;45446 -1;45912 -1;46414 -1;46694 -1;39262 -1;41681 -1;45214 -1;45846 -1;45414 -1;46404 -1;45918 -1;46715 -1;42477 -1;43163 -1;46640 -1;46922 -1;47364 -1;47408 -1;47413 -1;47484 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14749 B16896.165;27105 B16896.141;30097 B16896.111;33469 B16896.142;36296 B16896.112;38926 B16896.170;41366 B16896.184;41377 B16896.190;42517 B16896.116;34081 B16896.145;36487 B16896.119;41957 B16896.181;42605 B16896.120;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B16896.124;39262 B16896.149;41681 B16896.127;45214 B16896.150;45846 B16896.128;45414 B16896.151;46404 B16896.185;45918 B16896.152;46715 B16896.132;42477 B16896.174;43163 B16896.135;46640 B16896.182;46922 B16896.136;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-93087) 8388608, degreeTerms% "14745 1;14748 -1;27059 -1;33450 -1;30102 -1;36311 -1;38926 -1;41366 -1;41377 -1;42517 -1;39204 -1;45179 -1;41643 -1;45827 -1;45446 -1;45912 -1;46414 -1;46694 -1;34035 -1;41931 -1;36475 -1;42611 -1;45414 -1;46404 -1;45918 -1;46715 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;47408 -1;47413 -1;47484 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14748 B16896.165;27059 B16896.171;33450 B16896.113;30102 B16896.167;36311 B16896.114;38926 B16896.170;41366 B16896.184;41377 B16896.190;42517 B16896.116;39204 B16896.159;45179 B16896.121;41643 B16896.160;45827 B16896.122;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B16896.124;34035 B16896.172;41931 B16896.129;36475 B16896.169;42611 B16896.130;45414 B16896.151;46404 B16896.185;45918 B16896.152;46715 B16896.132;42473 B16896.163;46605 B16896.137;43142 B16896.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-226353) 16777216, degreeTerms% "14745 1;14747 -1;30535 -1;33619 -1;37324 -1;41292 -1;34081 -1;36487 -1;41957 -1;42605 -1;39204 -1;45179 -1;41643 -1;45827 -1;45446 -1;45912 -1;46414 -1;46694 -1;37621 -1;42170 -1;42155 -1;46478 -1;42477 -1;43163 -1;46640 -1;46922 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;47408 -1;47413 -1;47484 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14747 B16896.165;30535 B16896.157;33619 B16896.117;37324 B16896.158;41292 B16896.118;34081 B16896.145;36487 B16896.119;41957 B16896.181;42605 B16896.120;39204 B16896.159;45179 B16896.121;41643 B16896.160;45827 B16896.122;45446 B16896.147;45912 B16896.123;46414 B16896.191;46694 B16896.124;37621 B16896.161;42170 B16896.133;42155 B16896.162;46478 B16896.180;42477 B16896.174;43163 B16896.135;46640 B16896.182;46922 B16896.136;42473 B16896.163;46605 B16896.137;43142 B16896.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14745 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1397597) 67108864, degreeTerms% "14745 1;14746 -1;30566 -1;37346 -1;33613 -1;41303 -1;39262 -1;41681 -1;45214 -1;45846 -1;34035 -1;41931 -1;36475 -1;42611 -1;45414 -1;46404 -1;45918 -1;46715 -1;37621 -1;42170 -1;42155 -1;46478 -1;42477 -1;43163 -1;46640 -1;46922 -1;42473 -1;46605 -1;43142 -1;46911 -1;47364 -1;47408 -1;47413 -1;47484 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14746 B16896.165;30566 B16896.173;37346 B16896.125;33613 B16896.168;41303 B16896.126;39262 B16896.149;41681 B16896.127;45214 B16896.150;45846 B16896.128;34035 B16896.172;41931 B16896.129;36475 B16896.169;42611 B16896.130;45414 B16896.151;46404 B16896.185;45918 B16896.152;46715 B16896.132;37621 B16896.161;42170 B16896.133;42155 B16896.162;46478 B16896.180;42477 B16896.174;43163 B16896.135;46640 B16896.182;46922 B16896.136;42473 B16896.163;46605 B16896.137;43142 B16896.164;46911 B16896.138;47364 B16896.186;47408 B16896.139;47413 B16896.156;47484 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows16992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-48349) 4194304, degreeTerms% "14752 1;14758 -1;26333 -1;30037 -1;30098 -1;36297 -1;33449 -1;36303 -1;41367 -1;42518 -1;33625 -1;41294 -1;36490 -1;42607 -1;45182 -1;45828 -1;45913 -1;46695 -1;37342 -1;41282 -1;41679 -1;45836 -1;41929 -1;42578 -1;46403 -1;46704 -1;42174 -1;46459 -1;43165 -1;46925 -1;46603 -1;46888 -1;47409 -1;47485 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14758 B16896.165;26333 B16896.109;30037 B16896.110;30098 B16896.111;36297 B16896.112;33449 B16896.113;36303 B16896.114;41367 B16896.184;42518 B16896.116;33625 B16896.117;41294 B16896.118;36490 B16896.119;42607 B16896.120;45182 B16896.121;45828 B16896.122;45913 B16896.123;46695 B16896.124;37342 B16896.125;41282 B16896.126;41679 B16896.127;45836 B16896.128;41929 B16896.129;42578 B16896.130;46403 B16896.185;46704 B16896.132;42174 B16896.133;46459 B16896.180;43165 B16896.135;46925 B16896.136;46603 B16896.137;46888 B16896.138;47409 B16896.139;47485 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-58371) 33554432, degreeTerms% "14752 1;14757 -1;26340 -1;30037 -1;33478 -1;36297 -1;30083 -1;36303 -1;41370 -1;42518 -1;37354 -1;41294 -1;41964 -1;42607 -1;41655 -1;45828 -1;46421 -1;46695 -1;33592 -1;41282 -1;45193 -1;45836 -1;36458 -1;42578 -1;45898 -1;46704 -1;42143 -1;46459 -1;46654 -1;46925 -1;43133 -1;46888 -1;47395 -1;47485 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14757 B16896.165;26340 B16896.166;30037 B16896.110;33478 B16896.142;36297 B16896.112;30083 B16896.167;36303 B16896.114;41370 B16896.144;42518 B16896.116;37354 B16896.158;41294 B16896.118;41964 B16896.181;42607 B16896.120;41655 B16896.160;45828 B16896.122;46421 B16896.148;46695 B16896.124;33592 B16896.168;41282 B16896.126;45193 B16896.150;45836 B16896.128;36458 B16896.169;42578 B16896.130;45898 B16896.152;46704 B16896.132;42143 B16896.162;46459 B16896.180;46654 B16896.154;46925 B16896.136;43133 B16896.164;46888 B16896.138;47395 B16896.156;47485 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-741739) 33554432, degreeTerms% "14752 1;14756 -1;27106 -1;30098 -1;33478 -1;36297 -1;38925 -1;41367 -1;41370 -1;42518 -1;34102 -1;36490 -1;41964 -1;42607 -1;45447 -1;45913 -1;46421 -1;46695 -1;39243 -1;41679 -1;45193 -1;45836 -1;45412 -1;46403 -1;45898 -1;46704 -1;42500 -1;43165 -1;46654 -1;46925 -1;47359 -1;47409 -1;47395 -1;47485 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14756 B16896.165;27106 B16896.141;30098 B16896.111;33478 B16896.142;36297 B16896.112;38925 B16896.170;41367 B16896.184;41370 B16896.144;42518 B16896.116;34102 B16896.145;36490 B16896.119;41964 B16896.181;42607 B16896.120;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B16896.124;39243 B16896.149;41679 B16896.127;45193 B16896.150;45836 B16896.128;45412 B16896.151;46403 B16896.185;45898 B16896.152;46704 B16896.132;42500 B16896.174;43165 B16896.135;46654 B16896.154;46925 B16896.136;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-197105) 67108864, degreeTerms% "14752 1;14755 -1;27057 -1;33449 -1;30083 -1;36303 -1;38925 -1;41367 -1;41370 -1;42518 -1;39207 -1;45182 -1;41655 -1;45828 -1;45447 -1;45913 -1;46421 -1;46695 -1;34030 -1;41929 -1;36458 -1;42578 -1;45412 -1;46403 -1;45898 -1;46704 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;47485 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14755 B16896.165;27057 B16896.171;33449 B16896.113;30083 B16896.167;36303 B16896.114;38925 B16896.170;41367 B16896.184;41370 B16896.144;42518 B16896.116;39207 B16896.159;45182 B16896.121;41655 B16896.160;45828 B16896.122;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B16896.124;34030 B16896.172;41929 B16896.129;36458 B16896.169;42578 B16896.130;45412 B16896.151;46403 B16896.185;45898 B16896.152;46704 B16896.132;42459 B16896.176;46603 B16896.137;43133 B16896.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-146553) 33554432, degreeTerms% "14752 1;14754 -1;30574 -1;33625 -1;37354 -1;41294 -1;34102 -1;36490 -1;41964 -1;42607 -1;39207 -1;45182 -1;41655 -1;45828 -1;45447 -1;45913 -1;46421 -1;46695 -1;37612 -1;42174 -1;42143 -1;46459 -1;42500 -1;43165 -1;46654 -1;46925 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;47485 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14754 B16896.165;30574 B16896.157;33625 B16896.117;37354 B16896.158;41294 B16896.118;34102 B16896.145;36490 B16896.119;41964 B16896.181;42607 B16896.120;39207 B16896.159;45182 B16896.121;41655 B16896.160;45828 B16896.122;45447 B16896.147;45913 B16896.123;46421 B16896.148;46695 B16896.124;37612 B16896.177;42174 B16896.133;42143 B16896.162;46459 B16896.180;42500 B16896.174;43165 B16896.135;46654 B16896.154;46925 B16896.136;42459 B16896.176;46603 B16896.137;43133 B16896.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14752 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-649953) 67108864, degreeTerms% "14752 1;14753 -1;30526 -1;37342 -1;33592 -1;41282 -1;39243 -1;41679 -1;45193 -1;45836 -1;34030 -1;41929 -1;36458 -1;42578 -1;45412 -1;46403 -1;45898 -1;46704 -1;37612 -1;42174 -1;42143 -1;46459 -1;42500 -1;43165 -1;46654 -1;46925 -1;42459 -1;46603 -1;43133 -1;46888 -1;47359 -1;47409 -1;47395 -1;47485 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14753 B16896.165;30526 B16896.173;37342 B16896.125;33592 B16896.168;41282 B16896.126;39243 B16896.149;41679 B16896.127;45193 B16896.150;45836 B16896.128;34030 B16896.172;41929 B16896.129;36458 B16896.169;42578 B16896.130;45412 B16896.151;46403 B16896.185;45898 B16896.152;46704 B16896.132;37612 B16896.177;42174 B16896.133;42143 B16896.162;46459 B16896.180;42500 B16896.174;43165 B16896.135;46654 B16896.154;46925 B16896.136;42459 B16896.176;46603 B16896.137;43133 B16896.164;46888 B16896.138;47359 B16896.193;47409 B16896.139;47395 B16896.156;47485 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (104855) 67108864, degreeTerms% "14759 1;14765 -1;26334 -1;30039 -1;30094 -1;36298 -1;33445 -1;36322 -1;41360 -1;42519 -1;33624 -1;41298 -1;36485 -1;42603 -1;45177 -1;45829 -1;45909 -1;46697 -1;37347 -1;41332 -1;41677 -1;45856 -1;41925 -1;42622 -1;46399 -1;46730 -1;42177 -1;46497 -1;43162 -1;46921 -1;46602 -1;46929 -1;47406 -1;47486 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14765 B16896.165;26334 B16896.109;30039 B16896.110;30094 B16896.111;36298 B16896.112;33445 B16896.113;36322 B16896.114;41360 B16896.184;42519 B16896.116;33624 B16896.117;41298 B16896.118;36485 B16896.119;42603 B16896.120;45177 B16896.121;45829 B16896.122;45909 B16896.123;46697 B16896.124;37347 B16896.125;41332 B16896.126;41677 B16896.127;45856 B16896.128;41925 B16896.129;42622 B16896.130;46399 B16896.185;46730 B16896.132;42177 B16896.133;46497 B16896.134;43162 B16896.135;46921 B16896.136;46602 B16896.137;46929 B16896.138;47406 B16896.139;47486 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-345087) 67108864, degreeTerms% "14759 1;14764 -1;26364 -1;30039 -1;33493 -1;36298 -1;30118 -1;36322 -1;41385 -1;42519 -1;37386 -1;41298 -1;41937 -1;42603 -1;41701 -1;45829 -1;46429 -1;46697 -1;33654 -1;41332 -1;45238 -1;45856 -1;36493 -1;42622 -1;45926 -1;46730 -1;42221 -1;46497 -1;46626 -1;46921 -1;43174 -1;46929 -1;47420 -1;47486 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14764 B16896.165;26364 B16896.166;30039 B16896.110;33493 B16896.142;36298 B16896.112;30118 B16896.167;36322 B16896.114;41385 B16896.144;42519 B16896.116;37386 B16896.158;41298 B16896.118;41937 B16896.146;42603 B16896.120;41701 B16896.160;45829 B16896.122;46429 B16896.148;46697 B16896.124;33654 B16896.168;41332 B16896.126;45238 B16896.150;45856 B16896.128;36493 B16896.169;42622 B16896.130;45926 B16896.152;46730 B16896.132;42221 B16896.162;46497 B16896.134;46626 B16896.154;46921 B16896.136;43174 B16896.164;46929 B16896.138;47420 B16896.156;47486 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-29499) 16777216, degreeTerms% "14759 1;14763 -1;27068 -1;30094 -1;33493 -1;36298 -1;38912 -1;41360 -1;41385 -1;42519 -1;34057 -1;36485 -1;41937 -1;42603 -1;45415 -1;45909 -1;46429 -1;46697 -1;39219 -1;41677 -1;45238 -1;45856 -1;45408 -1;46399 -1;45926 -1;46730 -1;42491 -1;43162 -1;46626 -1;46921 -1;47363 -1;47406 -1;47420 -1;47486 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14763 B16896.165;27068 B16896.141;30094 B16896.111;33493 B16896.142;36298 B16896.112;38912 B16896.170;41360 B16896.184;41385 B16896.144;42519 B16896.116;34057 B16896.145;36485 B16896.119;41937 B16896.146;42603 B16896.120;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B16896.124;39219 B16896.149;41677 B16896.127;45238 B16896.150;45856 B16896.128;45408 B16896.151;46399 B16896.185;45926 B16896.152;46730 B16896.132;42491 B16896.153;43162 B16896.135;46626 B16896.154;46921 B16896.136;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-629559) 67108864, degreeTerms% "14759 1;14762 -1;27053 -1;33445 -1;30118 -1;36322 -1;38912 -1;41360 -1;41385 -1;42519 -1;39202 -1;45177 -1;41701 -1;45829 -1;45415 -1;45909 -1;46429 -1;46697 -1;34028 -1;41925 -1;36493 -1;42622 -1;45408 -1;46399 -1;45926 -1;46730 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47406 -1;47420 -1;47486 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14762 B16896.165;27053 B16896.171;33445 B16896.113;30118 B16896.167;36322 B16896.114;38912 B16896.170;41360 B16896.184;41385 B16896.144;42519 B16896.116;39202 B16896.159;45177 B16896.121;41701 B16896.160;45829 B16896.122;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B16896.124;34028 B16896.172;41925 B16896.129;36493 B16896.169;42622 B16896.130;45408 B16896.151;46399 B16896.185;45926 B16896.152;46730 B16896.132;42469 B16896.163;46602 B16896.137;43174 B16896.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-682661) 67108864, degreeTerms% "14759 1;14761 -1;30573 -1;33624 -1;37386 -1;41298 -1;34057 -1;36485 -1;41937 -1;42603 -1;39202 -1;45177 -1;41701 -1;45829 -1;45415 -1;45909 -1;46429 -1;46697 -1;37643 -1;42177 -1;42221 -1;46497 -1;42491 -1;43162 -1;46626 -1;46921 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47406 -1;47420 -1;47486 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14761 B16896.165;30573 B16896.157;33624 B16896.117;37386 B16896.158;41298 B16896.118;34057 B16896.145;36485 B16896.119;41937 B16896.146;42603 B16896.120;39202 B16896.159;45177 B16896.121;41701 B16896.160;45829 B16896.122;45415 B16896.178;45909 B16896.123;46429 B16896.148;46697 B16896.124;37643 B16896.161;42177 B16896.133;42221 B16896.162;46497 B16896.134;42491 B16896.153;43162 B16896.135;46626 B16896.154;46921 B16896.136;42469 B16896.163;46602 B16896.137;43174 B16896.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14759 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-728475) 67108864, degreeTerms% "14759 1;14760 -1;30577 -1;37347 -1;33654 -1;41332 -1;39219 -1;41677 -1;45238 -1;45856 -1;34028 -1;41925 -1;36493 -1;42622 -1;45408 -1;46399 -1;45926 -1;46730 -1;37643 -1;42177 -1;42221 -1;46497 -1;42491 -1;43162 -1;46626 -1;46921 -1;42469 -1;46602 -1;43174 -1;46929 -1;47363 -1;47406 -1;47420 -1;47486 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14760 B16896.165;30577 B16896.173;37347 B16896.125;33654 B16896.168;41332 B16896.126;39219 B16896.149;41677 B16896.127;45238 B16896.150;45856 B16896.128;34028 B16896.172;41925 B16896.129;36493 B16896.169;42622 B16896.130;45408 B16896.151;46399 B16896.185;45926 B16896.152;46730 B16896.132;37643 B16896.161;42177 B16896.133;42221 B16896.162;46497 B16896.134;42491 B16896.153;43162 B16896.135;46626 B16896.154;46921 B16896.136;42469 B16896.163;46602 B16896.137;43174 B16896.164;46929 B16896.138;47363 B16896.194;47406 B16896.139;47420 B16896.156;47486 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-150197) 67108864, degreeTerms% "14766 1;14772 -1;26335 -1;30040 -1;30095 -1;36299 -1;33451 -1;36324 -1;41362 -1;42521 -1;33623 -1;41299 -1;36484 -1;42604 -1;45183 -1;45830 -1;45911 -1;46698 -1;37343 -1;41330 -1;41675 -1;45858 -1;41930 -1;42628 -1;46405 -1;46734 -1;42173 -1;46496 -1;43160 -1;46920 -1;46606 -1;46932 -1;47407 -1;47487 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14772 B16896.165;26335 B16896.109;30040 B16896.110;30095 B16896.111;36299 B16896.112;33451 B16896.113;36324 B16896.114;41362 B16896.184;42521 B16896.116;33623 B16896.117;41299 B16896.118;36484 B16896.119;42604 B16896.120;45183 B16896.121;45830 B16896.122;45911 B16896.123;46698 B16896.124;37343 B16896.125;41330 B16896.126;41675 B16896.127;45858 B16896.128;41930 B16896.187;42628 B16896.130;46405 B16896.185;46734 B16896.132;42173 B16896.133;46496 B16896.134;43160 B16896.135;46920 B16896.136;46606 B16896.188;46932 B16896.138;47407 B16896.139;47487 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1017209) 67108864, degreeTerms% "14766 1;14771 -1;26366 -1;30040 -1;33499 -1;36299 -1;30123 -1;36324 -1;41390 -1;42521 -1;37387 -1;41299 -1;41948 -1;42604 -1;41706 -1;45830 -1;46431 -1;46698 -1;33643 -1;41330 -1;45231 -1;45858 -1;36495 -1;42628 -1;45930 -1;46734 -1;42200 -1;46496 -1;46618 -1;46920 -1;43177 -1;46932 -1;47422 -1;47487 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14771 B16896.165;26366 B16896.166;30040 B16896.110;33499 B16896.142;36299 B16896.112;30123 B16896.167;36324 B16896.114;41390 B16896.144;42521 B16896.116;37387 B16896.158;41299 B16896.118;41948 B16896.181;42604 B16896.120;41706 B16896.160;45830 B16896.122;46431 B16896.148;46698 B16896.124;33643 B16896.168;41330 B16896.126;45231 B16896.150;45858 B16896.128;36495 B16896.169;42628 B16896.130;45930 B16896.152;46734 B16896.132;42200 B16896.162;46496 B16896.134;46618 B16896.182;46920 B16896.136;43177 B16896.164;46932 B16896.138;47422 B16896.156;47487 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-808633) 67108864, degreeTerms% "14766 1;14770 -1;27077 -1;30095 -1;33499 -1;36299 -1;38922 -1;41362 -1;41390 -1;42521 -1;34047 -1;36484 -1;41948 -1;42604 -1;45426 -1;45911 -1;46431 -1;46698 -1;39198 -1;41675 -1;45231 -1;45858 -1;45417 -1;46405 -1;45930 -1;46734 -1;42464 -1;43160 -1;46618 -1;46920 -1;47360 -1;47407 -1;47422 -1;47487 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14770 B16896.165;27077 B16896.141;30095 B16896.111;33499 B16896.142;36299 B16896.112;38922 B16896.170;41362 B16896.184;41390 B16896.144;42521 B16896.116;34047 B16896.145;36484 B16896.119;41948 B16896.181;42604 B16896.120;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B16896.124;39198 B16896.149;41675 B16896.127;45231 B16896.150;45858 B16896.128;45417 B16896.151;46405 B16896.185;45930 B16896.152;46734 B16896.132;42464 B16896.153;43160 B16896.135;46618 B16896.182;46920 B16896.136;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-329589) 33554432, degreeTerms% "14766 1;14769 -1;27062 -1;33451 -1;30123 -1;36324 -1;38922 -1;41362 -1;41390 -1;42521 -1;39211 -1;45183 -1;41706 -1;45830 -1;45426 -1;45911 -1;46431 -1;46698 -1;34032 -1;41930 -1;36495 -1;42628 -1;45417 -1;46405 -1;45930 -1;46734 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47407 -1;47422 -1;47487 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14769 B16896.165;27062 B16896.171;33451 B16896.113;30123 B16896.167;36324 B16896.114;38922 B16896.170;41362 B16896.184;41390 B16896.144;42521 B16896.116;39211 B16896.159;45183 B16896.121;41706 B16896.160;45830 B16896.122;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B16896.124;34032 B16896.172;41930 B16896.187;36495 B16896.169;42628 B16896.130;45417 B16896.151;46405 B16896.185;45930 B16896.152;46734 B16896.132;42472 B16896.163;46606 B16896.188;43177 B16896.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17008
end
