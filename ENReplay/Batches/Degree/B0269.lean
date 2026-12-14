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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17088
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103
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
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1140757) 67108864, degreeTerms% "14974 1;14976 -1;31081 -1;33791 -1;39064 -1;41427 -1;34218 -1;36555 -1;41985 -1;42721 -1;44195 -1;45273 -1;45475 -1;45982 -1;45476 -1;45992 -1;46579 -1;46808 -1;40090 -1;42311 -1;46245 -1;46544 -1;42596 -1;43237 -1;46682 -1;47007 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47468 -1;47527 -1;47582 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14976 B17088.80;31081 B17088.141;33791 B17088.89;39064 B17088.117;41427 B17088.90;34218 B17088.131;36555 B17088.91;41985 B17088.155;42721 B17088.92;44195 B17088.138;45273 B17088.163;45475 B17088.119;45982 B17088.94;45476 B17088.132;45992 B17088.95;46579 B17088.168;46808 B17088.96;40090 B17088.142;42311 B17088.147;46245 B17088.157;46544 B17088.106;42596 B17088.135;43237 B17088.107;46682 B17088.126;47007 B17088.108;46643 B17088.140;47344 B17088.148;47380 B17088.127;47453 B17088.110;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-394559) 67108864, degreeTerms% "14974 1;14975 -1;36852 -1;37467 -1;39376 -1;41760 -1;39378 -1;41781 -1;45354 -1;46055 -1;40015 -1;42281 -1;42590 -1;43209 -1;46207 -1;46517 -1;46679 -1;46976 -1;40090 -1;42311 -1;46245 -1;46544 -1;42596 -1;43237 -1;46682 -1;47007 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47468 -1;47527 -1;47582 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14975 B17088.80;36852 B17088.143;37467 B17088.97;39376 B17088.121;41760 B17088.98;39378 B17088.133;41781 B17088.99;45354 B17088.122;46055 B17088.100;40015 B17088.139;42281 B17088.101;42590 B17088.123;43209 B17088.102;46207 B17088.134;46517 B17088.164;46679 B17088.124;46976 B17088.104;40090 B17088.142;42311 B17088.147;46245 B17088.157;46544 B17088.106;42596 B17088.135;43237 B17088.107;46682 B17088.126;47007 B17088.108;46643 B17088.140;47344 B17088.148;47380 B17088.127;47453 B17088.110;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-536915) 33554432, degreeTerms% "14981 1;14987 -1;26399 -1;30175 -1;30188 -1;36358 -1;33751 -1;36532 -1;41423 -1;42700 -1;33788 -1;41427 -1;36559 -1;42725 -1;45271 -1;45983 -1;45996 -1;46810 -1;37468 -1;41761 -1;41786 -1;46057 -1;42282 -1;43210 -1;46519 -1;46978 -1;42305 -1;46544 -1;43239 -1;47010 -1;47343 -1;47455 -1;47471 -1;47583 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14987 B17088.80;26399 B17088.81;30175 B17088.82;30188 B17088.83;36358 B17088.84;33751 B17088.85;36532 B17088.86;41423 B17088.162;42700 B17088.88;33788 B17088.89;41427 B17088.149;36559 B17088.91;42725 B17088.92;45271 B17088.163;45983 B17088.94;45996 B17088.95;46810 B17088.96;37468 B17088.97;41761 B17088.98;41786 B17088.99;46057 B17088.100;42282 B17088.101;43210 B17088.102;46519 B17088.164;46978 B17088.104;42305 B17088.147;46544 B17088.150;43239 B17088.107;47010 B17088.108;47343 B17088.148;47455 B17088.110;47471 B17088.111;47583 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1010805) 67108864, degreeTerms% "14981 1;14986 -1;27145 -1;30175 -1;34001 -1;36358 -1;34233 -1;36532 -1;41996 -1;42700 -1;39041 -1;41427 -1;42016 -1;42725 -1;45487 -1;45983 -1;46587 -1;46810 -1;39386 -1;41761 -1;45386 -1;46057 -1;42611 -1;43210 -1;46715 -1;46978 -1;46211 -1;46544 -1;46753 -1;47010 -1;47382 -1;47455 -1;47528 -1;47583 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14986 B17088.80;27145 B17088.113;30175 B17088.82;34001 B17088.114;36358 B17088.84;34233 B17088.115;36532 B17088.86;41996 B17088.167;42700 B17088.88;39041 B17088.117;41427 B17088.149;42016 B17088.155;42725 B17088.92;45487 B17088.119;45983 B17088.94;46587 B17088.120;46810 B17088.96;39386 B17088.121;41761 B17088.98;45386 B17088.122;46057 B17088.100;42611 B17088.123;43210 B17088.102;46715 B17088.124;46978 B17088.104;46211 B17088.157;46544 B17088.150;46753 B17088.126;47010 B17088.108;47382 B17088.127;47455 B17088.110;47528 B17088.128;47583 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-860985) 67108864, degreeTerms% "14981 1;14985 -1;27183 -1;30188 -1;34001 -1;36358 -1;39093 -1;41423 -1;41996 -1;42700 -1;34263 -1;36559 -1;42016 -1;42725 -1;45535 -1;45996 -1;46587 -1;46810 -1;39431 -1;41786 -1;45386 -1;46057 -1;46209 -1;46519 -1;46715 -1;46978 -1;42634 -1;43239 -1;46753 -1;47010 -1;47416 -1;47471 -1;47528 -1;47583 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14985 B17088.80;27183 B17088.129;30188 B17088.83;34001 B17088.114;36358 B17088.84;39093 B17088.130;41423 B17088.162;41996 B17088.167;42700 B17088.88;34263 B17088.131;36559 B17088.91;42016 B17088.155;42725 B17088.92;45535 B17088.132;45996 B17088.95;46587 B17088.120;46810 B17088.96;39431 B17088.133;41786 B17088.99;45386 B17088.122;46057 B17088.100;46209 B17088.134;46519 B17088.164;46715 B17088.124;46978 B17088.104;42634 B17088.135;43239 B17088.107;46753 B17088.126;47010 B17088.108;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1011309) 67108864, degreeTerms% "14981 1;14984 -1;31027 -1;33751 -1;34233 -1;36532 -1;39093 -1;41423 -1;41996 -1;42700 -1;44190 -1;45271 -1;45487 -1;45983 -1;45535 -1;45996 -1;46587 -1;46810 -1;40016 -1;42282 -1;42611 -1;43210 -1;46209 -1;46519 -1;46715 -1;46978 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47471 -1;47528 -1;47583 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14984 B17088.80;31027 B17088.137;33751 B17088.85;34233 B17088.115;36532 B17088.86;39093 B17088.130;41423 B17088.162;41996 B17088.167;42700 B17088.88;44190 B17088.138;45271 B17088.163;45487 B17088.119;45983 B17088.94;45535 B17088.132;45996 B17088.95;46587 B17088.120;46810 B17088.96;40016 B17088.139;42282 B17088.101;42611 B17088.123;43210 B17088.102;46209 B17088.134;46519 B17088.164;46715 B17088.124;46978 B17088.104;46639 B17088.140;47343 B17088.148;47382 B17088.127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-655169) 67108864, degreeTerms% "14981 1;14983 -1;31035 -1;33788 -1;39041 -1;41427 -1;34263 -1;36559 -1;42016 -1;42725 -1;44190 -1;45271 -1;45487 -1;45983 -1;45535 -1;45996 -1;46587 -1;46810 -1;40026 -1;42305 -1;46211 -1;46544 -1;42634 -1;43239 -1;46753 -1;47010 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47471 -1;47528 -1;47583 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14983 B17088.80;31035 B17088.141;33788 B17088.89;39041 B17088.117;41427 B17088.149;34263 B17088.131;36559 B17088.91;42016 B17088.155;42725 B17088.92;44190 B17088.138;45271 B17088.163;45487 B17088.119;45983 B17088.94;45535 B17088.132;45996 B17088.95;46587 B17088.120;46810 B17088.96;40026 B17088.142;42305 B17088.147;46211 B17088.157;46544 B17088.150;42634 B17088.135;43239 B17088.107;46753 B17088.126;47010 B17088.108;46639 B17088.140;47343 B17088.148;47382 B17088.127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-777395) 67108864, degreeTerms% "14981 1;14982 -1;36853 -1;37468 -1;39386 -1;41761 -1;39431 -1;41786 -1;45386 -1;46057 -1;40016 -1;42282 -1;42611 -1;43210 -1;46209 -1;46519 -1;46715 -1;46978 -1;40026 -1;42305 -1;46211 -1;46544 -1;42634 -1;43239 -1;46753 -1;47010 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47471 -1;47528 -1;47583 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14982 B17088.80;36853 B17088.143;37468 B17088.97;39386 B17088.121;41761 B17088.98;39431 B17088.133;41786 B17088.99;45386 B17088.122;46057 B17088.100;40016 B17088.139;42282 B17088.101;42611 B17088.123;43210 B17088.102;46209 B17088.134;46519 B17088.164;46715 B17088.124;46978 B17088.104;40026 B17088.142;42305 B17088.147;46211 B17088.157;46544 B17088.150;42634 B17088.135;43239 B17088.107;46753 B17088.126;47010 B17088.108;46639 B17088.140;47343 B17088.148;47382 B17088.127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-587795) 67108864, degreeTerms% "14988 1;14994 -1;26400 -1;30176 -1;30189 -1;36359 -1;33750 -1;36531 -1;41424 -1;42701 -1;33794 -1;41428 -1;36562 -1;42727 -1;45274 -1;45984 -1;45997 -1;46811 -1;37464 -1;41759 -1;41784 -1;46056 -1;42280 -1;43208 -1;46518 -1;46977 -1;42309 -1;46547 -1;43241 -1;47013 -1;47342 -1;47454 -1;47472 -1;47584 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14994 B17088.80;26400 B17088.81;30176 B17088.82;30189 B17088.83;36359 B17088.84;33750 B17088.85;36531 B17088.86;41424 B17088.162;42701 B17088.88;33794 B17088.89;41428 B17088.149;36562 B17088.91;42727 B17088.92;45274 B17088.163;45984 B17088.94;45997 B17088.95;46811 B17088.96;37464 B17088.97;41759 B17088.98;41784 B17088.99;46056 B17088.100;42280 B17088.101;43208 B17088.102;46518 B17088.164;46977 B17088.104;42309 B17088.147;46547 B17088.150;43241 B17088.107;47013 B17088.108;47342 B17088.165;47454 B17088.110;47472 B17088.111;47584 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-160501) 16777216, degreeTerms% "14988 1;14993 -1;27154 -1;30176 -1;34009 -1;36359 -1;34223 -1;36531 -1;42003 -1;42701 -1;39074 -1;41428 -1;42023 -1;42727 -1;45508 -1;45984 -1;46588 -1;46811 -1;39353 -1;41759 -1;45366 -1;46056 -1;42578 -1;43208 -1;46704 -1;46977 -1;46233 -1;46547 -1;46757 -1;47013 -1;47381 -1;47454 -1;47529 -1;47584 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14993 B17088.80;27154 B17088.113;30176 B17088.82;34009 B17088.114;36359 B17088.84;34223 B17088.115;36531 B17088.86;42003 B17088.116;42701 B17088.88;39074 B17088.117;41428 B17088.149;42023 B17088.118;42727 B17088.92;45508 B17088.119;45984 B17088.94;46588 B17088.120;46811 B17088.96;39353 B17088.121;41759 B17088.98;45366 B17088.122;46056 B17088.100;42578 B17088.123;43208 B17088.102;46704 B17088.124;46977 B17088.104;46233 B17088.157;46547 B17088.150;46757 B17088.126;47013 B17088.108;47381 B17088.127;47454 B17088.110;47529 B17088.128;47584 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-28981) 2097152, degreeTerms% "14988 1;14992 -1;27184 -1;30189 -1;34009 -1;36359 -1;39094 -1;41424 -1;42003 -1;42701 -1;34284 -1;36562 -1;42023 -1;42727 -1;45536 -1;45997 -1;46588 -1;46811 -1;39412 -1;41784 -1;45366 -1;46056 -1;46208 -1;46518 -1;46704 -1;46977 -1;42660 -1;43241 -1;46757 -1;47013 -1;47418 -1;47472 -1;47529 -1;47584 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14992 B17088.80;27184 B17088.129;30189 B17088.83;34009 B17088.114;36359 B17088.84;39094 B17088.130;41424 B17088.162;42003 B17088.116;42701 B17088.88;34284 B17088.131;36562 B17088.91;42023 B17088.118;42727 B17088.92;45536 B17088.132;45997 B17088.95;46588 B17088.120;46811 B17088.96;39412 B17088.133;41784 B17088.99;45366 B17088.122;46056 B17088.100;46208 B17088.134;46518 B17088.164;46704 B17088.124;46977 B17088.104;42660 B17088.135;43241 B17088.107;46757 B17088.126;47013 B17088.108;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-19085) 2097152, degreeTerms% "14988 1;14991 -1;31026 -1;33750 -1;34223 -1;36531 -1;39094 -1;41424 -1;42003 -1;42701 -1;44196 -1;45274 -1;45508 -1;45984 -1;45536 -1;45997 -1;46588 -1;46811 -1;40009 -1;42280 -1;42578 -1;43208 -1;46208 -1;46518 -1;46704 -1;46977 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;47472 -1;47529 -1;47584 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14991 B17088.80;31026 B17088.137;33750 B17088.85;34223 B17088.115;36531 B17088.86;39094 B17088.130;41424 B17088.162;42003 B17088.116;42701 B17088.88;44196 B17088.138;45274 B17088.163;45508 B17088.119;45984 B17088.94;45536 B17088.132;45997 B17088.95;46588 B17088.120;46811 B17088.96;40009 B17088.139;42280 B17088.101;42578 B17088.123;43208 B17088.102;46208 B17088.134;46518 B17088.164;46704 B17088.124;46977 B17088.104;46613 B17088.140;47342 B17088.165;47381 B17088.127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-317361) 67108864, degreeTerms% "14988 1;14990 -1;31084 -1;33794 -1;39074 -1;41428 -1;34284 -1;36562 -1;42023 -1;42727 -1;44196 -1;45274 -1;45508 -1;45984 -1;45536 -1;45997 -1;46588 -1;46811 -1;40071 -1;42309 -1;46233 -1;46547 -1;42660 -1;43241 -1;46757 -1;47013 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;47472 -1;47529 -1;47584 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14990 B17088.80;31084 B17088.141;33794 B17088.89;39074 B17088.117;41428 B17088.149;34284 B17088.131;36562 B17088.91;42023 B17088.118;42727 B17088.92;44196 B17088.138;45274 B17088.163;45508 B17088.119;45984 B17088.94;45536 B17088.132;45997 B17088.95;46588 B17088.120;46811 B17088.96;40071 B17088.142;42309 B17088.147;46233 B17088.157;46547 B17088.150;42660 B17088.135;43241 B17088.107;46757 B17088.126;47013 B17088.108;46613 B17088.140;47342 B17088.165;47381 B17088.127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-624417) 67108864, degreeTerms% "14988 1;14989 -1;36829 -1;37464 -1;39353 -1;41759 -1;39412 -1;41784 -1;45366 -1;46056 -1;40009 -1;42280 -1;42578 -1;43208 -1;46208 -1;46518 -1;46704 -1;46977 -1;40071 -1;42309 -1;46233 -1;46547 -1;42660 -1;43241 -1;46757 -1;47013 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;47472 -1;47529 -1;47584 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14989 B17088.80;36829 B17088.143;37464 B17088.97;39353 B17088.121;41759 B17088.98;39412 B17088.133;41784 B17088.99;45366 B17088.122;46056 B17088.100;40009 B17088.139;42280 B17088.101;42578 B17088.123;43208 B17088.102;46208 B17088.134;46518 B17088.164;46704 B17088.124;46977 B17088.104;40071 B17088.142;42309 B17088.147;46233 B17088.157;46547 B17088.150;42660 B17088.135;43241 B17088.107;46757 B17088.126;47013 B17088.108;46613 B17088.140;47342 B17088.165;47381 B17088.127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1378875) 67108864, degreeTerms% "14995 1;15001 -1;26401 -1;30178 -1;30185 -1;36360 -1;33746 -1;36533 -1;41417 -1;42702 -1;33793 -1;41429 -1;36557 -1;42723 -1;45269 -1;45985 -1;45993 -1;46813 -1;37469 -1;41765 -1;41782 -1;46058 -1;42278 -1;43211 -1;46514 -1;46979 -1;42312 -1;46546 -1;43238 -1;47009 -1;47341 -1;47459 -1;47469 -1;47585 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15001 B17088.80;26401 B17088.81;30178 B17088.82;30185 B17088.83;36360 B17088.84;33746 B17088.85;36533 B17088.86;41417 B17088.162;42702 B17088.88;33793 B17088.89;41429 B17088.90;36557 B17088.91;42723 B17088.92;45269 B17088.163;45985 B17088.94;45993 B17088.95;46813 B17088.96;37469 B17088.97;41765 B17088.98;41782 B17088.99;46058 B17088.100;42278 B17088.101;43211 B17088.102;46514 B17088.164;46979 B17088.104;42312 B17088.147;46546 B17088.106;43238 B17088.107;47009 B17088.108;47341 B17088.165;47459 B17088.110;47469 B17088.111;47585 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1452761) 67108864, degreeTerms% "14995 1;15000 -1;27178 -1;30178 -1;34002 -1;36360 -1;34251 -1;36533 -1;42015 -1;42702 -1;39115 -1;41429 -1;41997 -1;42723 -1;45528 -1;45985 -1;46589 -1;46813 -1;39424 -1;41765 -1;45387 -1;46058 -1;42621 -1;43211 -1;46729 -1;46979 -1;46249 -1;46546 -1;46718 -1;47009 -1;47386 -1;47459 -1;47530 -1;47585 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15000 B17088.80;27178 B17088.113;30178 B17088.82;34002 B17088.170;36360 B17088.84;34251 B17088.115;36533 B17088.86;42015 B17088.116;42702 B17088.88;39115 B17088.117;41429 B17088.90;41997 B17088.155;42723 B17088.92;45528 B17088.119;45985 B17088.94;46589 B17088.120;46813 B17088.96;39424 B17088.121;41765 B17088.98;45387 B17088.160;46058 B17088.100;42621 B17088.123;43211 B17088.102;46729 B17088.124;46979 B17088.104;46249 B17088.125;46546 B17088.106;46718 B17088.126;47009 B17088.108;47386 B17088.127;47459 B17088.110;47530 B17088.128;47585 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1208769) 67108864, degreeTerms% "14995 1;14999 -1;27146 -1;30185 -1;34002 -1;36360 -1;39037 -1;41417 -1;42015 -1;42702 -1;34239 -1;36557 -1;41997 -1;42723 -1;45488 -1;45993 -1;46589 -1;46813 -1;39388 -1;41782 -1;45387 -1;46058 -1;46200 -1;46514 -1;46729 -1;46979 -1;42617 -1;43238 -1;46718 -1;47009 -1;47412 -1;47469 -1;47530 -1;47585 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14999 B17088.80;27146 B17088.129;30185 B17088.83;34002 B17088.170;36360 B17088.84;39037 B17088.130;41417 B17088.162;42015 B17088.116;42702 B17088.88;34239 B17088.131;36557 B17088.91;41997 B17088.155;42723 B17088.92;45488 B17088.132;45993 B17088.95;46589 B17088.120;46813 B17088.96;39388 B17088.133;41782 B17088.99;45387 B17088.160;46058 B17088.100;46200 B17088.134;46514 B17088.164;46729 B17088.124;46979 B17088.104;42617 B17088.135;43238 B17088.107;46718 B17088.126;47009 B17088.108;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1924857) 67108864, degreeTerms% "14995 1;14998 -1;31018 -1;33746 -1;34251 -1;36533 -1;39037 -1;41417 -1;42015 -1;42702 -1;44187 -1;45269 -1;45528 -1;45985 -1;45488 -1;45993 -1;46589 -1;46813 -1;40005 -1;42278 -1;42621 -1;43211 -1;46200 -1;46514 -1;46729 -1;46979 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;47469 -1;47530 -1;47585 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14998 B17088.80;31018 B17088.137;33746 B17088.85;34251 B17088.115;36533 B17088.86;39037 B17088.130;41417 B17088.162;42015 B17088.116;42702 B17088.88;44187 B17088.138;45269 B17088.163;45528 B17088.119;45985 B17088.94;45488 B17088.132;45993 B17088.95;46589 B17088.120;46813 B17088.96;40005 B17088.139;42278 B17088.101;42621 B17088.123;43211 B17088.102;46200 B17088.134;46514 B17088.164;46729 B17088.124;46979 B17088.104;46636 B17088.140;47341 B17088.165;47386 B17088.127;47459 B17088.110;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-85507) 4194304, degreeTerms% "14995 1;14997 -1;31083 -1;33793 -1;39115 -1;41429 -1;34239 -1;36557 -1;41997 -1;42723 -1;44187 -1;45269 -1;45528 -1;45985 -1;45488 -1;45993 -1;46589 -1;46813 -1;40091 -1;42312 -1;46249 -1;46546 -1;42617 -1;43238 -1;46718 -1;47009 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;47469 -1;47530 -1;47585 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14997 B17088.80;31083 B17088.141;33793 B17088.89;39115 B17088.117;41429 B17088.90;34239 B17088.131;36557 B17088.91;41997 B17088.155;42723 B17088.92;44187 B17088.138;45269 B17088.163;45528 B17088.119;45985 B17088.94;45488 B17088.132;45993 B17088.95;46589 B17088.120;46813 B17088.96;40091 B17088.142;42312 B17088.147;46249 B17088.125;46546 B17088.106;42617 B17088.135;43238 B17088.107;46718 B17088.126;47009 B17088.108;46636 B17088.140;47341 B17088.165;47386 B17088.127;47459 B17088.110;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1047073) 67108864, degreeTerms% "14995 1;14996 -1;36854 -1;37469 -1;39424 -1;41765 -1;39388 -1;41782 -1;45387 -1;46058 -1;40005 -1;42278 -1;42621 -1;43211 -1;46200 -1;46514 -1;46729 -1;46979 -1;40091 -1;42312 -1;46249 -1;46546 -1;42617 -1;43238 -1;46718 -1;47009 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;47469 -1;47530 -1;47585 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14996 B17088.80;36854 B17088.143;37469 B17088.97;39424 B17088.121;41765 B17088.98;39388 B17088.133;41782 B17088.99;45387 B17088.160;46058 B17088.100;40005 B17088.139;42278 B17088.101;42621 B17088.123;43211 B17088.102;46200 B17088.134;46514 B17088.164;46729 B17088.124;46979 B17088.104;40091 B17088.142;42312 B17088.147;46249 B17088.125;46546 B17088.106;42617 B17088.135;43238 B17088.107;46718 B17088.126;47009 B17088.108;46636 B17088.140;47341 B17088.165;47386 B17088.127;47459 B17088.110;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-679449) 67108864, degreeTerms% "15002 1;15008 -1;26402 -1;30179 -1;30186 -1;36361 -1;33752 -1;36535 -1;41419 -1;42704 -1;33792 -1;41430 -1;36556 -1;42724 -1;45275 -1;45986 -1;45995 -1;46814 -1;37465 -1;41763 -1;41780 -1;46060 -1;42281 -1;43213 -1;46520 -1;46982 -1;42308 -1;46545 -1;43236 -1;47008 -1;47344 -1;47461 -1;47470 -1;47586 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15008 B17088.80;26402 B17088.81;30179 B17088.82;30186 B17088.83;36361 B17088.84;33752 B17088.85;36535 B17088.86;41419 B17088.162;42704 B17088.88;33792 B17088.89;41430 B17088.90;36556 B17088.91;42724 B17088.92;45275 B17088.163;45986 B17088.94;45995 B17088.95;46814 B17088.96;37465 B17088.97;41763 B17088.98;41780 B17088.99;46060 B17088.100;42281 B17088.166;43213 B17088.102;46520 B17088.164;46982 B17088.104;42308 B17088.147;46545 B17088.106;43236 B17088.107;47008 B17088.108;47344 B17088.165;47461 B17088.110;47470 B17088.111;47586 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-147275) 8388608, degreeTerms% "15002 1;15007 -1;27179 -1;30179 -1;34010 -1;36361 -1;34257 -1;36535 -1;42017 -1;42704 -1;39116 -1;41430 -1;42004 -1;42724 -1;45529 -1;45986 -1;46590 -1;46814 -1;39410 -1;41763 -1;45367 -1;46060 -1;42627 -1;43213 -1;46733 -1;46982 -1;46248 -1;46545 -1;46707 -1;47008 -1;47388 -1;47461 -1;47531 -1;47586 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15007 B17088.80;27179 B17088.113;30179 B17088.82;34010 B17088.170;36361 B17088.84;34257 B17088.115;36535 B17088.86;42017 B17088.116;42704 B17088.88;39116 B17088.117;41430 B17088.90;42004 B17088.118;42724 B17088.92;45529 B17088.119;45986 B17088.94;46590 B17088.120;46814 B17088.96;39410 B17088.121;41763 B17088.98;45367 B17088.160;46060 B17088.100;42627 B17088.123;43213 B17088.102;46733 B17088.124;46982 B17088.104;46248 B17088.125;46545 B17088.106;46707 B17088.126;47008 B17088.108;47388 B17088.127;47461 B17088.110;47531 B17088.128;47586 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1259325) 67108864, degreeTerms% "15002 1;15006 -1;27155 -1;30186 -1;34010 -1;36361 -1;39070 -1;41419 -1;42017 -1;42704 -1;34229 -1;36556 -1;42004 -1;42724 -1;45509 -1;45995 -1;46590 -1;46814 -1;39355 -1;41780 -1;45367 -1;46060 -1;46210 -1;46520 -1;46733 -1;46982 -1;42584 -1;43236 -1;46707 -1;47008 -1;47394 -1;47470 -1;47531 -1;47586 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15006 B17088.80;27155 B17088.129;30186 B17088.83;34010 B17088.170;36361 B17088.84;39070 B17088.130;41419 B17088.162;42017 B17088.116;42704 B17088.88;34229 B17088.131;36556 B17088.91;42004 B17088.118;42724 B17088.92;45509 B17088.132;45995 B17088.95;46590 B17088.120;46814 B17088.96;39355 B17088.133;41780 B17088.99;45367 B17088.160;46060 B17088.100;46210 B17088.134;46520 B17088.164;46733 B17088.124;46982 B17088.104;42584 B17088.135;43236 B17088.107;46707 B17088.126;47008 B17088.108;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-536763) 67108864, degreeTerms% "15002 1;15005 -1;31028 -1;33752 -1;34257 -1;36535 -1;39070 -1;41419 -1;42017 -1;42704 -1;44197 -1;45275 -1;45529 -1;45986 -1;45509 -1;45995 -1;46590 -1;46814 -1;40010 -1;42281 -1;42627 -1;43213 -1;46210 -1;46520 -1;46733 -1;46982 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;47586 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15005 B17088.80;31028 B17088.137;33752 B17088.85;34257 B17088.115;36535 B17088.86;39070 B17088.130;41419 B17088.162;42017 B17088.116;42704 B17088.88;44197 B17088.138;45275 B17088.163;45529 B17088.119;45986 B17088.94;45509 B17088.132;45995 B17088.95;46590 B17088.120;46814 B17088.96;40010 B17088.139;42281 B17088.166;42627 B17088.123;43213 B17088.102;46210 B17088.134;46520 B17088.164;46733 B17088.124;46982 B17088.104;46616 B17088.153;47344 B17088.165;47388 B17088.127;47461 B17088.110;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-817145) 67108864, degreeTerms% "15002 1;15004 -1;31082 -1;33792 -1;39116 -1;41430 -1;34229 -1;36556 -1;42004 -1;42724 -1;44197 -1;45275 -1;45529 -1;45986 -1;45509 -1;45995 -1;46590 -1;46814 -1;40064 -1;42308 -1;46248 -1;46545 -1;42584 -1;43236 -1;46707 -1;47008 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;47586 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15004 B17088.80;31082 B17088.141;33792 B17088.89;39116 B17088.117;41430 B17088.90;34229 B17088.131;36556 B17088.91;42004 B17088.118;42724 B17088.92;44197 B17088.138;45275 B17088.163;45529 B17088.119;45986 B17088.94;45509 B17088.132;45995 B17088.95;46590 B17088.120;46814 B17088.96;40064 B17088.142;42308 B17088.147;46248 B17088.125;46545 B17088.106;42584 B17088.135;43236 B17088.107;46707 B17088.126;47008 B17088.108;46616 B17088.153;47344 B17088.165;47388 B17088.127;47461 B17088.110;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-567669) 67108864, degreeTerms% "15002 1;15003 -1;36831 -1;37465 -1;39410 -1;41763 -1;39355 -1;41780 -1;45367 -1;46060 -1;40010 -1;42281 -1;42627 -1;43213 -1;46210 -1;46520 -1;46733 -1;46982 -1;40064 -1;42308 -1;46248 -1;46545 -1;42584 -1;43236 -1;46707 -1;47008 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;47586 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15003 B17088.80;36831 B17088.161;37465 B17088.97;39410 B17088.121;41763 B17088.98;39355 B17088.133;41780 B17088.99;45367 B17088.160;46060 B17088.100;40010 B17088.139;42281 B17088.166;42627 B17088.123;43213 B17088.102;46210 B17088.134;46520 B17088.164;46733 B17088.124;46982 B17088.104;40064 B17088.142;42308 B17088.147;46248 B17088.125;46545 B17088.106;42584 B17088.135;43236 B17088.107;46707 B17088.126;47008 B17088.108;46616 B17088.153;47344 B17088.165;47388 B17088.127;47461 B17088.110;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-514145) 33554432, degreeTerms% "15009 1;15015 -1;26403 -1;30180 -1;30190 -1;36362 -1;33747 -1;36534 -1;41421 -1;42706 -1;33789 -1;41429 -1;36560 -1;42729 -1;45268 -1;45987 -1;45998 -1;46817 -1;37470 -1;41766 -1;41787 -1;46059 -1;42279 -1;43212 -1;46516 -1;46980 -1;42306 -1;46546 -1;43240 -1;47011 -1;47340 -1;47460 -1;47473 -1;47587 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15015 B17088.80;26403 B17088.81;30180 B17088.82;30190 B17088.83;36362 B17088.84;33747 B17088.85;36534 B17088.86;41421 B17088.162;42706 B17088.88;33789 B17088.89;41429 B17088.149;36560 B17088.91;42729 B17088.92;45268 B17088.163;45987 B17088.94;45998 B17088.95;46817 B17088.96;37470 B17088.97;41766 B17088.98;41787 B17088.99;46059 B17088.100;42279 B17088.166;43212 B17088.102;46516 B17088.164;46980 B17088.104;42306 B17088.147;46546 B17088.150;43240 B17088.107;47011 B17088.108;47340 B17088.165;47460 B17088.110;47473 B17088.111;47587 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-399737) 33554432, degreeTerms% "15009 1;15014 -1;27180 -1;30180 -1;34022 -1;36362 -1;34252 -1;36534 -1;42019 -1;42706 -1;39098 -1;41429 -1;42025 -1;42729 -1;45530 -1;45987 -1;46593 -1;46817 -1;39425 -1;41766 -1;45405 -1;46059 -1;42623 -1;43212 -1;46731 -1;46980 -1;46223 -1;46546 -1;46755 -1;47011 -1;47387 -1;47460 -1;47532 -1;47587 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15014 B17088.80;27180 B17088.113;30180 B17088.82;34022 B17088.114;36362 B17088.84;34252 B17088.115;36534 B17088.86;42019 B17088.116;42706 B17088.88;39098 B17088.117;41429 B17088.149;42025 B17088.118;42729 B17088.92;45530 B17088.119;45987 B17088.94;46593 B17088.120;46817 B17088.96;39425 B17088.121;41766 B17088.98;45405 B17088.122;46059 B17088.100;42623 B17088.123;43212 B17088.102;46731 B17088.124;46980 B17088.104;46223 B17088.157;46546 B17088.150;46755 B17088.126;47011 B17088.108;47387 B17088.127;47460 B17088.110;47532 B17088.128;47587 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-766871) 33554432, degreeTerms% "15009 1;15013 -1;27185 -1;30190 -1;34022 -1;36362 -1;39088 -1;41421 -1;42019 -1;42706 -1;34269 -1;36560 -1;42025 -1;42729 -1;45537 -1;45998 -1;46593 -1;46817 -1;39432 -1;41787 -1;45405 -1;46059 -1;46202 -1;46516 -1;46731 -1;46980 -1;42647 -1;43240 -1;46755 -1;47011 -1;47417 -1;47473 -1;47532 -1;47587 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15013 B17088.80;27185 B17088.129;30190 B17088.83;34022 B17088.114;36362 B17088.84;39088 B17088.130;41421 B17088.162;42019 B17088.116;42706 B17088.88;34269 B17088.131;36560 B17088.91;42025 B17088.118;42729 B17088.92;45537 B17088.132;45998 B17088.95;46593 B17088.120;46817 B17088.96;39432 B17088.133;41787 B17088.99;45405 B17088.122;46059 B17088.100;46202 B17088.134;46516 B17088.164;46731 B17088.124;46980 B17088.104;42647 B17088.135;43240 B17088.107;46755 B17088.126;47011 B17088.108;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-146359) 16777216, degreeTerms% "15009 1;15012 -1;31019 -1;33747 -1;34252 -1;36534 -1;39088 -1;41421 -1;42019 -1;42706 -1;44179 -1;45268 -1;45530 -1;45987 -1;45537 -1;45998 -1;46593 -1;46817 -1;40006 -1;42279 -1;42623 -1;43212 -1;46202 -1;46516 -1;46731 -1;46980 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47473 -1;47532 -1;47587 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15012 B17088.80;31019 B17088.137;33747 B17088.85;34252 B17088.115;36534 B17088.86;39088 B17088.130;41421 B17088.162;42019 B17088.116;42706 B17088.88;44179 B17088.138;45268 B17088.163;45530 B17088.119;45987 B17088.94;45537 B17088.132;45998 B17088.95;46593 B17088.120;46817 B17088.96;40006 B17088.139;42279 B17088.166;42623 B17088.123;43212 B17088.102;46202 B17088.134;46516 B17088.164;46731 B17088.124;46980 B17088.104;46630 B17088.140;47340 B17088.165;47387 B17088.127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-842221) 67108864, degreeTerms% "15009 1;15011 -1;31045 -1;33789 -1;39098 -1;41429 -1;34269 -1;36560 -1;42025 -1;42729 -1;44179 -1;45268 -1;45530 -1;45987 -1;45537 -1;45998 -1;46593 -1;46817 -1;40037 -1;42306 -1;46223 -1;46546 -1;42647 -1;43240 -1;46755 -1;47011 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47473 -1;47532 -1;47587 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15011 B17088.80;31045 B17088.141;33789 B17088.89;39098 B17088.117;41429 B17088.149;34269 B17088.131;36560 B17088.91;42025 B17088.118;42729 B17088.92;44179 B17088.138;45268 B17088.163;45530 B17088.119;45987 B17088.94;45537 B17088.132;45998 B17088.95;46593 B17088.120;46817 B17088.96;40037 B17088.142;42306 B17088.147;46223 B17088.157;46546 B17088.150;42647 B17088.135;43240 B17088.107;46755 B17088.126;47011 B17088.108;46630 B17088.140;47340 B17088.165;47387 B17088.127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-499973) 33554432, degreeTerms% "15009 1;15010 -1;36855 -1;37470 -1;39425 -1;41766 -1;39432 -1;41787 -1;45405 -1;46059 -1;40006 -1;42279 -1;42623 -1;43212 -1;46202 -1;46516 -1;46731 -1;46980 -1;40037 -1;42306 -1;46223 -1;46546 -1;42647 -1;43240 -1;46755 -1;47011 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47473 -1;47532 -1;47587 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15010 B17088.80;36855 B17088.143;37470 B17088.97;39425 B17088.121;41766 B17088.98;39432 B17088.133;41787 B17088.99;45405 B17088.122;46059 B17088.100;40006 B17088.139;42279 B17088.166;42623 B17088.123;43212 B17088.102;46202 B17088.134;46516 B17088.164;46731 B17088.124;46980 B17088.104;40037 B17088.142;42306 B17088.147;46223 B17088.157;46546 B17088.150;42647 B17088.135;43240 B17088.107;46755 B17088.126;47011 B17088.108;46630 B17088.140;47340 B17088.165;47387 B17088.127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-918359) 67108864, degreeTerms% "15016 1;15020 -1;26404 -1;30191 -2;36363 -1;33776 -2;36545 -2;41431 -2;42730 -2;45276 -1;46001 -2;46818 -1;37440 -1;41742 -2;46062 -1;42283 -2;43214 -2;46531 -2;46997 -2;47336 -1;47462 -2;47588 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15020 B17088.80;26404 B17088.81;30191 B17088.82;30191 B17088.83;36363 B17088.84;33776 B17088.85;36545 B17088.86;41431 B17088.162;42730 B17088.88;33776 B17088.89;41431 B17088.149;36545 B17088.91;42730 B17088.92;45276 B17088.163;46001 B17088.94;46001 B17088.95;46818 B17088.96;37440 B17088.97;41742 B17088.98;41742 B17088.99;46062 B17088.100;42283 B17088.166;43214 B17088.102;46531 B17088.164;46997 B17088.104;42283 B17088.147;46531 B17088.150;43214 B17088.107;46997 B17088.108;47336 B17088.154;47462 B17088.110;47462 B17088.145;47588 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-710259) 67108864, degreeTerms% "15016 1;15019 -1;27186 -1;30191 -1;34023 -1;36363 -1;34280 -1;36545 -1;42026 -2;42730 -2;39117 -1;41431 -1;45540 -1;46001 -1;46594 -1;46818 -1;39400 -1;41742 -1;45396 -1;46062 -1;42650 -1;43214 -1;46744 -2;46997 -2;46240 -1;46531 -1;47401 -1;47462 -1;47533 -1;47588 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15019 B17088.146;27186 B17088.113;30191 B17088.82;34023 B17088.114;36363 B17088.84;34280 B17088.115;36545 B17088.86;42026 B17088.116;42730 B17088.88;39117 B17088.117;41431 B17088.149;42026 B17088.118;42730 B17088.92;45540 B17088.119;46001 B17088.94;46594 B17088.120;46818 B17088.96;39400 B17088.121;41742 B17088.98;45396 B17088.122;46062 B17088.100;42650 B17088.123;43214 B17088.102;46744 B17088.124;46997 B17088.104;46240 B17088.125;46531 B17088.150;46744 B17088.126;46997 B17088.108;47401 B17088.127;47462 B17088.110;47533 B17088.128;47588 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-710259) 67108864, degreeTerms% "15016 1;15019 -1;27186 -1;30191 -1;34023 -1;36363 -1;39117 -1;41431 -1;42026 -2;42730 -2;34280 -1;36545 -1;45540 -1;46001 -1;46594 -1;46818 -1;39400 -1;41742 -1;45396 -1;46062 -1;46240 -1;46531 -1;46744 -2;46997 -2;42650 -1;43214 -1;47401 -1;47462 -1;47533 -1;47588 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15019 B17088.146;27186 B17088.113;30191 B17088.82;34023 B17088.114;36363 B17088.84;34280 B17088.115;36545 B17088.86;42026 B17088.116;42730 B17088.88;39117 B17088.117;41431 B17088.149;42026 B17088.118;42730 B17088.92;45540 B17088.119;46001 B17088.94;46594 B17088.120;46818 B17088.96;39400 B17088.121;41742 B17088.98;45396 B17088.122;46062 B17088.100;42650 B17088.123;43214 B17088.102;46744 B17088.124;46997 B17088.104;46240 B17088.125;46531 B17088.150;46744 B17088.126;46997 B17088.108;47401 B17088.127;47462 B17088.110;47533 B17088.128;47588 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-50837) 4194304, degreeTerms% "15016 1;15018 -1;31074 -1;33776 -1;34280 -1;36545 -1;39117 -1;41431 -1;42026 -1;42730 -1;44222 -1;45276 -1;45540 -2;46001 -2;46594 -1;46818 -1;40050 -1;42283 -1;42650 -1;43214 -1;46240 -1;46531 -1;46744 -1;46997 -1;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15018 B17088.146;31074 B17088.137;33776 B17088.85;34280 B17088.115;36545 B17088.86;39117 B17088.130;41431 B17088.162;42026 B17088.116;42730 B17088.88;44222 B17088.138;45276 B17088.163;45540 B17088.119;46001 B17088.94;45540 B17088.132;46001 B17088.95;46594 B17088.120;46818 B17088.96;40050 B17088.139;42283 B17088.166;42650 B17088.123;43214 B17088.102;46240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.104;46600 B17088.140;47336 B17088.154;47401 B17088.127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B17088.128;47588 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-50837) 4194304, degreeTerms% "15016 1;15018 -1;31074 -1;33776 -1;39117 -1;41431 -1;34280 -1;36545 -1;42026 -1;42730 -1;44222 -1;45276 -1;45540 -2;46001 -2;46594 -1;46818 -1;40050 -1;42283 -1;46240 -1;46531 -1;42650 -1;43214 -1;46744 -1;46997 -1;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15018 B17088.146;31074 B17088.137;33776 B17088.85;34280 B17088.115;36545 B17088.86;39117 B17088.130;41431 B17088.162;42026 B17088.116;42730 B17088.88;44222 B17088.138;45276 B17088.163;45540 B17088.119;46001 B17088.94;45540 B17088.132;46001 B17088.95;46594 B17088.120;46818 B17088.96;40050 B17088.139;42283 B17088.166;42650 B17088.123;43214 B17088.102;46240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.104;46600 B17088.140;47336 B17088.154;47401 B17088.127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B17088.128;47588 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-651085) 67108864, degreeTerms% "15016 1;15017 -1;36817 -1;37440 -1;39400 -2;41742 -2;45396 -1;46062 -1;40050 -2;42283 -2;42650 -2;43214 -2;46240 -2;46531 -2;46744 -2;46997 -2;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15017 B17088.80;36817 B17088.143;37440 B17088.97;39400 B17088.121;41742 B17088.98;39400 B17088.133;41742 B17088.99;45396 B17088.122;46062 B17088.100;40050 B17088.139;42283 B17088.166;42650 B17088.123;43214 B17088.102;46240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.104;40050 B17088.142;42283 B17088.147;46240 B17088.125;46531 B17088.150;42650 B17088.135;43214 B17088.107;46744 B17088.126;46997 B17088.108;46600 B17088.140;47336 B17088.154;47401 B17088.127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B17088.128;47588 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-251101) 33554432, degreeTerms% "15021 1;15025 -1;26406 -1;30193 -2;36365 -1;33782 -2;36547 -2;41434 -2;42731 -2;45281 -1;46002 -2;46819 -1;37446 -1;41748 -2;46064 -1;42294 -2;43218 -2;46537 -2;46999 -2;47345 -1;47465 -2;47590 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15025 B17088.80;26406 B17088.81;30193 B17088.82;30193 B17088.83;36365 B17088.84;33782 B17088.85;36547 B17088.86;41434 B17088.162;42731 B17088.88;33782 B17088.89;41434 B17088.149;36547 B17088.91;42731 B17088.92;45281 B17088.163;46002 B17088.94;46002 B17088.95;46819 B17088.96;37446 B17088.97;41748 B17088.98;41748 B17088.99;46064 B17088.100;42294 B17088.166;43218 B17088.102;46537 B17088.164;46999 B17088.104;42294 B17088.147;46537 B17088.150;43218 B17088.107;46999 B17088.108;47345 B17088.154;47465 B17088.110;47465 B17088.145;47590 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-43643) 8388608, degreeTerms% "15021 1;15024 -1;27137 -1;30193 -1;33981 -1;36365 -1;34217 -1;36547 -1;41986 -2;42731 -2;39065 -1;41434 -1;45477 -1;46002 -1;46580 -1;46819 -1;39373 -1;41748 -1;45352 -1;46064 -1;42594 -1;43218 -1;46681 -2;46999 -2;46242 -1;46537 -1;47403 -1;47465 -1;47535 -1;47590 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15024 B17088.146;27137 B17088.113;30193 B17088.82;33981 B17088.114;36365 B17088.84;34217 B17088.115;36547 B17088.86;41986 B17088.167;42731 B17088.88;39065 B17088.117;41434 B17088.149;41986 B17088.155;42731 B17088.92;45477 B17088.119;46002 B17088.94;46580 B17088.171;46819 B17088.96;39373 B17088.121;41748 B17088.98;45352 B17088.122;46064 B17088.100;42594 B17088.123;43218 B17088.102;46681 B17088.124;46999 B17088.104;46242 B17088.125;46537 B17088.150;46681 B17088.126;46999 B17088.108;47403 B17088.127;47465 B17088.110;47535 B17088.128;47590 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-43643) 8388608, degreeTerms% "15021 1;15024 -1;27137 -1;30193 -1;33981 -1;36365 -1;39065 -1;41434 -1;41986 -2;42731 -2;34217 -1;36547 -1;45477 -1;46002 -1;46580 -1;46819 -1;39373 -1;41748 -1;45352 -1;46064 -1;46242 -1;46537 -1;46681 -2;46999 -2;42594 -1;43218 -1;47403 -1;47465 -1;47535 -1;47590 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15024 B17088.146;27137 B17088.113;30193 B17088.82;33981 B17088.114;36365 B17088.84;34217 B17088.115;36547 B17088.86;41986 B17088.167;42731 B17088.88;39065 B17088.117;41434 B17088.149;41986 B17088.155;42731 B17088.92;45477 B17088.119;46002 B17088.94;46580 B17088.171;46819 B17088.96;39373 B17088.121;41748 B17088.98;45352 B17088.122;46064 B17088.100;42594 B17088.123;43218 B17088.102;46681 B17088.124;46999 B17088.104;46242 B17088.125;46537 B17088.150;46681 B17088.126;46999 B17088.108;47403 B17088.127;47465 B17088.110;47535 B17088.128;47590 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-451005) 33554432, degreeTerms% "15021 1;15023 -1;31076 -1;33782 -1;34217 -1;36547 -1;39065 -1;41434 -1;41986 -1;42731 -1;44223 -1;45281 -1;45477 -2;46002 -2;46580 -1;46819 -1;40057 -1;42294 -1;42594 -1;43218 -1;46242 -1;46537 -1;46681 -1;46999 -1;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15023 B17088.146;31076 B17088.137;33782 B17088.85;34217 B17088.115;36547 B17088.86;39065 B17088.130;41434 B17088.162;41986 B17088.167;42731 B17088.88;44223 B17088.138;45281 B17088.163;45477 B17088.119;46002 B17088.94;45477 B17088.132;46002 B17088.95;46580 B17088.171;46819 B17088.96;40057 B17088.139;42294 B17088.166;42594 B17088.123;43218 B17088.102;46242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.104;46608 B17088.140;47345 B17088.154;47403 B17088.127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B17088.128;47590 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-451005) 33554432, degreeTerms% "15021 1;15023 -1;31076 -1;33782 -1;39065 -1;41434 -1;34217 -1;36547 -1;41986 -1;42731 -1;44223 -1;45281 -1;45477 -2;46002 -2;46580 -1;46819 -1;40057 -1;42294 -1;46242 -1;46537 -1;42594 -1;43218 -1;46681 -1;46999 -1;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15023 B17088.146;31076 B17088.137;33782 B17088.85;34217 B17088.115;36547 B17088.86;39065 B17088.130;41434 B17088.162;41986 B17088.167;42731 B17088.88;44223 B17088.138;45281 B17088.163;45477 B17088.119;46002 B17088.94;45477 B17088.132;46002 B17088.95;46580 B17088.171;46819 B17088.96;40057 B17088.139;42294 B17088.166;42594 B17088.123;43218 B17088.102;46242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.104;46608 B17088.140;47345 B17088.154;47403 B17088.127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B17088.128;47590 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-287017) 33554432, degreeTerms% "15021 1;15022 -1;36822 -1;37446 -1;39373 -2;41748 -2;45352 -1;46064 -1;40057 -2;42294 -2;42594 -2;43218 -2;46242 -2;46537 -2;46681 -2;46999 -2;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15022 B17088.80;36822 B17088.143;37446 B17088.97;39373 B17088.121;41748 B17088.98;39373 B17088.133;41748 B17088.99;45352 B17088.122;46064 B17088.100;40057 B17088.139;42294 B17088.166;42594 B17088.123;43218 B17088.102;46242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.104;40057 B17088.142;42294 B17088.147;46242 B17088.125;46537 B17088.150;42594 B17088.135;43218 B17088.107;46681 B17088.126;46999 B17088.108;46608 B17088.140;47345 B17088.154;47403 B17088.127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B17088.128;47590 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-512055) 33554432, degreeTerms% "15026 1;15032 -1;26407 -1;30194 -1;30197 -1;36366 -1;33784 -1;36549 -1;41439 -1;42733 -1;33779 -1;41433 -1;36550 -1;42735 -1;45279 -1;46003 -1;46005 -1;46821 -1;37447 -1;41749 -1;41753 -1;46067 -1;42295 -1;43219 -1;46539 -1;47001 -1;42288 -1;46534 -1;43220 -1;47002 -1;47343 -1;47467 -1;47471 -1;47591 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15032 B17088.80;26407 B17088.81;30194 B17088.82;30197 B17088.83;36366 B17088.84;33784 B17088.85;36549 B17088.86;41439 B17088.162;42733 B17088.88;33779 B17088.89;41433 B17088.149;36550 B17088.91;42735 B17088.92;45279 B17088.172;46003 B17088.94;46005 B17088.95;46821 B17088.96;37447 B17088.97;41749 B17088.98;41753 B17088.99;46067 B17088.100;42295 B17088.166;43219 B17088.102;46539 B17088.164;47001 B17088.104;42288 B17088.147;46534 B17088.150;43220 B17088.107;47002 B17088.108;47343 B17088.173;47467 B17088.110;47471 B17088.145;47591 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1514753) 67108864, degreeTerms% "15026 1;15031 -1;27147 -1;30194 -1;34003 -1;36366 -1;34238 -1;36549 -1;41998 -1;42733 -1;39042 -1;41433 -1;42017 -1;42735 -1;45489 -1;46003 -1;46590 -1;46821 -1;39383 -1;41749 -1;45384 -1;46067 -1;42615 -1;43219 -1;46717 -1;47001 -1;46207 -1;46534 -1;46746 -1;47002 -1;47404 -1;47467 -1;47536 -1;47591 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15031 B17088.80;27147 B17088.113;30194 B17088.82;34003 B17088.114;36366 B17088.84;34238 B17088.115;36549 B17088.86;41998 B17088.167;42733 B17088.88;39042 B17088.117;41433 B17088.149;42017 B17088.155;42735 B17088.92;45489 B17088.119;46003 B17088.94;46590 B17088.168;46821 B17088.96;39383 B17088.121;41749 B17088.98;45384 B17088.122;46067 B17088.100;42615 B17088.123;43219 B17088.102;46717 B17088.124;47001 B17088.104;46207 B17088.157;46534 B17088.150;46746 B17088.126;47002 B17088.108;47404 B17088.127;47467 B17088.110;47536 B17088.128;47591 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1334407) 67108864, degreeTerms% "15026 1;15030 -1;27187 -1;30197 -1;34003 -1;36366 -1;39118 -1;41439 -1;41998 -1;42733 -1;34262 -1;36550 -1;42017 -1;42735 -1;45541 -1;46005 -1;46590 -1;46821 -1;39406 -1;41753 -1;45384 -1;46067 -1;46244 -1;46539 -1;46717 -1;47001 -1;42632 -1;43220 -1;46746 -1;47002 -1;47408 -1;47471 -1;47536 -1;47591 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15030 B17088.80;27187 B17088.129;30197 B17088.83;34003 B17088.114;36366 B17088.84;39118 B17088.130;41439 B17088.162;41998 B17088.167;42733 B17088.88;34262 B17088.131;36550 B17088.91;42017 B17088.155;42735 B17088.92;45541 B17088.132;46005 B17088.95;46590 B17088.168;46821 B17088.96;39406 B17088.133;41753 B17088.99;45384 B17088.122;46067 B17088.100;46244 B17088.134;46539 B17088.164;46717 B17088.124;47001 B17088.104;42632 B17088.135;43220 B17088.107;46746 B17088.126;47002 B17088.108;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-976163) 67108864, degreeTerms% "15026 1;15029 -1;31078 -1;33784 -1;34238 -1;36549 -1;39118 -1;41439 -1;41998 -1;42733 -1;44204 -1;45279 -1;45489 -1;46003 -1;45541 -1;46005 -1;46590 -1;46821 -1;40058 -1;42295 -1;42615 -1;43219 -1;46244 -1;46539 -1;46717 -1;47001 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47471 -1;47536 -1;47591 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15029 B17088.80;31078 B17088.137;33784 B17088.85;34238 B17088.115;36549 B17088.86;39118 B17088.130;41439 B17088.162;41998 B17088.167;42733 B17088.88;44204 B17088.152;45279 B17088.172;45489 B17088.119;46003 B17088.94;45541 B17088.132;46005 B17088.95;46590 B17088.168;46821 B17088.96;40058 B17088.139;42295 B17088.166;42615 B17088.123;43219 B17088.102;46244 B17088.134;46539 B17088.164;46717 B17088.124;47001 B17088.104;46605 B17088.153;47343 B17088.173;47404 B17088.127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-849531) 33554432, degreeTerms% "15026 1;15028 -1;31034 -1;33779 -1;39042 -1;41433 -1;34262 -1;36550 -1;42017 -1;42735 -1;44204 -1;45279 -1;45489 -1;46003 -1;45541 -1;46005 -1;46590 -1;46821 -1;40020 -1;42288 -1;46207 -1;46534 -1;42632 -1;43220 -1;46746 -1;47002 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47471 -1;47536 -1;47591 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15028 B17088.80;31034 B17088.141;33779 B17088.89;39042 B17088.117;41433 B17088.149;34262 B17088.131;36550 B17088.91;42017 B17088.155;42735 B17088.92;44204 B17088.152;45279 B17088.172;45489 B17088.119;46003 B17088.94;45541 B17088.132;46005 B17088.95;46590 B17088.168;46821 B17088.96;40020 B17088.142;42288 B17088.147;46207 B17088.157;46534 B17088.150;42632 B17088.135;43220 B17088.107;46746 B17088.126;47002 B17088.108;46605 B17088.153;47343 B17088.173;47404 B17088.127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1169981) 67108864, degreeTerms% "15026 1;15027 -1;36823 -1;37447 -1;39383 -1;41749 -1;39406 -1;41753 -1;45384 -1;46067 -1;40058 -1;42295 -1;42615 -1;43219 -1;46244 -1;46539 -1;46717 -1;47001 -1;40020 -1;42288 -1;46207 -1;46534 -1;42632 -1;43220 -1;46746 -1;47002 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47471 -1;47536 -1;47591 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15027 B17088.80;36823 B17088.143;37447 B17088.97;39383 B17088.121;41749 B17088.98;39406 B17088.133;41753 B17088.99;45384 B17088.122;46067 B17088.100;40058 B17088.139;42295 B17088.166;42615 B17088.123;43219 B17088.102;46244 B17088.134;46539 B17088.164;46717 B17088.124;47001 B17088.104;40020 B17088.142;42288 B17088.147;46207 B17088.157;46534 B17088.150;42632 B17088.135;43220 B17088.107;46746 B17088.126;47002 B17088.108;46605 B17088.153;47343 B17088.173;47404 B17088.127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-750537) 33554432, degreeTerms% "15033 1;15039 -1;26408 -1;30195 -1;30198 -1;36367 -1;33783 -1;36548 -1;41440 -1;42734 -1;33785 -1;41435 -1;36552 -1;42737 -1;45282 -1;46004 -1;46006 -1;46822 -1;37444 -1;41747 -1;41751 -1;46065 -1;42291 -1;43217 -1;46538 -1;47000 -1;42292 -1;46540 -1;43222 -1;47005 -1;47340 -1;47466 -1;47473 -1;47592 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15039 B17088.80;26408 B17088.81;30195 B17088.82;30198 B17088.83;36367 B17088.84;33783 B17088.85;36548 B17088.86;41440 B17088.162;42734 B17088.88;33785 B17088.89;41435 B17088.149;36552 B17088.91;42737 B17088.92;45282 B17088.163;46004 B17088.94;46006 B17088.95;46822 B17088.96;37444 B17088.97;41747 B17088.98;41751 B17088.99;46065 B17088.100;42291 B17088.166;43217 B17088.102;46538 B17088.164;47000 B17088.104;42292 B17088.147;46540 B17088.150;43222 B17088.107;47005 B17088.108;47340 B17088.154;47466 B17088.110;47473 B17088.145;47592 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-956901) 33554432, degreeTerms% "15033 1;15038 -1;27156 -1;30195 -1;34011 -1;36367 -1;34228 -1;36548 -1;42005 -1;42734 -1;39075 -1;41435 -1;42027 -1;42737 -1;45510 -1;46004 -1;46595 -1;46822 -1;39350 -1;41747 -1;45364 -1;46065 -1;42582 -1;43217 -1;46706 -1;47000 -1;46229 -1;46540 -1;46750 -1;47005 -1;47392 -1;47466 -1;47537 -1;47592 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15038 B17088.80;27156 B17088.113;30195 B17088.82;34011 B17088.114;36367 B17088.84;34228 B17088.115;36548 B17088.86;42005 B17088.116;42734 B17088.88;39075 B17088.117;41435 B17088.149;42027 B17088.118;42737 B17088.92;45510 B17088.119;46004 B17088.94;46595 B17088.120;46822 B17088.96;39350 B17088.121;41747 B17088.98;45364 B17088.122;46065 B17088.100;42582 B17088.123;43217 B17088.102;46706 B17088.124;47000 B17088.104;46229 B17088.157;46540 B17088.150;46750 B17088.126;47005 B17088.108;47392 B17088.158;47466 B17088.110;47537 B17088.128;47592 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2647589) 67108864, degreeTerms% "15033 1;15037 -1;27188 -1;30198 -1;34011 -1;36367 -1;39119 -1;41440 -1;42005 -1;42734 -1;34282 -1;36552 -1;42027 -1;42737 -1;45542 -1;46006 -1;46595 -1;46822 -1;39401 -1;41751 -1;45364 -1;46065 -1;46243 -1;46538 -1;46706 -1;47000 -1;42653 -1;43222 -1;46750 -1;47005 -1;47410 -1;47473 -1;47537 -1;47592 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15037 B17088.80;27188 B17088.129;30198 B17088.83;34011 B17088.114;36367 B17088.84;39119 B17088.130;41440 B17088.162;42005 B17088.116;42734 B17088.88;34282 B17088.131;36552 B17088.91;42027 B17088.118;42737 B17088.92;45542 B17088.132;46006 B17088.95;46595 B17088.120;46822 B17088.96;39401 B17088.133;41751 B17088.99;45364 B17088.122;46065 B17088.100;46243 B17088.134;46538 B17088.164;46706 B17088.124;47000 B17088.104;42653 B17088.135;43222 B17088.107;46750 B17088.126;47005 B17088.108;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2031967) 67108864, degreeTerms% "15033 1;15036 -1;31077 -1;33783 -1;34228 -1;36548 -1;39119 -1;41440 -1;42005 -1;42734 -1;44224 -1;45282 -1;45510 -1;46004 -1;45542 -1;46006 -1;46595 -1;46822 -1;40051 -1;42291 -1;42582 -1;43217 -1;46243 -1;46538 -1;46706 -1;47000 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47473 -1;47537 -1;47592 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15036 B17088.80;31077 B17088.137;33783 B17088.85;34228 B17088.115;36548 B17088.86;39119 B17088.130;41440 B17088.162;42005 B17088.116;42734 B17088.88;44224 B17088.138;45282 B17088.163;45510 B17088.119;46004 B17088.94;45542 B17088.132;46006 B17088.95;46595 B17088.120;46822 B17088.96;40051 B17088.139;42291 B17088.166;42582 B17088.123;43217 B17088.102;46243 B17088.134;46538 B17088.164;46706 B17088.124;47000 B17088.104;46601 B17088.140;47340 B17088.154;47392 B17088.158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2163015) 67108864, degreeTerms% "15033 1;15035 -1;31079 -1;33785 -1;39075 -1;41435 -1;34282 -1;36552 -1;42027 -1;42737 -1;44224 -1;45282 -1;45510 -1;46004 -1;45542 -1;46006 -1;46595 -1;46822 -1;40052 -1;42292 -1;46229 -1;46540 -1;42653 -1;43222 -1;46750 -1;47005 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47473 -1;47537 -1;47592 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15035 B17088.80;31079 B17088.141;33785 B17088.89;39075 B17088.117;41435 B17088.149;34282 B17088.131;36552 B17088.91;42027 B17088.118;42737 B17088.92;44224 B17088.138;45282 B17088.163;45510 B17088.119;46004 B17088.94;45542 B17088.132;46006 B17088.95;46595 B17088.120;46822 B17088.96;40052 B17088.142;42292 B17088.147;46229 B17088.157;46540 B17088.150;42653 B17088.135;43222 B17088.107;46750 B17088.126;47005 B17088.108;46601 B17088.140;47340 B17088.154;47392 B17088.158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-815789) 33554432, degreeTerms% "15033 1;15034 -1;36818 -1;37444 -1;39350 -1;41747 -1;39401 -1;41751 -1;45364 -1;46065 -1;40051 -1;42291 -1;42582 -1;43217 -1;46243 -1;46538 -1;46706 -1;47000 -1;40052 -1;42292 -1;46229 -1;46540 -1;42653 -1;43222 -1;46750 -1;47005 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47473 -1;47537 -1;47592 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15034 B17088.80;36818 B17088.143;37444 B17088.97;39350 B17088.121;41747 B17088.98;39401 B17088.133;41751 B17088.99;45364 B17088.122;46065 B17088.100;40051 B17088.139;42291 B17088.166;42582 B17088.123;43217 B17088.102;46243 B17088.134;46538 B17088.164;46706 B17088.124;47000 B17088.104;40052 B17088.142;42292 B17088.147;46229 B17088.157;46540 B17088.150;42653 B17088.135;43222 B17088.107;46750 B17088.126;47005 B17088.108;46601 B17088.140;47340 B17088.154;47392 B17088.158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-216341) 33554432, degreeTerms% "15040 1;15044 -1;26409 -1;30199 -2;36369 -1;33780 -2;36551 -2;41437 -2;42739 -2;45278 -1;46007 -2;46824 -1;37448 -1;41754 -2;46068 -1;42289 -2;43221 -2;46536 -2;47003 -2;47342 -1;47472 -2;47593 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15044 B17088.80;26409 B17088.81;30199 B17088.82;30199 B17088.83;36369 B17088.84;33780 B17088.85;36551 B17088.86;41437 B17088.162;42739 B17088.88;33780 B17088.89;41437 B17088.149;36551 B17088.91;42739 B17088.92;45278 B17088.163;46007 B17088.94;46007 B17088.95;46824 B17088.96;37448 B17088.97;41754 B17088.98;41754 B17088.99;46068 B17088.100;42289 B17088.166;43221 B17088.102;46536 B17088.164;47003 B17088.104;42289 B17088.147;46536 B17088.150;43221 B17088.107;47003 B17088.108;47342 B17088.154;47472 B17088.110;47472 B17088.145;47593 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-42429) 8388608, degreeTerms% "15040 1;15043 -1;27189 -1;30199 -1;34024 -1;36369 -1;34268 -1;36551 -1;42029 -2;42739 -2;39099 -1;41437 -1;45543 -1;46007 -1;46597 -1;46824 -1;39407 -1;41754 -1;45399 -1;46068 -1;42645 -1;43221 -1;46748 -2;47003 -2;46219 -1;46536 -1;47409 -1;47472 -1;47538 -1;47593 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15043 B17088.146;27189 B17088.113;30199 B17088.82;34024 B17088.114;36369 B17088.84;34268 B17088.115;36551 B17088.86;42029 B17088.116;42739 B17088.88;39099 B17088.117;41437 B17088.149;42029 B17088.118;42739 B17088.92;45543 B17088.119;46007 B17088.94;46597 B17088.120;46824 B17088.96;39407 B17088.121;41754 B17088.98;45399 B17088.122;46068 B17088.100;42645 B17088.123;43221 B17088.102;46748 B17088.124;47003 B17088.104;46219 B17088.157;46536 B17088.150;46748 B17088.126;47003 B17088.108;47409 B17088.127;47472 B17088.110;47538 B17088.128;47593 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-42429) 8388608, degreeTerms% "15040 1;15043 -1;27189 -1;30199 -1;34024 -1;36369 -1;39099 -1;41437 -1;42029 -2;42739 -2;34268 -1;36551 -1;45543 -1;46007 -1;46597 -1;46824 -1;39407 -1;41754 -1;45399 -1;46068 -1;46219 -1;46536 -1;46748 -2;47003 -2;42645 -1;43221 -1;47409 -1;47472 -1;47538 -1;47593 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15043 B17088.146;27189 B17088.113;30199 B17088.82;34024 B17088.114;36369 B17088.84;34268 B17088.115;36551 B17088.86;42029 B17088.116;42739 B17088.88;39099 B17088.117;41437 B17088.149;42029 B17088.118;42739 B17088.92;45543 B17088.119;46007 B17088.94;46597 B17088.120;46824 B17088.96;39407 B17088.121;41754 B17088.98;45399 B17088.122;46068 B17088.100;42645 B17088.123;43221 B17088.102;46748 B17088.124;47003 B17088.104;46219 B17088.157;46536 B17088.150;46748 B17088.126;47003 B17088.108;47409 B17088.127;47472 B17088.110;47538 B17088.128;47593 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-357547) 33554432, degreeTerms% "15040 1;15042 -1;31044 -1;33780 -1;34268 -1;36551 -1;39099 -1;41437 -1;42029 -1;42739 -1;44183 -1;45278 -1;45543 -2;46007 -2;46597 -1;46824 -1;40031 -1;42289 -1;42645 -1;43221 -1;46219 -1;46536 -1;46748 -1;47003 -1;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;47593 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15042 B17088.146;31044 B17088.137;33780 B17088.85;34268 B17088.115;36551 B17088.86;39099 B17088.130;41437 B17088.162;42029 B17088.116;42739 B17088.88;44183 B17088.138;45278 B17088.163;45543 B17088.119;46007 B17088.94;45543 B17088.132;46007 B17088.95;46597 B17088.120;46824 B17088.96;40031 B17088.139;42289 B17088.166;42645 B17088.123;43221 B17088.102;46219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.104;46603 B17088.140;47342 B17088.154;47409 B17088.127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B17088.128;47593 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-357547) 33554432, degreeTerms% "15040 1;15042 -1;31044 -1;33780 -1;39099 -1;41437 -1;34268 -1;36551 -1;42029 -1;42739 -1;44183 -1;45278 -1;45543 -2;46007 -2;46597 -1;46824 -1;40031 -1;42289 -1;46219 -1;46536 -1;42645 -1;43221 -1;46748 -1;47003 -1;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;47593 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15042 B17088.146;31044 B17088.137;33780 B17088.85;34268 B17088.115;36551 B17088.86;39099 B17088.130;41437 B17088.162;42029 B17088.116;42739 B17088.88;44183 B17088.138;45278 B17088.163;45543 B17088.119;46007 B17088.94;45543 B17088.132;46007 B17088.95;46597 B17088.120;46824 B17088.96;40031 B17088.139;42289 B17088.166;42645 B17088.123;43221 B17088.102;46219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.104;46603 B17088.140;47342 B17088.154;47409 B17088.127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B17088.128;47593 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-11747) 1048576, degreeTerms% "15040 1;15041 -1;36824 -1;37448 -1;39407 -2;41754 -2;45399 -1;46068 -1;40031 -2;42289 -2;42645 -2;43221 -2;46219 -2;46536 -2;46748 -2;47003 -2;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;47593 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15041 B17088.80;36824 B17088.143;37448 B17088.97;39407 B17088.121;41754 B17088.98;39407 B17088.133;41754 B17088.99;45399 B17088.122;46068 B17088.100;40031 B17088.139;42289 B17088.166;42645 B17088.123;43221 B17088.102;46219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.104;40031 B17088.142;42289 B17088.147;46219 B17088.157;46536 B17088.150;42645 B17088.135;43221 B17088.107;46748 B17088.126;47003 B17088.108;46603 B17088.140;47342 B17088.154;47409 B17088.127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B17088.128;47593 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1368619) 67108864, degreeTerms% "15045 1;15049 -1;26415 -1;30208 -2;36370 -1;33821 -2;36563 -2;41441 -2;42740 -2;45283 -1;46009 -2;46825 -1;37488 -1;41805 -2;46070 -1;42328 -2;43248 -2;46549 -2;47014 -2;47346 -1;47480 -2;47594 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15049 B17088.80;26415 B17088.81;30208 B17088.82;30208 B17088.83;36370 B17088.84;33821 B17088.85;36563 B17088.86;41441 B17088.87;42740 B17088.88;33821 B17088.89;41441 B17088.90;36563 B17088.91;42740 B17088.92;45283 B17088.93;46009 B17088.94;46009 B17088.95;46825 B17088.96;37488 B17088.97;41805 B17088.98;41805 B17088.99;46070 B17088.100;42328 B17088.101;43248 B17088.102;46549 B17088.103;47014 B17088.104;42328 B17088.105;46549 B17088.106;43248 B17088.107;47014 B17088.108;47346 B17088.144;47480 B17088.110;47480 B17088.145;47594 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1462313) 67108864, degreeTerms% "15045 1;15048 -1;27130 -1;30208 -1;33975 -1;36370 -1;34208 -1;36563 -1;41975 -2;42740 -2;39057 -1;41441 -1;45470 -1;46009 -1;46574 -1;46825 -1;39370 -1;41805 -1;45347 -1;46070 -1;42587 -1;43248 -1;46675 -2;47014 -2;46240 -1;46549 -1;47401 -1;47480 -1;47539 -1;47594 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15048 B17088.146;27130 B17088.113;30208 B17088.82;33975 B17088.114;36370 B17088.84;34208 B17088.115;36563 B17088.86;41975 B17088.167;42740 B17088.88;39057 B17088.117;41441 B17088.90;41975 B17088.155;42740 B17088.92;45470 B17088.119;46009 B17088.94;46574 B17088.171;46825 B17088.96;39370 B17088.121;41805 B17088.98;45347 B17088.122;46070 B17088.100;42587 B17088.123;43248 B17088.102;46675 B17088.124;47014 B17088.104;46240 B17088.157;46549 B17088.106;46675 B17088.126;47014 B17088.108;47401 B17088.158;47480 B17088.110;47539 B17088.128;47594 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17264
end
