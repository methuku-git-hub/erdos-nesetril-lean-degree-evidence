module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-793121) 16777216, degreeTerms% "05504 1;05507 -1;18028 -1;18255 -1;18988 -1;19146 -1;22183 -1;22359 -1;22918 -1;23013 -1;25648 -1;25698 -1;26108 -1;26219 -1;26283 -1;26328 -1;27054 -1;27132 -1;27468 -1;27559 -1;27785 -1;27872 -1;28535 -1;28601 -1;29205 -1;29283 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;30032 -1;30119 -1;30210 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05507 P000.0025;18028 P001.0357;18255 R003.1107;18988 P001.0335;19146 P000.0306;22183 P001.0350;22359 P000.0307;22918 P001.0336;23013 P000.0308;25648 R003.1111;25698 P000.0313;26108 P001.0339;26219 P000.0314;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;27468 P001.0359;27559 P001.0321;27785 R003.1108;27872 P001.0322;28535 P001.0354;28601 P001.0323;29205 P001.0344;29283 P001.0324;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-938755) 33554432, degreeTerms% "05504 1;05506 -1;18084 -1;18299 -1;22227 -1;22397 -1;19099 -1;19260 -1;22956 -1;23078 -1;25648 -1;25698 -1;26108 -1;26219 -1;26283 -1;26328 -1;27054 -1;27132 -1;27611 -1;27646 -1;28655 -1;28721 -1;27935 -1;27977 -1;29348 -1;29426 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;30032 -1;30119 -1;30210 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05506 P000.0025;18084 P001.0361;18299 P000.0309;22227 P001.0337;22397 P000.0310;19099 P001.0351;19260 P000.0311;22956 P001.0338;23078 P000.0312;25648 R003.1111;25698 P000.0313;26108 P001.0339;26219 P000.0314;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;27611 P001.0362;27646 P001.0325;28655 P001.0345;28721 P001.0326;27935 P001.0355;27977 P001.0327;29348 P001.0346;29426 P001.0328;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (225959) 8388608, degreeTerms% "05504 1;05505 -1;24483 -1;24565 -1;24871 -1;24935 -1;24888 -1;24989 -1;27304 -1;27340 -1;27468 -1;27559 -1;27785 -1;27872 -1;28535 -1;28601 -1;29205 -1;29283 -1;27611 -1;27646 -1;28655 -1;28721 -1;27935 -1;27977 -1;29348 -1;29426 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;30032 -1;30119 -1;30210 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05505 P000.0025;24483 P001.0363;24565 P000.0317;24871 P001.0366;24935 P000.0318;24888 P001.0353;24989 P000.0319;27304 P001.0342;27340 P001.0320;27468 P001.0359;27559 P001.0321;27785 R003.1108;27872 P001.0322;28535 P001.0354;28601 P001.0323;29205 P001.0344;29283 P001.0324;27611 P001.0362;27646 P001.0325;28655 P001.0345;28721 P001.0326;27935 P001.0355;27977 P001.0327;29348 P001.0346;29426 P001.0328;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (247981) 16777216, degreeTerms% "05511 1;05517 -1;16350 -1;17138 -1;17169 -1;18740 -1;18256 -1;19147 -1;22360 -1;23014 -1;18310 -1;22399 -1;19269 -1;23080 -1;25699 -1;26220 -1;26330 -1;27133 -1;24563 -1;24934 -1;24988 -1;27339 -1;27558 -1;27871 -1;28602 -1;29284 -1;27648 -1;28723 -1;27979 -1;29428 -1;29768 -1;29953 -1;30034 -1;30211 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05517 P000.0025;16350 P000.0301;17138 P000.0302;17169 P000.0303;18740 P000.0304;18256 R003.1107;19147 P000.0306;22360 P000.0307;23014 P000.0308;18310 P000.0309;22399 P000.0310;19269 P000.0311;23080 P000.0312;25699 P000.0313;26220 P000.0314;26330 P000.0315;27133 P000.0316;24563 P000.0317;24934 P000.0318;24988 P000.0319;27339 P001.0320;27558 P001.0321;27871 P001.0322;28602 P001.0323;29284 P001.0324;27648 P001.0325;28723 P001.0326;27979 P001.0327;29428 P001.0328;29768 P001.0329;29953 P001.0330;30034 P001.0331;30211 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-55185) 16777216, degreeTerms% "05511 1;05516 -1;16915 -1;17138 -1;18636 -1;18740 -1;18989 -1;19147 -1;22919 -1;23014 -1;22229 -1;22399 -1;22958 -1;23080 -1;26109 -1;26220 -1;27055 -1;27133 -1;24870 -1;24934 -1;27303 -1;27339 -1;27784 -1;27871 -1;29206 -1;29284 -1;28657 -1;28723 -1;29350 -1;29428 -1;29907 -1;29953 -1;30120 -1;30211 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05516 P000.0025;16915 P001.0365;17138 P000.0302;18636 P001.0334;18740 P000.0304;18989 P001.0335;19147 P000.0306;22919 P001.0336;23014 P000.0308;22229 P001.0337;22399 P000.0310;22958 P001.0338;23080 P000.0312;26109 P001.0339;26220 P000.0314;27055 P001.0340;27133 P000.0316;24870 P001.0366;24934 P000.0318;27303 P001.0342;27339 P001.0320;27784 R003.1108;27871 P001.0322;29206 P001.0344;29284 P001.0324;28657 P001.0345;28723 P001.0326;29350 P001.0346;29428 P001.0328;29907 P001.0347;29953 P001.0330;30120 P001.0348;30211 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2406459) 67108864, degreeTerms% "05511 1;05515 -1;16936 -1;17169 -1;18636 -1;18740 -1;22184 -1;22360 -1;22919 -1;23014 -1;19109 -1;19269 -1;22958 -1;23080 -1;26285 -1;26330 -1;27055 -1;27133 -1;24887 -1;24988 -1;27303 -1;27339 -1;28536 -1;28602 -1;29206 -1;29284 -1;27937 -1;27979 -1;29350 -1;29428 -1;29991 -1;30034 -1;30120 -1;30211 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05515 P000.0025;16936 P001.0349;17169 P000.0303;18636 P001.0334;18740 P000.0304;22184 P001.0350;22360 P000.0307;22919 P001.0336;23014 P000.0308;19109 P001.0351;19269 P000.0311;22958 P001.0338;23080 P000.0312;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;24887 P001.0353;24988 P000.0319;27303 P001.0342;27339 P001.0320;28536 P001.0354;28602 P001.0323;29206 P001.0344;29284 P001.0324;27937 R003.1110;27979 P001.0327;29350 P001.0346;29428 P001.0328;29991 P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (327197) 67108864, degreeTerms% "05511 1;05514 -1;18029 -1;18256 -1;18989 -1;19147 -1;22184 -1;22360 -1;22919 -1;23014 -1;25649 -1;25699 -1;26109 -1;26220 -1;26285 -1;26330 -1;27055 -1;27133 -1;27467 -1;27558 -1;27784 -1;27871 -1;28536 -1;28602 -1;29206 -1;29284 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;30034 -1;30120 -1;30211 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05514 P000.0025;18029 P001.0357;18256 R003.1107;18989 P001.0335;19147 P000.0306;22184 P001.0350;22360 P000.0307;22919 P001.0336;23014 P000.0308;25649 R003.1111;25699 P000.0313;26109 P001.0339;26220 P000.0314;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;27467 P001.0359;27558 P001.0321;27784 R003.1108;27871 P001.0322;28536 P001.0354;28602 P001.0323;29206 P001.0344;29284 P001.0324;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-685935) 67108864, degreeTerms% "05511 1;05513 -1;18093 -1;18310 -1;22229 -1;22399 -1;19109 -1;19269 -1;22958 -1;23080 -1;25649 -1;25699 -1;26109 -1;26220 -1;26285 -1;26330 -1;27055 -1;27133 -1;27613 -1;27648 -1;28657 -1;28723 -1;27937 -1;27979 -1;29350 -1;29428 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;30034 -1;30120 -1;30211 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05513 P000.0025;18093 P001.0361;18310 P000.0309;22229 P001.0337;22399 P000.0310;19109 P001.0351;19269 P000.0311;22958 P001.0338;23080 P000.0312;25649 R003.1111;25699 P000.0313;26109 P001.0339;26220 P000.0314;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;27613 R003.1112;27648 P001.0325;28657 P001.0345;28723 P001.0326;27937 R003.1110;27979 P001.0327;29350 P001.0346;29428 P001.0328;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2338979) 67108864, degreeTerms% "05511 1;05512 -1;24481 -1;24563 -1;24870 -1;24934 -1;24887 -1;24988 -1;27303 -1;27339 -1;27467 -1;27558 -1;27784 -1;27871 -1;28536 -1;28602 -1;29206 -1;29284 -1;27613 -1;27648 -1;28657 -1;28723 -1;27937 -1;27979 -1;29350 -1;29428 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;30034 -1;30120 -1;30211 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05512 P000.0025;24481 P001.0363;24563 P000.0317;24870 P001.0366;24934 P000.0318;24887 P001.0353;24988 P000.0319;27303 P001.0342;27339 P001.0320;27467 P001.0359;27558 P001.0321;27784 R003.1108;27871 P001.0322;28536 P001.0354;28602 P001.0323;29206 P001.0344;29284 P001.0324;27613 R003.1112;27648 P001.0325;28657 P001.0345;28723 P001.0326;27937 R003.1110;27979 P001.0327;29350 P001.0346;29428 P001.0328;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2141873) 67108864, degreeTerms% "02575 1;02579 -1;05524 -1;07635 -1;07735 -1;10445 -1;09644 -1;10430 -1;12854 -1;13640 -1;09896 -1;13044 -1;11141 -1;13859 -1;13476 -1;13850 -1;14765 -1;15054 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02579 P000.0000;05524 P000.0029;07635 P000.0026;09644 P000.0030;10430 P000.0028;07735 P000.0003;10445 P000.0004;12854 P000.0007;13640 P000.0008;09896 P000.0019;13044 P000.0020;13476 P000.0023;13850 P000.0024;11141 P000.0011;13859 P000.0012;14765 P000.0015;15054 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-675335) 33554432, degreeTerms% "02575 1;02584 -1;05502 -1;07635 -1;09622 -1;10445 -1;07727 -1;10430 -1;12841 -1;13640 -1;09865 -1;13044 -1;13483 -1;13859 -1;11131 -1;13850 -1;14737 -1;15054 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02584 P000.0000;05502 P000.0025;07635 P000.0026;07727 P000.0027;10430 P000.0028;09622 P000.0002;10445 P000.0004;12841 P000.0006;13640 P000.0008;09865 P000.0018;13044 P000.0020;11131 P000.0022;13850 P000.0024;13483 P000.0010;13859 P000.0012;14737 P000.0014;15054 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-731839) 33554432, degreeTerms% "02575 1;02577 -1;06233 -1;07735 -1;09622 -1;10445 -1;12526 -1;12854 -1;12841 -1;13640 -1;10298 -1;11141 -1;13483 -1;13859 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02577 P000.0000;06233 P000.0001;09622 P000.0002;07735 P000.0003;10445 P000.0004;12526 P000.0005;12841 P000.0006;12854 P000.0007;13640 P000.0008;10298 P000.0009;13483 P000.0010;11141 P000.0011;13859 P000.0012;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2042645) 67108864, degreeTerms% "02575 1;02578 -1;06351 -1;09644 -1;07727 -1;10430 -1;12526 -1;12854 -1;12841 -1;13640 -1;10383 -1;13476 -1;11131 -1;13850 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02578 P000.0000;06351 P000.0032;07727 P000.0027;09644 P000.0030;10430 P000.0028;12526 P000.0005;12841 P000.0006;12854 P000.0007;13640 P000.0008;10383 P000.0021;11131 P000.0022;13476 P000.0023;13850 P000.0024;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (41753) 8388608, degreeTerms% "02575 1;02576 -1;08304 -1;09896 -1;09865 -1;13044 -1;10298 -1;11141 -1;13483 -1;13859 -1;10383 -1;13476 -1;11131 -1;13850 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02576 P000.0000;08304 P000.0017;09865 P000.0018;09896 P000.0019;13044 P000.0020;10383 P000.0021;11131 P000.0022;13476 P000.0023;13850 P000.0024;10298 P000.0009;13483 P000.0010;11141 P000.0011;13859 P000.0012;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (241473) 8388608, degreeTerms% "05518 1;05524 -1;16351 -1;17139 -1;17170 -1;18741 -1;18257 -1;19149 -1;22361 -1;23016 -1;18313 -1;22400 -1;19270 -1;23081 -1;25701 -1;26222 -1;26334 -1;27138 -1;24566 -1;24937 -1;24991 -1;27342 -1;27560 -1;27874 -1;28606 -1;29289 -1;27651 -1;28727 -1;27983 -1;29433 -1;29772 -1;29958 -1;30039 -1;30212 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05524 P000.0025;16351 P000.0301;17139 P000.0302;17170 P000.0303;18741 P000.0304;18257 R003.1107;19149 P000.0306;22361 P000.0307;23016 P000.0308;18313 P000.0309;22400 P000.0310;19270 P000.0311;23081 P000.0312;25701 P000.0313;26222 P000.0314;26334 P000.0315;27138 P000.0316;24566 P000.0317;24937 P000.0318;24991 P000.0319;27342 P001.0320;27560 P001.0321;27874 P001.0322;28606 P001.0323;29289 P001.0324;27651 P001.0325;28727 P001.0326;27983 P001.0327;29433 P001.0328;29772 P001.0329;29958 P001.0330;30039 P001.0331;30212 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1760009) 67108864, degreeTerms% "05518 1;05523 -1;16913 -1;17139 -1;18637 -1;18741 -1;18990 -1;19149 -1;22920 -1;23016 -1;22230 -1;22400 -1;22959 -1;23081 -1;26111 -1;26222 -1;27060 -1;27138 -1;24870 -1;24937 -1;27305 -1;27342 -1;27784 -1;27874 -1;29211 -1;29289 -1;28661 -1;28727 -1;29355 -1;29433 -1;29912 -1;29958 -1;30121 -1;30212 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05523 P000.0025;16913 P001.0333;17139 P000.0302;18637 P001.0334;18741 P000.0304;18990 P001.0335;19149 P000.0306;22920 P001.0336;23016 P000.0308;22230 P001.0337;22400 P000.0310;22959 P001.0338;23081 P000.0312;26111 P001.0339;26222 P000.0314;27060 P001.0340;27138 P000.0316;24870 R003.1115;24937 P000.0318;27305 P001.0342;27342 P001.0320;27784 P001.0343;27874 P001.0322;29211 P001.0344;29289 P001.0324;28661 P001.0345;28727 P001.0326;29355 P001.0346;29433 P001.0328;29912 P001.0347;29958 P001.0330;30121 P001.0348;30212 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-434783) 67108864, degreeTerms% "05518 1;05522 -1;16937 -1;17170 -1;18637 -1;18741 -1;22185 -1;22361 -1;22920 -1;23016 -1;19110 -1;19270 -1;22959 -1;23081 -1;26289 -1;26334 -1;27060 -1;27138 -1;24890 -1;24991 -1;27305 -1;27342 -1;28540 -1;28606 -1;29211 -1;29289 -1;27941 -1;27983 -1;29355 -1;29433 -1;29996 -1;30039 -1;30121 -1;30212 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05522 P000.0025;16937 P001.0349;17170 P000.0303;18637 P001.0334;18741 P000.0304;22185 P001.0350;22361 P000.0307;22920 P001.0336;23016 P000.0308;19110 P001.0351;19270 P000.0311;22959 P001.0338;23081 P000.0312;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;24890 P001.0353;24991 P000.0319;27305 P001.0342;27342 P001.0320;28540 P001.0354;28606 P001.0323;29211 P001.0344;29289 P001.0324;27941 R003.1110;27983 P001.0327;29355 P001.0346;29433 P001.0328;29996 P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1900985) 67108864, degreeTerms% "05518 1;05521 -1;18032 -1;18257 -1;18990 -1;19149 -1;22185 -1;22361 -1;22920 -1;23016 -1;25653 -1;25701 -1;26111 -1;26222 -1;26289 -1;26334 -1;27060 -1;27138 -1;27469 -1;27560 -1;27784 -1;27874 -1;28540 -1;28606 -1;29211 -1;29289 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30039 -1;30121 -1;30212 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05521 P000.0025;18032 P001.0357;18257 R003.1107;18990 P001.0335;19149 P000.0306;22185 P001.0350;22361 P000.0307;22920 P001.0336;23016 P000.0308;25653 R003.1111;25701 P000.0313;26111 P001.0339;26222 P000.0314;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;27469 P001.0359;27560 P001.0321;27784 P001.0343;27874 P001.0322;28540 P001.0354;28606 P001.0323;29211 P001.0344;29289 P001.0324;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1831281) 33554432, degreeTerms% "05518 1;05520 -1;18096 -1;18313 -1;22230 -1;22400 -1;19110 -1;19270 -1;22959 -1;23081 -1;25653 -1;25701 -1;26111 -1;26222 -1;26289 -1;26334 -1;27060 -1;27138 -1;27616 -1;27651 -1;28661 -1;28727 -1;27941 -1;27983 -1;29355 -1;29433 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30039 -1;30121 -1;30212 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05520 P000.0025;18096 P001.0361;18313 P000.0309;22230 P001.0337;22400 P000.0310;19110 P001.0351;19270 P000.0311;22959 P001.0338;23081 P000.0312;25653 R003.1111;25701 P000.0313;26111 P001.0339;26222 P000.0314;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;27616 R003.1112;27651 P001.0325;28661 P001.0345;28727 P001.0326;27941 R003.1110;27983 P001.0327;29355 P001.0346;29433 P001.0328;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-381757) 33554432, degreeTerms% "05518 1;05519 -1;24484 -1;24566 -1;24870 -1;24937 -1;24890 -1;24991 -1;27305 -1;27342 -1;27469 -1;27560 -1;27784 -1;27874 -1;28540 -1;28606 -1;29211 -1;29289 -1;27616 -1;27651 -1;28661 -1;28727 -1;27941 -1;27983 -1;29355 -1;29433 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30039 -1;30121 -1;30212 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05519 P000.0025;24484 P001.0363;24566 P000.0317;24870 R003.1115;24937 P000.0318;24890 P001.0353;24991 P000.0319;27305 P001.0342;27342 P001.0320;27469 P001.0359;27560 P001.0321;27784 P001.0343;27874 P001.0322;28540 P001.0354;28606 P001.0323;29211 P001.0344;29289 P001.0324;27616 R003.1112;27651 P001.0325;28661 P001.0345;28727 P001.0326;27941 R003.1110;27983 P001.0327;29355 P001.0346;29433 P001.0328;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (159125) 67108864, degreeTerms% "02596 1;02600 -1;05531 -1;07642 -1;07748 -1;10459 -1;09651 -1;10437 -1;12860 -1;13647 -1;09882 -1;13038 -1;11162 -1;13887 -1;13469 -1;13843 -1;14779 -1;15061 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02600 P000.0000;05531 P000.0029;07642 P000.0026;09651 P000.0030;10437 P000.0028;07748 P000.0003;10459 P000.0004;12860 P000.0007;13647 P000.0008;09882 P000.0019;13038 P000.0020;13469 P000.0023;13843 P000.0024;11162 P000.0011;13887 P000.0012;14779 P000.0015;15061 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1435447) 33554432, degreeTerms% "02596 1;02605 -1;05509 -1;07642 -1;09636 -1;10459 -1;07720 -1;10437 -1;12847 -1;13647 -1;09809 -1;13038 -1;13511 -1;13887 -1;11085 -1;13843 -1;14730 -1;15061 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02605 P000.0000;05509 P000.0025;07642 P000.0026;07720 P000.0027;10437 P000.0028;09636 P003.1154;10459 P000.0004;12847 P000.0006;13647 P000.0008;09809 P000.0018;13038 P000.0020;11085 P000.0022;13843 P000.0024;13511 P000.0045;13887 P000.0012;14730 P000.0014;15061 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (274163) 33554432, degreeTerms% "02596 1;02598 -1;06359 -1;07748 -1;09636 -1;10459 -1;12533 -1;12860 -1;12847 -1;13647 -1;10390 -1;11162 -1;13511 -1;13887 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02598 P000.0000;06359 P000.0001;09636 P003.1154;07748 P000.0003;10459 P000.0004;12533 P000.0005;12847 P000.0006;12860 P000.0007;13647 P000.0008;10390 P000.0034;13511 P000.0045;11162 P000.0011;13887 P000.0012;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (341165) 67108864, degreeTerms% "02596 1;02599 -1;06344 -1;09651 -1;07720 -1;10437 -1;12533 -1;12860 -1;12847 -1;13647 -1;10362 -1;13469 -1;11085 -1;13843 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02599 P000.0000;06344 P000.0032;07720 P000.0027;09651 P000.0030;10437 P000.0028;12533 P000.0005;12847 P000.0006;12860 P000.0007;13647 P000.0008;10362 P000.0021;11085 P000.0022;13469 P000.0023;13843 P000.0024;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (156271) 67108864, degreeTerms% "02596 1;02597 -1;08249 -1;09882 -1;09809 -1;13038 -1;10390 -1;11162 -1;13511 -1;13887 -1;10362 -1;13469 -1;11085 -1;13843 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02597 P000.0000;08249 P000.0017;09809 P000.0018;09882 P000.0019;13038 P000.0020;10362 P000.0021;11085 P000.0022;13469 P000.0023;13843 P000.0024;10390 P000.0034;13511 P000.0045;11162 P000.0011;13887 P000.0012;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-585795) 67108864, degreeTerms% "05525 1;05531 -1;16352 -1;17140 -1;17172 -1;18743 -1;18258 -1;19150 -1;22362 -1;23017 -1;18311 -1;22402 -1;19273 -1;23085 -1;25700 -1;26223 -1;26336 -1;27139 -1;24567 -1;24938 -1;24994 -1;27343 -1;27561 -1;27875 -1;28607 -1;29290 -1;27653 -1;28729 -1;27985 -1;29435 -1;29773 -1;29959 -1;30041 -1;30213 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05531 P000.0025;16352 P000.0301;17140 P000.0302;17172 P000.0303;18743 P000.0304;18258 R003.1107;19150 P000.0306;22362 P000.0307;23017 P000.0308;18311 P000.0309;22402 P000.0310;19273 P000.0311;23085 P000.0312;25700 P000.0313;26223 P000.0314;26336 P000.0315;27139 P000.0316;24567 P000.0317;24938 P000.0318;24994 P000.0319;27343 P001.0320;27561 P001.0321;27875 P001.0322;28607 P001.0323;29290 P001.0324;27653 P001.0325;28729 P001.0326;27985 P001.0327;29435 P001.0328;29773 P001.0329;29959 P001.0330;30041 P001.0331;30213 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (258563) 8388608, degreeTerms% "05525 1;05530 -1;16914 -1;17140 -1;18639 -1;18743 -1;18991 -1;19150 -1;22921 -1;23017 -1;22232 -1;22402 -1;22963 -1;23085 -1;26112 -1;26223 -1;27061 -1;27139 -1;24871 -1;24938 -1;27306 -1;27343 -1;27785 -1;27875 -1;29212 -1;29290 -1;28663 -1;28729 -1;29357 -1;29435 -1;29913 -1;29959 -1;30122 -1;30213 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05530 P000.0025;16914 P001.0333;17140 P000.0302;18639 P001.0334;18743 P000.0304;18991 P001.0335;19150 P000.0306;22921 P001.0336;23017 P000.0308;22232 P001.0337;22402 P000.0310;22963 P001.0338;23085 P000.0312;26112 P001.0339;26223 P000.0314;27061 P001.0340;27139 P000.0316;24871 R003.1115;24938 P000.0318;27306 P001.0342;27343 P001.0320;27785 P001.0343;27875 P001.0322;29212 P001.0344;29290 P001.0324;28663 P001.0345;28729 P001.0326;29357 P001.0346;29435 P001.0328;29913 P001.0347;29959 P001.0330;30122 P001.0348;30213 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (220459) 16777216, degreeTerms% "05525 1;05529 -1;16940 -1;17172 -1;18639 -1;18743 -1;22186 -1;22362 -1;22921 -1;23017 -1;19113 -1;19273 -1;22963 -1;23085 -1;26291 -1;26336 -1;27061 -1;27139 -1;24893 -1;24994 -1;27306 -1;27343 -1;28541 -1;28607 -1;29212 -1;29290 -1;27943 -1;27985 -1;29357 -1;29435 -1;29998 -1;30041 -1;30122 -1;30213 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05529 P000.0025;16940 P001.0349;17172 P000.0303;18639 P001.0334;18743 P000.0304;22186 P001.0350;22362 P000.0307;22921 P001.0336;23017 P000.0308;19113 P001.0351;19273 P000.0311;22963 P001.0338;23085 P000.0312;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;24893 P001.0353;24994 P000.0319;27306 P001.0342;27343 P001.0320;28541 P001.0354;28607 P001.0323;29212 P001.0344;29290 P001.0324;27943 R003.1110;27985 P001.0327;29357 P001.0346;29435 P001.0328;29998 P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1477497) 67108864, degreeTerms% "05525 1;05528 -1;18033 -1;18258 -1;18991 -1;19150 -1;22186 -1;22362 -1;22921 -1;23017 -1;25652 -1;25700 -1;26112 -1;26223 -1;26291 -1;26336 -1;27061 -1;27139 -1;27470 -1;27561 -1;27785 -1;27875 -1;28541 -1;28607 -1;29212 -1;29290 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;30041 -1;30122 -1;30213 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05528 P000.0025;18033 P001.0357;18258 R003.1107;18991 P001.0335;19150 P000.0306;22186 P001.0350;22362 P000.0307;22921 P001.0336;23017 P000.0308;25652 R003.1111;25700 P000.0313;26112 P001.0339;26223 P000.0314;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;27470 P001.0359;27561 P001.0321;27785 P001.0343;27875 P001.0322;28541 P001.0354;28607 P001.0323;29212 P001.0344;29290 P001.0324;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3651001) 67108864, degreeTerms% "05525 1;05527 -1;18094 -1;18311 -1;22232 -1;22402 -1;19113 -1;19273 -1;22963 -1;23085 -1;25652 -1;25700 -1;26112 -1;26223 -1;26291 -1;26336 -1;27061 -1;27139 -1;27618 -1;27653 -1;28663 -1;28729 -1;27943 -1;27985 -1;29357 -1;29435 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;30041 -1;30122 -1;30213 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05527 P000.0025;18094 P001.0361;18311 P000.0309;22232 P001.0337;22402 P000.0310;19113 P001.0351;19273 P000.0311;22963 P001.0338;23085 P000.0312;25652 R003.1111;25700 P000.0313;26112 P001.0339;26223 P000.0314;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;27618 R003.1112;27653 P001.0325;28663 P001.0345;28729 P001.0326;27943 R003.1110;27985 P001.0327;29357 P001.0346;29435 P001.0328;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2035181) 67108864, degreeTerms% "05525 1;05526 -1;24485 -1;24567 -1;24871 -1;24938 -1;24893 -1;24994 -1;27306 -1;27343 -1;27470 -1;27561 -1;27785 -1;27875 -1;28541 -1;28607 -1;29212 -1;29290 -1;27618 -1;27653 -1;28663 -1;28729 -1;27943 -1;27985 -1;29357 -1;29435 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;30041 -1;30122 -1;30213 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05526 P000.0025;24485 P001.0363;24567 P000.0317;24871 R003.1115;24938 P000.0318;24893 P001.0353;24994 P000.0319;27306 P001.0342;27343 P001.0320;27470 P001.0359;27561 P001.0321;27785 P001.0343;27875 P001.0322;28541 P001.0354;28607 P001.0323;29212 P001.0344;29290 P001.0324;27618 R003.1112;27653 P001.0325;28663 P001.0345;28729 P001.0326;27943 R003.1110;27985 P001.0327;29357 P001.0346;29435 P001.0328;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-987821) 33554432, degreeTerms% "02614 1;02618 -1;05538 -1;07647 -1;07742 -1;10473 -1;09658 -1;10472 -1;12867 -1;13660 -1;09903 -1;13050 -1;11155 -1;13873 -1;13495 -1;13871 -1;14772 -1;15067 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02618 P000.0000;05538 P000.0029;07647 P000.0026;09658 P000.0030;10472 P000.0028;07742 P000.0003;10473 P000.0004;12867 P000.0007;13660 P000.0008;09903 P000.0019;13050 P000.0020;13495 P000.0023;13871 P000.0024;11155 P000.0011;13873 P000.0012;14772 P000.0015;15067 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-304593) 8388608, degreeTerms% "02614 1;02619 -1;05537 -1;07647 -1;09657 -1;10473 -1;07740 -1;10472 -1;12866 -1;13660 -1;09900 -1;13050 -1;13497 -1;13873 -1;11152 -1;13871 -1;14769 -1;15067 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02619 P000.0000;05537 P000.0025;07647 P000.0026;07740 P000.0027;10472 P000.0028;09657 P003.1154;10473 P000.0004;12866 P000.0006;13660 P000.0008;09900 P000.0018;13050 P000.0020;11152 P000.0022;13871 P000.0024;13497 P000.0045;13873 P000.0012;14769 P000.0014;15067 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1078959) 67108864, degreeTerms% "02614 1;02616 -1;06275 -1;07742 -1;09657 -1;10473 -1;12537 -1;12867 -1;12866 -1;13660 -1;10344 -1;11155 -1;13497 -1;13873 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02616 P000.0000;06275 P000.0001;09657 P003.1154;07742 P000.0003;10473 P000.0004;12537 P000.0046;12866 P000.0006;12867 P000.0007;13660 P000.0008;10344 P000.0034;13497 P000.0045;11155 P000.0011;13873 P000.0012;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1208937) 67108864, degreeTerms% "02614 1;02617 -1;06274 -1;09658 -1;07740 -1;10472 -1;12537 -1;12867 -1;12866 -1;13660 -1;10343 -1;13495 -1;11152 -1;13871 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02617 P000.0000;06274 P000.0032;07740 P000.0027;09658 P000.0030;10472 P000.0028;12537 P000.0046;12866 P000.0006;12867 P000.0007;13660 P000.0008;10343 P000.0040;11152 P000.0022;13495 P000.0023;13871 P000.0024;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-325419) 33554432, degreeTerms% "02614 1;02615 -1;08311 -1;09903 -1;09900 -1;13050 -1;10344 -1;11155 -1;13497 -1;13873 -1;10343 -1;13495 -1;11152 -1;13871 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02615 P000.0000;08311 P000.0017;09900 P000.0018;09903 P000.0019;13050 P000.0020;10343 P000.0040;11152 P000.0022;13495 P000.0023;13871 P000.0024;10344 P000.0034;13497 P000.0045;11155 P000.0011;13873 P000.0012;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (55957) 67108864, degreeTerms% "05532 1;05538 -1;16353 -1;17141 -1;17171 -1;18745 -1;18259 -1;19152 -1;22363 -1;23020 -1;18314 -1;22401 -1;19272 -1;23083 -1;25703 -1;26226 -1;26335 -1;27140 -1;24568 -1;24940 -1;24993 -1;27346 -1;27564 -1;27878 -1;28608 -1;29291 -1;27652 -1;28728 -1;27984 -1;29434 -1;29774 -1;29960 -1;30040 -1;30214 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05538 P000.0025;16353 P000.0301;17141 P000.0302;17171 P000.0303;18745 P000.0304;18259 R003.1107;19152 P000.0306;22363 P000.0307;23020 P000.0308;18314 P000.0309;22401 P000.0310;19272 P000.0311;23083 P000.0312;25703 P000.0313;26226 P000.0314;26335 P000.0315;27140 P000.0316;24568 P000.0317;24940 P000.0318;24993 P000.0319;27346 P001.0320;27564 P001.0321;27878 P001.0322;28608 P001.0323;29291 P001.0324;27652 P001.0325;28728 P001.0326;27984 P001.0327;29434 P001.0328;29774 P001.0329;29960 P001.0330;30040 P001.0331;30214 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5538573) 67108864, degreeTerms% "05532 1;05537 -1;16916 -1;17141 -1;18641 -1;18745 -1;18992 -1;19152 -1;22923 -1;23020 -1;22231 -1;22401 -1;22961 -1;23083 -1;26115 -1;26226 -1;27062 -1;27140 -1;24872 -1;24940 -1;27308 -1;27346 -1;27787 -1;27878 -1;29213 -1;29291 -1;28662 -1;28728 -1;29356 -1;29434 -1;29914 -1;29960 -1;30123 -1;30214 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05537 P000.0025;16916 P001.0365;17141 P000.0302;18641 P001.0334;18745 P000.0304;18992 P001.0335;19152 P000.0306;22923 P001.0336;23020 P000.0308;22231 P001.0337;22401 P000.0310;22961 P001.0338;23083 P000.0312;26115 P001.0339;26226 P000.0314;27062 P001.0340;27140 P000.0316;24872 P001.0366;24940 P000.0318;27308 P001.0342;27346 P001.0320;27787 P001.0343;27878 P001.0322;29213 P001.0344;29291 P001.0324;28662 P001.0345;28728 P001.0326;29356 P001.0346;29434 P001.0328;29914 P001.0347;29960 P001.0330;30123 P001.0348;30214 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (47267) 1048576, degreeTerms% "05532 1;05536 -1;16938 -1;17171 -1;18641 -1;18745 -1;22187 -1;22363 -1;22923 -1;23020 -1;19112 -1;19272 -1;22961 -1;23083 -1;26290 -1;26335 -1;27062 -1;27140 -1;24892 -1;24993 -1;27308 -1;27346 -1;28542 -1;28608 -1;29213 -1;29291 -1;27942 -1;27984 -1;29356 -1;29434 -1;29997 -1;30040 -1;30123 -1;30214 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05536 P000.0025;16938 P001.0349;17171 P000.0303;18641 P001.0334;18745 P000.0304;22187 P001.0350;22363 P000.0307;22923 P001.0336;23020 P000.0308;19112 P001.0351;19272 P000.0311;22961 P001.0338;23083 P000.0312;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;24892 P001.0353;24993 P000.0319;27308 P001.0342;27346 P001.0320;28542 P001.0354;28608 P001.0323;29213 P001.0344;29291 P001.0324;27942 R003.1110;27984 P001.0327;29356 P001.0346;29434 P001.0328;29997 P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-161903) 8388608, degreeTerms% "05532 1;05535 -1;18030 -1;18259 -1;18992 -1;19152 -1;22187 -1;22363 -1;22923 -1;23020 -1;25651 -1;25703 -1;26115 -1;26226 -1;26290 -1;26335 -1;27062 -1;27140 -1;27473 -1;27564 -1;27787 -1;27878 -1;28542 -1;28608 -1;29213 -1;29291 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;30040 -1;30123 -1;30214 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05535 P000.0025;18030 P001.0357;18259 R003.1107;18992 P001.0335;19152 P000.0306;22187 P001.0350;22363 P000.0307;22923 P001.0336;23020 P000.0308;25651 R003.1111;25703 P000.0313;26115 P001.0339;26226 P000.0314;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;27473 P001.0359;27564 P001.0321;27787 P001.0343;27878 P001.0322;28542 P001.0354;28608 P001.0323;29213 P001.0344;29291 P001.0324;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2479795) 33554432, degreeTerms% "05532 1;05534 -1;18097 -1;18314 -1;22231 -1;22401 -1;19112 -1;19272 -1;22961 -1;23083 -1;25651 -1;25703 -1;26115 -1;26226 -1;26290 -1;26335 -1;27062 -1;27140 -1;27617 -1;27652 -1;28662 -1;28728 -1;27942 -1;27984 -1;29356 -1;29434 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;30040 -1;30123 -1;30214 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05534 P000.0025;18097 P001.0361;18314 P000.0309;22231 P001.0337;22401 P000.0310;19112 P001.0351;19272 P000.0311;22961 P001.0338;23083 P000.0312;25651 R003.1111;25703 P000.0313;26115 P001.0339;26226 P000.0314;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;27617 R003.1112;27652 P001.0325;28662 P001.0345;28728 P001.0326;27942 R003.1110;27984 P001.0327;29356 P001.0346;29434 P001.0328;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1233987) 67108864, degreeTerms% "05532 1;05533 -1;24486 -1;24568 -1;24872 -1;24940 -1;24892 -1;24993 -1;27308 -1;27346 -1;27473 -1;27564 -1;27787 -1;27878 -1;28542 -1;28608 -1;29213 -1;29291 -1;27617 -1;27652 -1;28662 -1;28728 -1;27942 -1;27984 -1;29356 -1;29434 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;30040 -1;30123 -1;30214 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05533 P000.0025;24486 P001.0363;24568 P000.0317;24872 P001.0366;24940 P000.0318;24892 P001.0353;24993 P000.0319;27308 P001.0342;27346 P001.0320;27473 P001.0359;27564 P001.0321;27787 P001.0343;27878 P001.0322;28542 P001.0354;28608 P001.0323;29213 P001.0344;29291 P001.0324;27617 R003.1112;27652 P001.0325;28662 P001.0345;28728 P001.0326;27942 R003.1110;27984 P001.0327;29356 P001.0346;29434 P001.0328;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-165497) 16777216, degreeTerms% "02635 1;02640 -1;05545 -1;07653 -1;07787 -1;10536 -1;09618 -1;10626 -1;12880 -1;13728 -1;09910 -1;13110 -1;11175 -1;13938 -1;13462 -1;13969 -1;14832 -1;15074 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02640 P000.0000;05545 P000.0025;07653 P000.0026;07787 P000.0027;10536 P000.0028;09618 P000.0002;10626 P000.0004;12880 P000.0006;13728 P000.0008;09910 P000.0018;13110 P000.0020;11175 P000.0022;13938 P000.0024;13462 P000.0010;13969 P000.0012;14832 P000.0014;15074 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1950445) 67108864, degreeTerms% "02635 1;02639 -1;05649 -1;07653 -1;09711 -1;10536 -1;07825 -1;10626 -1;12964 -1;13728 -1;10033 -1;13110 -1;13572 -1;13938 -1;11199 -1;13969 -1;14860 -1;15074 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02639 P000.0000;05649 P000.0029;07653 P000.0026;09711 P000.0030;10536 P000.0028;07825 P000.0003;10626 P000.0004;12964 P000.0007;13728 P000.0008;10033 P000.0019;13110 P000.0020;13572 P000.0023;13938 P000.0024;11199 P000.0011;13969 P000.0012;14860 P000.0015;15074 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4799231) 67108864, degreeTerms% "02635 1;02638 -1;06387 -1;07787 -1;09711 -1;10536 -1;12547 -1;12880 -1;12964 -1;13728 -1;10404 -1;11175 -1;13572 -1;13938 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02638 P000.0000;06387 P000.0032;07787 P000.0027;09711 P000.0030;10536 P000.0028;12547 P000.0043;12880 P000.0006;12964 P000.0007;13728 P000.0008;10404 P000.0021;11175 P000.0022;13572 P000.0023;13938 P000.0024;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1390081) 33554432, degreeTerms% "02635 1;02637 -1;06211 -1;09618 -1;07825 -1;10626 -1;12547 -1;12880 -1;12964 -1;13728 -1;10278 -1;13462 -1;11199 -1;13969 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02637 P000.0000;06211 P000.0001;09618 P000.0002;07825 P000.0003;10626 P000.0004;12547 P000.0043;12880 P000.0006;12964 P000.0007;13728 P000.0008;10278 P000.0009;13462 P000.0010;11199 P000.0011;13969 P000.0012;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3000931) 67108864, degreeTerms% "02635 1;02636 -1;08318 -1;09910 -1;10033 -1;13110 -1;10404 -1;11175 -1;13572 -1;13938 -1;10278 -1;13462 -1;11199 -1;13969 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02636 P000.0000;08318 P000.0017;09910 P000.0018;10033 P000.0019;13110 P000.0020;10404 P000.0021;11175 P000.0022;13572 P000.0023;13938 P000.0024;10278 P000.0009;13462 P000.0010;11199 P000.0011;13969 P000.0012;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (570301) 33554432, degreeTerms% "05539 1;05545 -1;16354 -1;17142 -1;17179 -1;18755 -1;18252 -1;19153 -1;22365 -1;23031 -1;18315 -1;22413 -1;19275 -1;23094 -1;25695 -1;26237 -1;26346 -1;27141 -1;24578 -1;24950 -1;25004 -1;27347 -1;27574 -1;27889 -1;28609 -1;29292 -1;27662 -1;28739 -1;27995 -1;29446 -1;29775 -1;29961 -1;30051 -1;30215 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05545 P000.0025;16354 P000.0301;17142 P000.0302;17179 P000.0303;18755 P000.0304;18252 P000.0305;19153 P000.0306;22365 P000.0307;23031 P000.0308;18315 P000.0309;22413 P000.0310;19275 P000.0311;23094 P000.0312;25695 P001.0364;26237 P000.0314;26346 P000.0315;27141 P000.0316;24578 P000.0317;24950 P000.0318;25004 P000.0319;27347 P001.0320;27574 P001.0321;27889 P001.0322;28609 P001.0323;29292 P001.0324;27662 P001.0325;28739 P001.0326;27995 P001.0327;29446 P001.0328;29775 P001.0329;29961 P001.0330;30051 P001.0331;30215 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2204027) 67108864, degreeTerms% "05539 1;05544 -1;16917 -1;17142 -1;18642 -1;18755 -1;18993 -1;19153 -1;22924 -1;23031 -1;22243 -1;22413 -1;22974 -1;23094 -1;26116 -1;26237 -1;27063 -1;27141 -1;24873 -1;24950 -1;27309 -1;27347 -1;27788 -1;27889 -1;29214 -1;29292 -1;28673 -1;28739 -1;29368 -1;29446 -1;29915 -1;29961 -1;30124 -1;30215 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05544 P000.0025;16917 P001.0365;17142 P000.0302;18642 P001.0334;18755 P000.0304;18993 P001.0335;19153 P000.0306;22924 P001.0336;23031 P000.0308;22243 P001.0337;22413 P000.0310;22974 P001.0338;23094 P000.0312;26116 P001.0339;26237 P000.0314;27063 P001.0340;27141 P000.0316;24873 R003.1113;24950 P000.0318;27309 R003.1114;27347 P001.0320;27788 R003.1108;27889 P001.0322;29214 P001.0344;29292 P001.0324;28673 P001.0345;28739 P001.0326;29368 P001.0346;29446 P001.0328;29915 P001.0347;29961 P001.0330;30124 P001.0348;30215 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (582407) 33554432, degreeTerms% "05539 1;05543 -1;16948 -1;17179 -1;18642 -1;18755 -1;22190 -1;22365 -1;22924 -1;23031 -1;19115 -1;19275 -1;22974 -1;23094 -1;26292 -1;26346 -1;27063 -1;27141 -1;24910 -1;25004 -1;27309 -1;27347 -1;28543 -1;28609 -1;29214 -1;29292 -1;27944 -1;27995 -1;29368 -1;29446 -1;30008 -1;30051 -1;30124 -1;30215 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05543 P000.0025;16948 P001.0349;17179 P000.0303;18642 P001.0334;18755 P000.0304;22190 P001.0350;22365 P000.0307;22924 P001.0336;23031 P000.0308;19115 P001.0351;19275 P000.0311;22974 P001.0338;23094 P000.0312;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;24910 P001.0353;25004 P000.0319;27309 R003.1114;27347 P001.0320;28543 P001.0354;28609 P001.0323;29214 P001.0344;29292 P001.0324;27944 R003.1110;27995 P001.0327;29368 P001.0346;29446 P001.0328;30008 P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-358969) 16777216, degreeTerms% "05539 1;05542 -1;18019 -1;18252 -1;18993 -1;19153 -1;22190 -1;22365 -1;22924 -1;23031 -1;25641 -1;25695 -1;26116 -1;26237 -1;26292 -1;26346 -1;27063 -1;27141 -1;27474 -1;27574 -1;27788 -1;27889 -1;28543 -1;28609 -1;29214 -1;29292 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30051 -1;30124 -1;30215 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05542 P000.0025;18019 P001.0357;18252 P000.0305;18993 P001.0335;19153 P000.0306;22190 P001.0350;22365 P000.0307;22924 P001.0336;23031 P000.0308;25641 R003.1111;25695 P001.0364;26116 P001.0339;26237 P000.0314;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;27474 P001.0359;27574 P001.0321;27788 R003.1108;27889 P001.0322;28543 P001.0354;28609 P001.0323;29214 P001.0344;29292 P001.0324;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-499093) 16777216, degreeTerms% "05539 1;05541 -1;18098 -1;18315 -1;22243 -1;22413 -1;19115 -1;19275 -1;22974 -1;23094 -1;25641 -1;25695 -1;26116 -1;26237 -1;26292 -1;26346 -1;27063 -1;27141 -1;27619 -1;27662 -1;28673 -1;28739 -1;27944 -1;27995 -1;29368 -1;29446 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30051 -1;30124 -1;30215 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05541 P000.0025;18098 P001.0361;18315 P000.0309;22243 P001.0337;22413 P000.0310;19115 P001.0351;19275 P000.0311;22974 P001.0338;23094 P000.0312;25641 R003.1111;25695 P001.0364;26116 P001.0339;26237 P000.0314;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;27619 R003.1112;27662 P001.0325;28673 P001.0345;28739 P001.0326;27944 R003.1110;27995 P001.0327;29368 P001.0346;29446 P001.0328;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157827) 67108864, degreeTerms% "05539 1;05540 -1;24495 -1;24578 -1;24873 -1;24950 -1;24910 -1;25004 -1;27309 -1;27347 -1;27474 -1;27574 -1;27788 -1;27889 -1;28543 -1;28609 -1;29214 -1;29292 -1;27619 -1;27662 -1;28673 -1;28739 -1;27944 -1;27995 -1;29368 -1;29446 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30051 -1;30124 -1;30215 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05540 P000.0025;24495 P001.0363;24578 P000.0317;24873 R003.1113;24950 P000.0318;24910 P001.0353;25004 P000.0319;27309 R003.1114;27347 P001.0320;27474 P001.0359;27574 P001.0321;27788 R003.1108;27889 P001.0322;28543 P001.0354;28609 P001.0323;29214 P001.0344;29292 P001.0324;27619 R003.1112;27662 P001.0325;28673 P001.0345;28739 P001.0326;27944 R003.1110;27995 P001.0327;29368 P001.0346;29446 P001.0328;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-17987) 16777216, degreeTerms% "02656 1;02661 -1;05552 -1;07660 -1;07761 -1;10543 -1;09630 -1;10640 -1;12893 -1;13735 -1;09819 -1;13074 -1;11094 -1;13906 -1;13502 -1;13996 -1;14793 -1;15081 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02661 P000.0000;05552 P000.0025;07660 P000.0026;07761 P000.0027;10543 P000.0028;09630 P000.0002;10640 P000.0004;12893 P000.0006;13735 P000.0008;09819 P000.0018;13074 P000.0020;11094 P000.0022;13906 P000.0024;13502 P000.0010;13996 P000.0012;14793 P000.0014;15081 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (910923) 33554432, degreeTerms% "02656 1;02660 -1;05656 -1;07660 -1;09718 -1;10543 -1;07838 -1;10640 -1;12970 -1;13735 -1;09998 -1;13074 -1;13532 -1;13906 -1;11219 -1;13996 -1;14866 -1;15081 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02660 P000.0000;05656 P000.0029;07660 P000.0026;09718 P000.0030;10543 P000.0028;07838 P000.0003;10640 P000.0004;12970 P000.0007;13735 P000.0008;09998 P000.0019;13074 P000.0020;13532 P000.0023;13906 P000.0024;11219 P000.0011;13996 P000.0012;14866 P000.0031;15081 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1050359) 16777216, degreeTerms% "02656 1;02659 -1;06373 -1;07761 -1;09718 -1;10543 -1;12555 -1;12893 -1;12970 -1;13735 -1;10371 -1;11094 -1;13532 -1;13906 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02659 P000.0000;06373 P000.0032;07761 P000.0027;09718 P000.0030;10543 P000.0028;12555 P000.0005;12893 P000.0006;12970 P000.0007;13735 P000.0008;10371 P000.0021;11094 P000.0022;13532 P000.0023;13906 P000.0024;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1155707) 33554432, degreeTerms% "02656 1;02658 -1;06253 -1;09630 -1;07838 -1;10640 -1;12555 -1;12893 -1;12970 -1;13735 -1;10296 -1;13502 -1;11219 -1;13996 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02658 P000.0000;06253 P000.0001;09630 P000.0002;07838 P000.0003;10640 P000.0004;12555 P000.0005;12893 P000.0006;12970 P000.0007;13735 P000.0008;10296 P000.0034;13502 P000.0010;11219 P000.0011;13996 P000.0012;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1990949) 67108864, degreeTerms% "02656 1;02657 -1;08258 -1;09819 -1;09998 -1;13074 -1;10371 -1;11094 -1;13532 -1;13906 -1;10296 -1;13502 -1;11219 -1;13996 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02657 P000.0000;08258 P000.0017;09819 P000.0018;09998 P000.0019;13074 P000.0020;10371 P000.0021;11094 P000.0022;13532 P000.0023;13906 P000.0024;10296 P000.0034;13502 P000.0010;11219 P000.0011;13996 P000.0012;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1341581) 33554432, degreeTerms% "05546 1;05552 -1;16355 -1;17143 -1;17174 -1;18756 -1;18254 -1;19155 -1;22367 -1;23032 -1;18300 -1;22406 -1;19261 -1;23088 -1;25697 -1;26238 -1;26338 -1;27142 -1;24579 -1;24952 -1;24998 -1;27348 -1;27576 -1;27891 -1;28610 -1;29293 -1;27655 -1;28731 -1;27987 -1;29437 -1;29776 -1;29962 -1;30043 -1;30216 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05552 P000.0025;16355 P000.0301;17143 P000.0302;17174 P000.0303;18756 P000.0304;18254 P000.0305;19155 P000.0306;22367 P000.0307;23032 P000.0308;18300 P000.0309;22406 P000.0310;19261 P000.0311;23088 P000.0312;25697 P001.0364;26238 P000.0314;26338 P000.0315;27142 P000.0316;24579 P000.0317;24952 P000.0318;24998 R003.1116;27348 R003.1117;27576 P001.0321;27891 P001.0322;28610 P001.0323;29293 P001.0324;27655 P001.0325;28731 P001.0326;27987 P001.0327;29437 P001.0328;29776 P001.0329;29962 P001.0330;30043 P001.0331;30216 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2000881) 67108864, degreeTerms% "05546 1;05551 -1;16918 -1;17143 -1;18643 -1;18756 -1;18994 -1;19155 -1;22925 -1;23032 -1;22236 -1;22406 -1;22966 -1;23088 -1;26117 -1;26238 -1;27064 -1;27142 -1;24875 -1;24952 -1;27311 -1;27348 -1;27790 -1;27891 -1;29215 -1;29293 -1;28665 -1;28731 -1;29359 -1;29437 -1;29916 -1;29962 -1;30125 -1;30216 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05551 P000.0025;16918 P001.0365;17143 P000.0302;18643 P001.0334;18756 P000.0304;18994 P001.0335;19155 P000.0306;22925 P001.0336;23032 P000.0308;22236 P001.0337;22406 P000.0310;22966 P001.0338;23088 P000.0312;26117 P001.0339;26238 P000.0314;27064 P001.0340;27142 P000.0316;24875 R003.1113;24952 P000.0318;27311 R003.1114;27348 R003.1117;27790 R003.1108;27891 P001.0322;29215 P001.0344;29293 P001.0324;28665 P001.0345;28731 P001.0326;29359 P001.0346;29437 P001.0328;29916 P001.0347;29962 P001.0330;30125 P001.0348;30216 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (939911) 67108864, degreeTerms% "05546 1;05550 -1;16942 -1;17174 -1;18643 -1;18756 -1;22191 -1;22367 -1;22925 -1;23032 -1;19100 -1;19261 -1;22966 -1;23088 -1;26284 -1;26338 -1;27064 -1;27142 -1;24904 -1;24998 -1;27311 -1;27348 -1;28544 -1;28610 -1;29215 -1;29293 -1;27937 -1;27987 -1;29359 -1;29437 -1;30000 -1;30043 -1;30125 -1;30216 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05550 P000.0025;16942 P001.0349;17174 P000.0303;18643 P001.0334;18756 P000.0304;22191 P001.0350;22367 P000.0307;22925 P001.0336;23032 P000.0308;19100 P001.0351;19261 P000.0311;22966 P001.0338;23088 P000.0312;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;24904 P001.0353;24998 R003.1116;27311 R003.1114;27348 R003.1117;28544 P001.0354;28610 P001.0323;29215 P001.0344;29293 P001.0324;27937 P001.0355;27987 P001.0327;29359 P001.0346;29437 P001.0328;30000 P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1680221) 67108864, degreeTerms% "05546 1;05549 -1;18021 -1;18254 -1;18994 -1;19155 -1;22191 -1;22367 -1;22925 -1;23032 -1;25642 -1;25697 -1;26117 -1;26238 -1;26284 -1;26338 -1;27064 -1;27142 -1;27476 -1;27576 -1;27790 -1;27891 -1;28544 -1;28610 -1;29215 -1;29293 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;30043 -1;30125 -1;30216 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05549 P000.0025;18021 P001.0357;18254 P000.0305;18994 P001.0335;19155 P000.0306;22191 P001.0350;22367 P000.0307;22925 P001.0336;23032 P000.0308;25642 P001.0358;25697 P001.0364;26117 P001.0339;26238 P000.0314;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;27476 P001.0359;27576 P001.0321;27790 R003.1108;27891 P001.0322;28544 P001.0354;28610 P001.0323;29215 P001.0344;29293 P001.0324;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2326971) 67108864, degreeTerms% "05546 1;05548 -1;18085 -1;18300 -1;22236 -1;22406 -1;19100 -1;19261 -1;22966 -1;23088 -1;25642 -1;25697 -1;26117 -1;26238 -1;26284 -1;26338 -1;27064 -1;27142 -1;27613 -1;27655 -1;28665 -1;28731 -1;27937 -1;27987 -1;29359 -1;29437 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;30043 -1;30125 -1;30216 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05548 P000.0025;18085 P001.0361;18300 P000.0309;22236 P001.0337;22406 P000.0310;19100 P001.0351;19261 P000.0311;22966 P001.0338;23088 P000.0312;25642 P001.0358;25697 P001.0364;26117 P001.0339;26238 P000.0314;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;27613 P001.0362;27655 P001.0325;28665 P001.0345;28731 P001.0326;27937 P001.0355;27987 P001.0327;29359 P001.0346;29437 P001.0328;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1090799) 33554432, degreeTerms% "05546 1;05547 -1;24496 -1;24579 -1;24875 -1;24952 -1;24904 -1;24998 -1;27311 -1;27348 -1;27476 -1;27576 -1;27790 -1;27891 -1;28544 -1;28610 -1;29215 -1;29293 -1;27613 -1;27655 -1;28665 -1;28731 -1;27937 -1;27987 -1;29359 -1;29437 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;30043 -1;30125 -1;30216 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05547 P000.0025;24496 P001.0363;24579 P000.0317;24875 R003.1113;24952 P000.0318;24904 P001.0353;24998 R003.1116;27311 R003.1114;27348 R003.1117;27476 P001.0359;27576 P001.0321;27790 R003.1108;27891 P001.0322;28544 P001.0354;28610 P001.0323;29215 P001.0344;29293 P001.0324;27613 P001.0362;27655 P001.0325;28665 P001.0345;28731 P001.0326;27937 P001.0355;27987 P001.0327;29359 P001.0346;29437 P001.0328;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05872
end
