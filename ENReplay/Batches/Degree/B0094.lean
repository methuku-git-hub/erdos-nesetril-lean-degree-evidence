module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P012
public import ENReplay.Keys.P017
public import ENReplay.Keys.P028
public import ENReplay.Keys.P034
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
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
public import EN.Certificate.ReplayIndexedTargets

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-898663) 67108864, degreeTerms% "02651 1;02652 -1;08256 -1;10001 -1;09816 -1;13072 -1;10297 -1;11222 -1;13503 -1;13998 -1;10369 -1;13530 -1;11091 -1;13904 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02652 P000.0000;08256 P000.0017;09816 P000.0018;10001 P000.0019;13072 P000.0020;10369 P000.0021;11091 P000.0299;13530 P000.0023;13904 P000.0300;10297 P000.0034;13503 P000.0010;11222 P000.0011;13998 P000.0012;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (110685) 8388608, degreeTerms% "05651 1;05657 -1;16371 -1;17160 -1;17192 -1;18778 -1;18272 -1;19189 -1;22386 -1;23062 -1;18335 -1;22426 -1;19287 -1;23109 -1;25718 -1;26268 -1;26378 -1;27191 -1;24590 -1;24977 -1;25011 -1;27366 -1;27596 -1;27920 -1;28649 -1;29342 -1;27686 -1;28771 -1;28027 -1;29487 -1;29815 -1;29983 -1;30064 -1;30231 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05657 P000.0025;16371 P000.0301;17160 P000.0302;17192 P000.0303;18778 P000.0304;18272 R003.1107;19189 P000.0306;22386 P000.0307;23062 P000.0308;18335 P000.0309;22426 P000.0310;19287 P000.0311;23109 P000.0312;25718 P000.0313;26268 P000.0314;26378 P000.0315;27191 P000.0316;24590 P000.0317;24977 P000.0318;25011 P000.0319;27366 P001.0320;27596 P001.0321;27920 P001.0322;28649 P001.0323;29342 P001.0324;27686 P001.0325;28771 P001.0326;28027 P001.0327;29487 P001.0328;29815 P001.0329;29983 P001.0330;30064 R003.1118;30231 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-89641) 67108864, degreeTerms% "05651 1;05656 -1;16918 -1;17160 -1;18665 -1;18778 -1;19010 -1;19189 -1;22944 -1;23062 -1;22258 -1;22426 -1;22993 -1;23109 -1;26147 -1;26268 -1;27113 -1;27191 -1;24875 -1;24977 -1;27325 -1;27366 -1;27798 -1;27920 -1;29264 -1;29342 -1;28705 -1;28771 -1;29409 -1;29487 -1;29937 -1;29983 -1;30140 -1;30231 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05656 P000.0025;16918 P001.0333;17160 P000.0302;18665 P001.0334;18778 P000.0304;19010 P001.0335;19189 P000.0306;22944 P001.0336;23062 P000.0308;22258 P001.0337;22426 P000.0310;22993 P001.0338;23109 P000.0312;26147 P001.0339;26268 P000.0314;27113 P001.0340;27191 P000.0316;24875 R003.1115;24977 P000.0318;27325 P001.0342;27366 P001.0320;27798 P001.0343;27920 P001.0322;29264 P001.0344;29342 P001.0324;28705 P001.0345;28771 P001.0326;29409 P001.0346;29487 P001.0328;29937 P001.0347;29983 P001.0330;30140 P001.0348;30231 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (195131) 4194304, degreeTerms% "05651 1;05655 -1;16962 -1;17192 -1;18665 -1;18778 -1;22212 -1;22386 -1;22944 -1;23062 -1;19131 -1;19287 -1;22993 -1;23109 -1;26311 -1;26378 -1;27113 -1;27191 -1;24919 -1;25011 -1;27325 -1;27366 -1;28583 -1;28649 -1;29264 -1;29342 -1;27960 -1;28027 -1;29409 -1;29487 -1;30021 -1;30064 -1;30140 -1;30231 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05655 P000.0025;16962 P001.0349;17192 P000.0303;18665 P001.0334;18778 P000.0304;22212 P001.0350;22386 P000.0307;22944 P001.0336;23062 P000.0308;19131 P001.0351;19287 P000.0311;22993 P001.0338;23109 P000.0312;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;24919 P001.0353;25011 P000.0319;27325 P001.0342;27366 P001.0320;28583 P001.0354;28649 P001.0323;29264 P001.0344;29342 P001.0324;27960 P001.0355;28027 P001.0327;29409 P001.0346;29487 P001.0328;30021 R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2349643) 67108864, degreeTerms% "05651 1;05654 -1;18053 -1;18272 -1;19010 -1;19189 -1;22212 -1;22386 -1;22944 -1;23062 -1;25665 -1;25718 -1;26147 -1;26268 -1;26311 -1;26378 -1;27113 -1;27191 -1;27496 -1;27596 -1;27798 -1;27920 -1;28583 -1;28649 -1;29264 -1;29342 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30064 -1;30140 -1;30231 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05654 P000.0025;18053 P001.0357;18272 R003.1107;19010 P001.0335;19189 P000.0306;22212 P001.0350;22386 P000.0307;22944 P001.0336;23062 P000.0308;25665 R003.1111;25718 P000.0313;26147 P001.0339;26268 P000.0314;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;27496 P001.0359;27596 P001.0321;27798 P001.0343;27920 P001.0322;28583 P001.0354;28649 P001.0323;29264 P001.0344;29342 P001.0324;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-816521) 67108864, degreeTerms% "05651 1;05653 -1;18111 -1;18335 -1;22258 -1;22426 -1;19131 -1;19287 -1;22993 -1;23109 -1;25665 -1;25718 -1;26147 -1;26268 -1;26311 -1;26378 -1;27113 -1;27191 -1;27630 -1;27686 -1;28705 -1;28771 -1;27960 -1;28027 -1;29409 -1;29487 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30064 -1;30140 -1;30231 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05653 P000.0025;18111 P001.0361;18335 P000.0309;22258 P001.0337;22426 P000.0310;19131 P001.0351;19287 P000.0311;22993 P001.0338;23109 P000.0312;25665 R003.1111;25718 P000.0313;26147 P001.0339;26268 P000.0314;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;27630 P001.0362;27686 P001.0325;28705 P001.0345;28771 P001.0326;27960 P001.0355;28027 P001.0327;29409 P001.0346;29487 P001.0328;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1014799) 33554432, degreeTerms% "05651 1;05652 -1;24507 -1;24590 -1;24875 -1;24977 -1;24919 -1;25011 -1;27325 -1;27366 -1;27496 -1;27596 -1;27798 -1;27920 -1;28583 -1;28649 -1;29264 -1;29342 -1;27630 -1;27686 -1;28705 -1;28771 -1;27960 -1;28027 -1;29409 -1;29487 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30064 -1;30140 -1;30231 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05652 P000.0025;24507 P001.0363;24590 P000.0317;24875 R003.1115;24977 P000.0318;24919 P001.0353;25011 P000.0319;27325 P001.0342;27366 P001.0320;27496 P001.0359;27596 P001.0321;27798 P001.0343;27920 P001.0322;28583 P001.0354;28649 P001.0323;29264 P001.0344;29342 P001.0324;27630 P001.0362;27686 P001.0325;28705 P001.0345;28771 P001.0326;27960 P001.0355;28027 P001.0327;29409 P001.0346;29487 P001.0328;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3146231) 67108864, degreeTerms% "02706 1;02710 -1;05664 -1;07676 -1;07834 -1;10655 -1;09724 -1;10577 -1;12978 -1;13767 -1;10043 -1;13118 -1;11215 -1;13984 -1;13576 -1;13949 -1;14868 -1;15099 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02710 P000.0000;05664 P000.0029;07676 P000.0026;09724 P000.0030;10577 P000.0028;07834 P000.0003;10655 P000.0004;12978 P000.0007;13767 P000.0008;10043 P000.0019;13118 P000.0020;13576 P000.0023;13949 P000.0300;11215 P000.0011;13984 P000.0012;14868 P000.0015;15099 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-492215) 16777216, degreeTerms% "02706 1;02715 -1;05579 -1;07676 -1;09642 -1;10655 -1;07805 -1;10577 -1;12913 -1;13767 -1;09942 -1;13118 -1;13477 -1;13984 -1;11185 -1;13949 -1;14847 -1;15099 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02715 P000.0000;05579 P000.0025;07676 P000.0026;07805 P000.0027;10577 P000.0028;09642 P000.0002;10655 P000.0004;12913 P000.0006;13767 P000.0008;09942 P000.0018;13118 P000.0020;11185 P000.0299;13949 P000.0300;13477 P000.0010;13984 P000.0012;14847 P000.0014;15099 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-853651) 67108864, degreeTerms% "02706 1;02708 -1;06219 -1;07834 -1;09642 -1;10655 -1;12525 -1;12978 -1;12913 -1;13767 -1;10285 -1;11215 -1;13477 -1;13984 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02708 P000.0000;06219 P000.0001;09642 P000.0002;07834 P000.0003;10655 P000.0004;12525 P000.0043;12913 P000.0006;12978 P000.0007;13767 P000.0008;10285 P000.0034;13477 P000.0010;11215 P000.0011;13984 P000.0012;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2853721) 33554432, degreeTerms% "02706 1;02709 -1;06288 -1;09724 -1;07805 -1;10577 -1;12525 -1;12978 -1;12913 -1;13767 -1;10350 -1;13576 -1;11185 -1;13949 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02709 P000.0000;06288 P000.0032;07805 P000.0027;09724 P000.0030;10577 P000.0028;12525 P000.0043;12913 P000.0006;12978 P000.0007;13767 P000.0008;10350 P000.0040;11185 P000.0299;13576 P000.0023;13949 P000.0300;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5562693) 67108864, degreeTerms% "02706 1;02707 -1;08328 -1;10043 -1;09942 -1;13118 -1;10285 -1;11215 -1;13477 -1;13984 -1;10350 -1;13576 -1;11185 -1;13949 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02707 P000.0000;08328 P000.0017;09942 P000.0018;10043 P000.0019;13118 P000.0020;10350 P000.0040;11185 P000.0299;13576 P000.0023;13949 P000.0300;10285 P000.0034;13477 P000.0010;11215 P000.0011;13984 P000.0012;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1759045) 33554432, degreeTerms% "05658 1;05664 -1;16372 -1;17161 -1;17191 -1;18780 -1;18273 -1;19191 -1;22387 -1;23065 -1;18341 -1;22425 -1;19286 -1;23107 -1;25723 -1;26271 -1;26377 -1;27192 -1;24591 -1;24979 -1;25010 -1;27369 -1;27599 -1;27923 -1;28650 -1;29343 -1;27685 -1;28770 -1;28026 -1;29486 -1;29816 -1;29984 -1;30064 -1;30232 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05664 P000.0025;16372 P000.0301;17161 P000.0302;17191 P000.0303;18780 P000.0304;18273 R003.1107;19191 P000.0306;22387 P000.0307;23065 P000.0308;18341 P000.0309;22425 P000.0310;19286 P000.0311;23107 P000.0312;25723 P000.0313;26271 P000.0314;26377 P000.0315;27192 P000.0316;24591 P000.0317;24979 P000.0318;25010 P000.0319;27369 P001.0320;27599 P001.0321;27923 P001.0322;28650 P001.0323;29343 P001.0324;27685 P001.0325;28770 P001.0326;28026 P001.0327;29486 P001.0328;29816 P001.0329;29984 P001.0330;30064 P001.0331;30232 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (835847) 33554432, degreeTerms% "05658 1;05663 -1;16923 -1;17161 -1;18667 -1;18780 -1;19011 -1;19191 -1;22946 -1;23065 -1;22257 -1;22425 -1;22991 -1;23107 -1;26150 -1;26271 -1;27114 -1;27192 -1;24880 -1;24979 -1;27327 -1;27369 -1;27802 -1;27923 -1;29265 -1;29343 -1;28704 -1;28770 -1;29408 -1;29486 -1;29938 -1;29984 -1;30141 -1;30232 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05663 P000.0025;16923 P001.0333;17161 P000.0302;18667 P001.0334;18780 P000.0304;19011 P001.0335;19191 P000.0306;22946 P001.0336;23065 P000.0308;22257 P001.0337;22425 P000.0310;22991 P001.0338;23107 P000.0312;26150 P001.0339;26271 P000.0314;27114 P001.0340;27192 P000.0316;24880 R003.1115;24979 P000.0318;27327 P001.0342;27369 P001.0320;27802 P001.0343;27923 P001.0322;29265 P001.0344;29343 P001.0324;28704 P001.0345;28770 P001.0326;29408 P001.0346;29486 P001.0328;29938 P001.0347;29984 P001.0330;30141 P001.0348;30232 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (5860799) 67108864, degreeTerms% "05658 1;05662 -1;16960 -1;17191 -1;18667 -1;18780 -1;22213 -1;22387 -1;22946 -1;23065 -1;19130 -1;19286 -1;22991 -1;23107 -1;26308 -1;26377 -1;27114 -1;27192 -1;24918 -1;25010 -1;27327 -1;27369 -1;28584 -1;28650 -1;29265 -1;29343 -1;27957 -1;28026 -1;29408 -1;29486 -1;30021 -1;30064 -1;30141 -1;30232 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05662 P000.0025;16960 P001.0349;17191 P000.0303;18667 P001.0334;18780 P000.0304;22213 P001.0350;22387 P000.0307;22946 P001.0336;23065 P000.0308;19130 P001.0351;19286 P000.0311;22991 P001.0338;23107 P000.0312;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;24918 P001.0353;25010 P000.0319;27327 P001.0342;27369 P001.0320;28584 P001.0354;28650 P001.0323;29265 P001.0344;29343 P001.0324;27957 P001.0355;28026 P001.0327;29408 P001.0346;29486 P001.0328;30021 P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1883609) 16777216, degreeTerms% "05658 1;05661 -1;18047 -1;18273 -1;19011 -1;19191 -1;22213 -1;22387 -1;22946 -1;23065 -1;25663 -1;25723 -1;26150 -1;26271 -1;26308 -1;26377 -1;27114 -1;27192 -1;27499 -1;27599 -1;27802 -1;27923 -1;28584 -1;28650 -1;29265 -1;29343 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;30064 -1;30141 -1;30232 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05661 P000.0025;18047 P001.0357;18273 R003.1107;19011 P001.0335;19191 P000.0306;22213 P001.0350;22387 P000.0307;22946 P001.0336;23065 P000.0308;25663 P001.0358;25723 P000.0313;26150 P001.0339;26271 P000.0314;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;27499 P001.0359;27599 P001.0321;27802 P001.0343;27923 P001.0322;28584 P001.0354;28650 P001.0323;29265 P001.0344;29343 P001.0324;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4970377) 67108864, degreeTerms% "05658 1;05660 -1;18117 -1;18341 -1;22257 -1;22425 -1;19130 -1;19286 -1;22991 -1;23107 -1;25663 -1;25723 -1;26150 -1;26271 -1;26308 -1;26377 -1;27114 -1;27192 -1;27627 -1;27685 -1;28704 -1;28770 -1;27957 -1;28026 -1;29408 -1;29486 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;30064 -1;30141 -1;30232 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05660 P000.0025;18117 P001.0361;18341 P000.0309;22257 P001.0337;22425 P000.0310;19130 P001.0351;19286 P000.0311;22991 P001.0338;23107 P000.0312;25663 P001.0358;25723 P000.0313;26150 P001.0339;26271 P000.0314;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;27627 P001.0362;27685 P001.0325;28704 P001.0345;28770 P001.0326;27957 P001.0355;28026 P001.0327;29408 P001.0346;29486 P001.0328;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2494775) 67108864, degreeTerms% "05658 1;05659 -1;24508 -1;24591 -1;24880 -1;24979 -1;24918 -1;25010 -1;27327 -1;27369 -1;27499 -1;27599 -1;27802 -1;27923 -1;28584 -1;28650 -1;29265 -1;29343 -1;27627 -1;27685 -1;28704 -1;28770 -1;27957 -1;28026 -1;29408 -1;29486 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;30064 -1;30141 -1;30232 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05659 P000.0025;24508 P001.0363;24591 P000.0317;24880 R003.1115;24979 P000.0318;24918 P001.0353;25010 P000.0319;27327 P001.0342;27369 P001.0320;27499 P001.0359;27599 P001.0321;27802 P001.0343;27923 P001.0322;28584 P001.0354;28650 P001.0323;29265 P001.0344;29343 P001.0324;27627 P001.0362;27685 P001.0325;28704 P001.0345;28770 P001.0326;27957 P001.0355;28026 P001.0327;29408 P001.0346;29486 P001.0328;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-74395) 16777216, degreeTerms% "02727 1;02731 -1;05671 -1;07683 -1;07866 -1;10690 -1;09738 -1;10584 -1;12990 -1;13774 -1;09987 -1;13059 -1;11249 -1;14044 -1;13523 -1;13898 -1;14874 -1;15106 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02731 P000.0000;05671 P000.0029;07683 P000.0026;09738 P000.0030;10584 P000.0028;07866 P000.0003;10690 P000.0004;12990 P000.0007;13774 P000.0008;09987 P000.0019;13059 P000.0020;13523 P000.0023;13898 P000.0300;11249 P000.0011;14044 P000.0012;14874 P000.0031;15106 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (177963) 33554432, degreeTerms% "02727 1;02736 -1;05586 -1;07683 -1;09670 -1;10690 -1;07752 -1;10584 -1;12933 -1;13774 -1;09802 -1;13059 -1;13604 -1;14044 -1;11078 -1;13898 -1;14783 -1;15106 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02736 P000.0000;05586 P000.0025;07683 P000.0026;07752 P000.0027;10584 P000.0028;09670 P000.0002;10690 P000.0004;12933 P000.0006;13774 P000.0008;09802 P000.0018;13059 P000.0020;11078 P000.0299;13898 P000.0300;13604 P000.0010;14044 P000.0012;14783 P000.0014;15106 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-149335) 16777216, degreeTerms% "02727 1;02729 -1;06401 -1;07866 -1;09670 -1;10690 -1;12571 -1;12990 -1;12933 -1;13774 -1;10377 -1;11249 -1;13604 -1;14044 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02729 P000.0000;06401 P000.0001;09670 P000.0002;07866 P000.0003;10690 P000.0004;12571 P000.0005;12933 P000.0006;12990 P000.0007;13774 P000.0008;10377 P000.0034;13604 P000.0010;11249 P000.0011;14044 P000.0012;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-266073) 33554432, degreeTerms% "02727 1;02730 -1;06365 -1;09738 -1;07752 -1;10584 -1;12571 -1;12990 -1;12933 -1;13774 -1;10356 -1;13523 -1;11078 -1;13898 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02730 P000.0000;06365 P000.0032;07752 P000.0027;09738 P000.0030;10584 P000.0028;12571 P000.0005;12933 P000.0006;12990 P000.0007;13774 P000.0008;10356 P000.0021;11078 P000.0299;13523 P000.0023;13898 P000.0300;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (374359) 33554432, degreeTerms% "02727 1;02728 -1;08230 -1;09987 -1;09802 -1;13059 -1;10377 -1;11249 -1;13604 -1;14044 -1;10356 -1;13523 -1;11078 -1;13898 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02728 P000.0000;08230 P000.0017;09802 P000.0018;09987 P000.0019;13059 P000.0020;10356 P000.0021;11078 P000.0299;13523 P000.0023;13898 P000.0300;10377 P000.0034;13604 P000.0010;11249 P000.0011;14044 P000.0012;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-174033) 16777216, degreeTerms% "05665 1;05671 -1;16373 -1;17162 -1;17196 -1;18785 -1;18275 -1;19192 -1;22389 -1;23066 -1;18333 -1;22431 -1;19291 -1;23116 -1;25717 -1;26272 -1;26381 -1;27193 -1;24593 -1;24980 -1;25015 -1;27370 -1;27600 -1;27924 -1;28651 -1;29344 -1;27689 -1;28774 -1;28030 -1;29490 -1;29817 -1;29985 -1;30065 -1;30233 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05671 P000.0025;16373 P000.0301;17162 P000.0302;17196 P000.0303;18785 P000.0304;18275 R003.1107;19192 P000.0306;22389 P000.0307;23066 P000.0308;18333 P000.0309;22431 P000.0310;19291 P000.0311;23116 P000.0312;25717 P000.0313;26272 P000.0314;26381 P000.0315;27193 P000.0316;24593 P000.0317;24980 P000.0318;25015 P000.0319;27370 P001.0320;27600 P001.0321;27924 P001.0322;28651 P001.0323;29344 P001.0324;27689 P001.0325;28774 P001.0326;28030 P001.0327;29490 P001.0328;29817 P001.0329;29985 P001.0330;30065 R003.1118;30233 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-155719) 33554432, degreeTerms% "05665 1;05670 -1;16924 -1;17162 -1;18672 -1;18785 -1;19013 -1;19192 -1;22948 -1;23066 -1;22265 -1;22431 -1;23007 -1;23116 -1;26151 -1;26272 -1;27115 -1;27193 -1;24881 -1;24980 -1;27329 -1;27370 -1;27804 -1;27924 -1;29266 -1;29344 -1;28708 -1;28774 -1;29412 -1;29490 -1;29939 -1;29985 -1;30142 -1;30233 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05670 P000.0025;16924 P001.0333;17162 P000.0302;18672 P001.0334;18785 P000.0304;19013 P001.0335;19192 P000.0306;22948 P001.0336;23066 P000.0308;22265 P001.0337;22431 P000.0310;23007 P001.0338;23116 P000.0312;26151 P001.0339;26272 P000.0314;27115 P001.0340;27193 P000.0316;24881 R003.1115;24980 P000.0318;27329 P001.0342;27370 P001.0320;27804 P001.0343;27924 P001.0322;29266 P001.0344;29344 P001.0324;28708 P001.0345;28774 P001.0326;29412 P001.0346;29490 P001.0328;29939 P001.0347;29985 P001.0330;30142 P001.0348;30233 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-736747) 67108864, degreeTerms% "05665 1;05669 -1;16968 -1;17196 -1;18672 -1;18785 -1;22216 -1;22389 -1;22948 -1;23066 -1;19140 -1;19291 -1;23007 -1;23116 -1;26315 -1;26381 -1;27115 -1;27193 -1;24928 -1;25015 -1;27329 -1;27370 -1;28585 -1;28651 -1;29266 -1;29344 -1;27964 -1;28030 -1;29412 -1;29490 -1;30022 -1;30065 -1;30142 -1;30233 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05669 P000.0025;16968 P001.0349;17196 P000.0303;18672 P001.0334;18785 P000.0304;22216 P001.0350;22389 P000.0307;22948 P001.0336;23066 P000.0308;19140 P001.0351;19291 P000.0311;23007 P001.0338;23116 P000.0312;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;24928 P001.0353;25015 P000.0319;27329 P001.0342;27370 P001.0320;28585 P001.0354;28651 P001.0323;29266 P001.0344;29344 P001.0324;27964 P001.0355;28030 P001.0327;29412 P001.0346;29490 P001.0328;30022 R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-607391) 33554432, degreeTerms% "05665 1;05668 -1;18054 -1;18275 -1;19013 -1;19192 -1;22216 -1;22389 -1;22948 -1;23066 -1;25664 -1;25717 -1;26151 -1;26272 -1;26315 -1;26381 -1;27115 -1;27193 -1;27500 -1;27600 -1;27804 -1;27924 -1;28585 -1;28651 -1;29266 -1;29344 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30065 -1;30142 -1;30233 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05668 P000.0025;18054 P001.0357;18275 R003.1107;19013 P001.0335;19192 P000.0306;22216 P001.0350;22389 P000.0307;22948 P001.0336;23066 P000.0308;25664 R003.1111;25717 P000.0313;26151 P001.0339;26272 P000.0314;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;27500 P001.0359;27600 P001.0321;27804 P001.0343;27924 P001.0322;28585 P001.0354;28651 P001.0323;29266 P001.0344;29344 P001.0324;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1289653) 67108864, degreeTerms% "05665 1;05667 -1;18109 -1;18333 -1;22265 -1;22431 -1;19140 -1;19291 -1;23007 -1;23116 -1;25664 -1;25717 -1;26151 -1;26272 -1;26315 -1;26381 -1;27115 -1;27193 -1;27634 -1;27689 -1;28708 -1;28774 -1;27964 -1;28030 -1;29412 -1;29490 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30065 -1;30142 -1;30233 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05667 P000.0025;18109 P001.0361;18333 P000.0309;22265 P001.0337;22431 P000.0310;19140 P001.0351;19291 P000.0311;23007 P001.0338;23116 P000.0312;25664 R003.1111;25717 P000.0313;26151 P001.0339;26272 P000.0314;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;27634 P001.0362;27689 P001.0325;28708 P001.0345;28774 P001.0326;27964 P001.0355;28030 P001.0327;29412 P001.0346;29490 P001.0328;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-163161) 67108864, degreeTerms% "05665 1;05666 -1;24510 -1;24593 -1;24881 -1;24980 -1;24928 -1;25015 -1;27329 -1;27370 -1;27500 -1;27600 -1;27804 -1;27924 -1;28585 -1;28651 -1;29266 -1;29344 -1;27634 -1;27689 -1;28708 -1;28774 -1;27964 -1;28030 -1;29412 -1;29490 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30065 -1;30142 -1;30233 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05666 P000.0025;24510 P001.0363;24593 P000.0317;24881 R003.1115;24980 P000.0318;24928 P001.0353;25015 P000.0319;27329 P001.0342;27370 P001.0320;27500 P001.0359;27600 P001.0321;27804 P001.0343;27924 P001.0322;28585 P001.0354;28651 P001.0323;29266 P001.0344;29344 P001.0324;27634 P001.0362;27689 P001.0325;28708 P001.0345;28774 P001.0326;27964 P001.0355;28030 P001.0327;29412 P001.0346;29490 P001.0328;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-538721) 33554432, degreeTerms% "02761 1;02765 -1;05678 -1;07705 -1;07860 -1;10704 -1;09731 -1;10619 -1;12997 -1;13800 -1;10008 -1;13086 -1;11242 -1;14024 -1;13542 -1;13917 -1;14879 -1;15118 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02765 P000.0000;05678 P000.0029;07705 P000.0026;09731 P000.0036;10619 P000.0028;07860 P000.0003;10704 P000.0004;12997 P000.0007;13800 P000.0008;10008 P000.0019;13086 P000.0020;13542 P000.0023;13917 P000.0300;11242 P000.0011;14024 P000.0012;14879 P000.0031;15118 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (866905) 33554432, degreeTerms% "02761 1;02770 -1;05614 -1;07705 -1;09682 -1;10704 -1;07772 -1;10619 -1;12952 -1;13800 -1;09851 -1;13086 -1;13583 -1;14024 -1;11104 -1;13917 -1;14815 -1;15118 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02770 P000.0000;05614 P000.0025;07705 P000.0026;07772 P000.0027;10619 P000.0028;09682 P000.0002;10704 P000.0004;12952 P000.0006;13800 P000.0008;09851 P000.0018;13086 P000.0020;11104 P000.0299;13917 P000.0300;13583 P000.0010;14024 P000.0012;14815 P000.0014;15118 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-861957) 16777216, degreeTerms% "02761 1;02763 -1;06296 -1;07860 -1;09682 -1;10704 -1;12541 -1;12997 -1;12952 -1;13800 -1;10330 -1;11242 -1;13583 -1;14024 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02763 P000.0000;06296 P000.0001;09682 P000.0002;07860 P000.0003;10704 P000.0004;12541 P000.0046;12952 P000.0006;12997 P000.0007;13800 P000.0008;10330 P000.0034;13583 P000.0010;11242 P000.0011;14024 P000.0012;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (294271) 67108864, degreeTerms% "02761 1;02764 -1;06281 -1;09731 -1;07772 -1;10619 -1;12541 -1;12997 -1;12952 -1;13800 -1;10322 -1;13542 -1;11104 -1;13917 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02764 P000.0000;06281 P000.0032;07772 P000.0027;09731 P000.0036;10619 P000.0028;12541 P000.0046;12952 P000.0006;12997 P000.0007;13800 P000.0008;10322 P000.0040;11104 P000.0299;13542 P000.0023;13917 P000.0300;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-695115) 16777216, degreeTerms% "02761 1;02762 -1;08270 -1;10008 -1;09851 -1;13086 -1;10330 -1;11242 -1;13583 -1;14024 -1;10322 -1;13542 -1;11104 -1;13917 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02762 P000.0000;08270 P000.0017;09851 P000.0018;10008 P000.0019;13086 P000.0020;10322 P000.0040;11104 P000.0299;13542 P000.0023;13917 P000.0300;10330 P000.0034;13583 P000.0010;11242 P000.0011;14024 P000.0012;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-125009) 67108864, degreeTerms% "05672 1;05678 -1;16374 -1;17164 -1;17195 -1;18787 -1;18274 -1;19194 -1;22390 -1;23069 -1;18336 -1;22429 -1;19290 -1;23113 -1;25720 -1;26275 -1;26380 -1;27194 -1;24594 -1;24982 -1;25014 -1;27372 -1;27603 -1;27927 -1;28652 -1;29345 -1;27688 -1;28773 -1;28029 -1;29489 -1;29818 -1;29986 -1;30066 -1;30234 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05678 P000.0025;16374 P000.0301;17164 P000.0302;17195 P000.0303;18787 P000.0304;18274 P000.0305;19194 P000.0306;22390 P000.0307;23069 P000.0308;18336 P000.0309;22429 P000.0310;19290 P000.0311;23113 P000.0312;25720 P000.0313;26275 P000.0314;26380 P000.0315;27194 P000.0316;24594 P000.0317;24982 P000.0318;25014 P000.0319;27372 P001.0320;27603 P001.0321;27927 P001.0322;28652 P001.0323;29345 P001.0324;27688 P001.0325;28773 P001.0326;28029 P001.0327;29489 P001.0328;29818 P001.0329;29986 P001.0330;30066 P001.0331;30234 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (622181) 67108864, degreeTerms% "05672 1;05677 -1;16928 -1;17164 -1;18674 -1;18787 -1;19014 -1;19194 -1;22950 -1;23069 -1;22262 -1;22429 -1;23002 -1;23113 -1;26154 -1;26275 -1;27116 -1;27194 -1;24883 -1;24982 -1;27331 -1;27372 -1;27807 -1;27927 -1;29267 -1;29345 -1;28707 -1;28773 -1;29411 -1;29489 -1;29940 -1;29986 -1;30143 -1;30234 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05677 P000.0025;16928 P001.0333;17164 P000.0302;18674 P001.0334;18787 P000.0304;19014 P001.0335;19194 P000.0306;22950 P001.0336;23069 P000.0308;22262 P001.0337;22429 P000.0310;23002 P001.0338;23113 P000.0312;26154 P001.0339;26275 P000.0314;27116 P001.0340;27194 P000.0316;24883 P001.0341;24982 P000.0318;27331 P001.0342;27372 P001.0320;27807 P001.0343;27927 P001.0322;29267 P001.0344;29345 P001.0324;28707 P001.0345;28773 P001.0326;29411 P001.0346;29489 P001.0328;29940 P001.0347;29986 P001.0330;30143 P001.0348;30234 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2821495) 67108864, degreeTerms% "05672 1;05676 -1;16965 -1;17195 -1;18674 -1;18787 -1;22217 -1;22390 -1;22950 -1;23069 -1;19138 -1;19290 -1;23002 -1;23113 -1;26314 -1;26380 -1;27116 -1;27194 -1;24926 -1;25014 -1;27331 -1;27372 -1;28586 -1;28652 -1;29267 -1;29345 -1;27963 -1;28029 -1;29411 -1;29489 -1;30023 -1;30066 -1;30143 -1;30234 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05676 P000.0025;16965 P001.0349;17195 P000.0303;18674 P001.0334;18787 P000.0304;22217 P001.0350;22390 P000.0307;22950 P001.0336;23069 P000.0308;19138 P001.0351;19290 P000.0311;23002 P001.0338;23113 P000.0312;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;24926 P001.0353;25014 P000.0319;27331 P001.0342;27372 P001.0320;28586 P001.0354;28652 P001.0323;29267 P001.0344;29345 P001.0324;27963 P001.0355;28029 P001.0327;29411 P001.0346;29489 P001.0328;30023 P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141817) 4194304, degreeTerms% "05672 1;05675 -1;18048 -1;18274 -1;19014 -1;19194 -1;22217 -1;22390 -1;22950 -1;23069 -1;25661 -1;25720 -1;26154 -1;26275 -1;26314 -1;26380 -1;27116 -1;27194 -1;27503 -1;27603 -1;27807 -1;27927 -1;28586 -1;28652 -1;29267 -1;29345 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;30066 -1;30143 -1;30234 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05675 P000.0025;18048 P001.0357;18274 P000.0305;19014 P001.0335;19194 P000.0306;22217 P001.0350;22390 P000.0307;22950 P001.0336;23069 P000.0308;25661 P001.0358;25720 P000.0313;26154 P001.0339;26275 P000.0314;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;27503 P001.0359;27603 P001.0321;27807 P001.0343;27927 P001.0322;28586 P001.0354;28652 P001.0323;29267 P001.0344;29345 P001.0324;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-113377) 4194304, degreeTerms% "05672 1;05674 -1;18112 -1;18336 -1;22262 -1;22429 -1;19138 -1;19290 -1;23002 -1;23113 -1;25661 -1;25720 -1;26154 -1;26275 -1;26314 -1;26380 -1;27116 -1;27194 -1;27633 -1;27688 -1;28707 -1;28773 -1;27963 -1;28029 -1;29411 -1;29489 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;30066 -1;30143 -1;30234 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05674 P000.0025;18112 P001.0361;18336 P000.0309;22262 P001.0337;22429 P000.0310;19138 P001.0351;19290 P000.0311;23002 P001.0338;23113 P000.0312;25661 P001.0358;25720 P000.0313;26154 P001.0339;26275 P000.0314;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;27633 P001.0362;27688 P001.0325;28707 P001.0345;28773 P001.0326;27963 P001.0355;28029 P001.0327;29411 P001.0346;29489 P001.0328;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (268531) 8388608, degreeTerms% "05672 1;05673 -1;24511 -1;24594 -1;24883 -1;24982 -1;24926 -1;25014 -1;27331 -1;27372 -1;27503 -1;27603 -1;27807 -1;27927 -1;28586 -1;28652 -1;29267 -1;29345 -1;27633 -1;27688 -1;28707 -1;28773 -1;27963 -1;28029 -1;29411 -1;29489 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;30066 -1;30143 -1;30234 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05673 P000.0025;24511 P001.0363;24594 P000.0317;24883 P001.0341;24982 P000.0318;24926 P001.0353;25014 P000.0319;27331 P001.0342;27372 P001.0320;27503 P001.0359;27603 P001.0321;27807 P001.0343;27927 P001.0322;28586 P001.0354;28652 P001.0323;29267 P001.0344;29345 P001.0324;27633 P001.0362;27688 P001.0325;28707 P001.0345;28773 P001.0326;27963 P001.0355;28029 P001.0327;29411 P001.0346;29489 P001.0328;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (477099) 16777216, degreeTerms% "02779 1;02783 -1;05685 -1;07710 -1;07847 -1;10725 -1;09712 -1;10724 -1;13010 -1;13825 -1;10050 -1;13130 -1;11235 -1;14011 -1;13570 -1;14009 -1;14875 -1;15124 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02783 P000.0000;05685 P000.0029;07710 P000.0026;09712 P000.0036;10724 P000.0028;07847 P000.0003;10725 P000.0004;13010 P000.0007;13825 P000.0008;10050 P000.0019;13130 P000.0020;13570 P000.0037;14009 P000.0300;11235 P000.0011;14011 P000.0012;14875 P000.0015;15124 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-208143) 16777216, degreeTerms% "02779 1;02784 -1;05684 -1;07710 -1;09710 -1;10725 -1;07845 -1;10724 -1;13009 -1;13825 -1;10047 -1;13130 -1;13571 -1;14011 -1;11232 -1;14009 -1;14872 -1;15124 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02784 P000.0000;05684 P000.0025;07710 P000.0026;07845 P000.0027;10724 P000.0028;09710 P000.0002;10725 P000.0004;13009 P000.0006;13825 P000.0008;10047 P000.0018;13130 P000.0020;11232 P000.0299;14009 P000.0300;13571 P000.0010;14011 P000.0012;14872 P000.0014;15124 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (10845) 67108864, degreeTerms% "02779 1;02781 -1;06261 -1;07847 -1;09710 -1;10725 -1;12519 -1;13010 -1;13009 -1;13825 -1;10311 -1;11235 -1;13571 -1;14011 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02781 P000.0000;06261 P000.0001;09710 P000.0002;07847 P000.0003;10725 P000.0004;12519 P000.0046;13009 P000.0006;13010 P000.0007;13825 P000.0008;10311 P000.0034;13571 P000.0010;11235 P000.0011;14011 P000.0012;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2101921) 67108864, degreeTerms% "02779 1;02782 -1;06260 -1;09712 -1;07845 -1;10724 -1;12519 -1;13010 -1;13009 -1;13825 -1;10310 -1;13570 -1;11232 -1;14009 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02782 P000.0000;06260 P000.0032;07845 P000.0027;09712 P000.0036;10724 P000.0028;12519 P000.0046;13009 P000.0006;13010 P000.0007;13825 P000.0008;10310 P000.0040;11232 P000.0299;13570 P000.0037;14009 P000.0300;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-384285) 67108864, degreeTerms% "02779 1;02780 -1;08335 -1;10050 -1;10047 -1;13130 -1;10311 -1;11235 -1;13571 -1;14011 -1;10310 -1;13570 -1;11232 -1;14009 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02780 P000.0000;08335 P000.0017;10047 P000.0018;10050 P000.0019;13130 P000.0020;10310 P000.0040;11232 P000.0299;13570 P000.0037;14009 P000.0300;10311 P000.0034;13571 P000.0010;11235 P000.0011;14011 P000.0012;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-902667) 33554432, degreeTerms% "05679 1;05685 -1;16375 -1;17165 -1;17193 -1;18790 -1;18271 -1;19197 -1;22392 -1;23075 -1;18342 -1;22428 -1;19289 -1;23111 -1;25722 -1;26281 -1;26379 -1;27195 -1;24596 -1;24985 -1;25013 -1;27373 -1;27609 -1;27933 -1;28653 -1;29346 -1;27687 -1;28772 -1;28028 -1;29488 -1;29819 -1;29987 -1;30065 -1;30235 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05685 P000.0025;16375 P000.0301;17165 P000.0302;17193 P000.0303;18790 P000.0304;18271 P000.0305;19197 P000.0306;22392 P000.0307;23075 P000.0308;18342 P000.0309;22428 P000.0310;19289 P000.0311;23111 P000.0312;25722 P001.0364;26281 P000.0314;26379 P000.0315;27195 P000.0316;24596 P000.0317;24985 P000.0318;25013 P000.0319;27373 P001.0320;27609 P001.0321;27933 P001.0322;28653 P001.0323;29346 P001.0324;27687 P001.0325;28772 P001.0326;28028 P001.0327;29488 P001.0328;29819 P001.0329;29987 P001.0330;30065 P001.0331;30235 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-185503) 4194304, degreeTerms% "05679 1;05684 -1;16932 -1;17165 -1;18677 -1;18790 -1;19015 -1;19197 -1;22953 -1;23075 -1;22261 -1;22428 -1;23000 -1;23111 -1;26160 -1;26281 -1;27117 -1;27195 -1;24884 -1;24985 -1;27334 -1;27373 -1;27811 -1;27933 -1;29268 -1;29346 -1;28706 -1;28772 -1;29410 -1;29488 -1;29941 -1;29987 -1;30144 -1;30235 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05684 P000.0025;16932 P001.0365;17165 P000.0302;18677 P001.0334;18790 P000.0304;19015 P001.0335;19197 P000.0306;22953 P001.0336;23075 P000.0308;22261 P001.0337;22428 P000.0310;23000 P001.0338;23111 P000.0312;26160 P001.0339;26281 P000.0314;27117 P001.0340;27195 P000.0316;24884 P001.0366;24985 P000.0318;27334 P001.0342;27373 P001.0320;27811 P001.0343;27933 P001.0322;29268 P001.0344;29346 P001.0324;28706 P001.0345;28772 P001.0326;29410 P001.0346;29488 P001.0328;29941 P001.0347;29987 P001.0330;30144 P001.0348;30235 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1170373) 33554432, degreeTerms% "05679 1;05683 -1;16963 -1;17193 -1;18677 -1;18790 -1;22220 -1;22392 -1;22953 -1;23075 -1;19137 -1;19289 -1;23000 -1;23111 -1;26312 -1;26379 -1;27117 -1;27195 -1;24925 -1;25013 -1;27334 -1;27373 -1;28587 -1;28653 -1;29268 -1;29346 -1;27961 -1;28028 -1;29410 -1;29488 -1;30022 -1;30065 -1;30144 -1;30235 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05683 P000.0025;16963 P001.0349;17193 P000.0303;18677 P001.0334;18790 P000.0304;22220 P001.0350;22392 P000.0307;22953 P001.0336;23075 P000.0308;19137 P001.0351;19289 P000.0311;23000 P001.0338;23111 P000.0312;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;24925 P001.0353;25013 P000.0319;27334 P001.0342;27373 P001.0320;28587 P001.0354;28653 P001.0323;29268 P001.0344;29346 P001.0324;27961 P001.0355;28028 P001.0327;29410 P001.0346;29488 P001.0328;30022 P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-11131993) 67108864, degreeTerms% "05679 1;05682 -1;18045 -1;18271 -1;19015 -1;19197 -1;22220 -1;22392 -1;22953 -1;23075 -1;25659 -1;25722 -1;26160 -1;26281 -1;26312 -1;26379 -1;27117 -1;27195 -1;27509 -1;27609 -1;27811 -1;27933 -1;28587 -1;28653 -1;29268 -1;29346 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;30065 -1;30144 -1;30235 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05682 P000.0025;18045 P001.0357;18271 P000.0305;19015 P001.0335;19197 P000.0306;22220 P001.0350;22392 P000.0307;22953 P001.0336;23075 P000.0308;25659 P001.0358;25722 P001.0364;26160 P001.0339;26281 P000.0314;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;27509 P001.0359;27609 P001.0321;27811 P001.0343;27933 P001.0322;28587 P001.0354;28653 P001.0323;29268 P001.0344;29346 P001.0324;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-8232529) 67108864, degreeTerms% "05679 1;05681 -1;18118 -1;18342 -1;22261 -1;22428 -1;19137 -1;19289 -1;23000 -1;23111 -1;25659 -1;25722 -1;26160 -1;26281 -1;26312 -1;26379 -1;27117 -1;27195 -1;27631 -1;27687 -1;28706 -1;28772 -1;27961 -1;28028 -1;29410 -1;29488 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;30065 -1;30144 -1;30235 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05681 P000.0025;18118 P001.0361;18342 P000.0309;22261 P001.0337;22428 P000.0310;19137 P001.0351;19289 P000.0311;23000 P001.0338;23111 P000.0312;25659 P001.0358;25722 P001.0364;26160 P001.0339;26281 P000.0314;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;27631 P001.0362;27687 P001.0325;28706 P001.0345;28772 P001.0326;27961 P001.0355;28028 P001.0327;29410 P001.0346;29488 P001.0328;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-298523) 16777216, degreeTerms% "05679 1;05680 -1;24513 -1;24596 -1;24884 -1;24985 -1;24925 -1;25013 -1;27334 -1;27373 -1;27509 -1;27609 -1;27811 -1;27933 -1;28587 -1;28653 -1;29268 -1;29346 -1;27631 -1;27687 -1;28706 -1;28772 -1;27961 -1;28028 -1;29410 -1;29488 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;30065 -1;30144 -1;30235 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05680 P000.0025;24513 P001.0363;24596 P000.0317;24884 P001.0366;24985 P000.0318;24925 P001.0353;25013 P000.0319;27334 P001.0342;27373 P001.0320;27509 P001.0359;27609 P001.0321;27811 P001.0343;27933 P001.0322;28587 P001.0354;28653 P001.0323;29268 P001.0344;29346 P001.0324;27631 P001.0362;27687 P001.0325;28706 P001.0345;28772 P001.0326;27961 P001.0355;28028 P001.0327;29410 P001.0346;29488 P001.0328;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-489817) 67108864, degreeTerms% "02800 1;02805 -1;05692 -1;07872 -1;07916 -1;10732 -1;10057 -1;11261 -1;13144 -1;14056 -1;10116 -1;13194 -1;11346 -1;14108 -1;14604 -1;14886 -1;14961 -1;15294 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02805 P000.0048;05692 P000.0049;07872 P000.0050;07916 P000.0051;10732 P000.0052;10057 P000.0053;11261 P000.0054;13144 P000.0055;14056 P000.0056;10116 P000.0057;13194 P000.0058;11346 P000.0059;14108 P000.0060;14604 P000.0061;14886 P000.0062;14961 P000.0063;15294 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-123411) 33554432, degreeTerms% "02800 1;02804 -1;06408 -1;07872 -1;10220 -1;10732 -1;10416 -1;11261 -1;13627 -1;14056 -1;12649 -1;13194 -1;13667 -1;14108 -1;14687 -1;14886 -1;15132 -1;15294 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02804 P000.0048;06408 P000.0065;07872 P000.0050;10220 P000.0087;10732 P000.0052;10416 P000.0067;11261 P000.0054;13627 P000.0088;14056 P000.0056;12649 P000.0089;13194 P000.0058;13667 P000.0070;14108 P000.0060;14687 P000.0090;14886 P000.0062;15132 P000.0072;15294 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-36001) 8388608, degreeTerms% "02800 1;02803 -1;06590 -1;07916 -1;10220 -1;10732 -1;12592 -1;13144 -1;13627 -1;14056 -1;10661 -1;11346 -1;13667 -1;14108 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02803 P000.0048;06590 P000.0073;07916 P000.0051;10220 P000.0087;10732 P000.0052;12592 P000.0074;13144 P000.0055;13627 P000.0088;14056 P000.0056;10661 P000.0075;11346 P000.0059;13667 P000.0070;14108 P000.0060;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-436131) 67108864, degreeTerms% "02800 1;02802 -1;08808 -1;10057 -1;10416 -1;11261 -1;12592 -1;13144 -1;13627 -1;14056 -1;13603 -1;14604 -1;14687 -1;14886 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02802 P000.0048;08808 P000.0077;10057 P000.0053;10416 P000.0067;11261 P000.0054;12592 P000.0074;13144 P000.0055;13627 P000.0088;14056 P000.0056;13603 P000.0078;14604 P000.0061;14687 P000.0090;14886 P000.0062;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-159123) 33554432, degreeTerms% "02800 1;02801 -1;08843 -1;10116 -1;12649 -1;13194 -1;10661 -1;11346 -1;13667 -1;14108 -1;13603 -1;14604 -1;14687 -1;14886 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02801 P000.0048;08843 P000.0079;10116 P000.0057;12649 P000.0089;13194 P000.0058;10661 P000.0075;11346 P000.0059;13667 P000.0070;14108 P000.0060;13603 P000.0078;14604 P000.0061;14687 P000.0090;14886 P000.0062;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-557411) 67108864, degreeTerms% "05686 1;05692 -1;16376 -1;17197 -1;17205 -1;18791 -1;18343 -1;19293 -1;22435 -1;23118 -1;18353 -1;22444 -1;19308 -1;23127 -1;25726 -1;26382 -1;26394 -1;27247 -1;24599 -1;25017 -1;25024 -1;27374 -1;27690 -1;28031 -1;28853 -1;29582 -1;27701 -1;28864 -1;28043 -1;29594 -1;29866 -1;30158 -1;30170 -1;30272 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05692 P000.0049;16376 P001.0367;17197 P001.0368;17205 P001.0369;18791 P001.0370;18343 P001.0371;19293 P001.0372;22435 P001.0373;23118 P001.0374;18353 P001.0375;22444 P001.0376;19308 P001.0377;23127 P001.0378;25726 P001.0379;26382 P001.0380;26394 P001.0381;27247 P001.0382;24599 P001.0383;25017 P001.0384;25024 P001.0385;27374 P001.0386;27690 P001.0387;28031 P001.0388;28853 P001.0389;29582 P001.0390;27701 P001.0391;28864 P001.0392;28043 P001.0393;29594 P001.0394;29866 P001.0395;30158 P001.0396;30170 P001.0397;30272 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-107591) 33554432, degreeTerms% "05686 1;05691 -1;16969 -1;17197 -1;18678 -1;18791 -1;19143 -1;19293 -1;23010 -1;23118 -1;22281 -1;22444 -1;23021 -1;23127 -1;26316 -1;26382 -1;27196 -1;27247 -1;24931 -1;25017 -1;27336 -1;27374 -1;27965 -1;28031 -1;29491 -1;29582 -1;28786 -1;28864 -1;29503 -1;29594 -1;30067 -1;30158 -1;30236 -1;30272 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05691 P000.0049;16969 P001.0399;17197 P001.0368;18678 P001.0400;18791 P001.0370;19143 P001.0401;19293 P001.0372;23010 P001.0402;23118 P001.0374;22281 P001.0403;22444 P001.0376;23021 P001.0404;23127 P001.0378;26316 P001.0405;26382 P001.0380;27196 P001.0406;27247 P001.0382;24931 P001.0407;25017 P001.0384;27336 P001.0408;27374 P001.0386;27965 P001.0409;28031 P001.0388;29491 P001.0410;29582 P001.0390;28786 P001.0411;28864 P001.0392;29503 P001.0412;29594 P001.0394;30067 P001.0413;30158 P001.0396;30236 P001.0414;30272 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (36711) 8388608, degreeTerms% "05686 1;05690 -1;16978 -1;17205 -1;18678 -1;18791 -1;22271 -1;22435 -1;23010 -1;23118 -1;19162 -1;19308 -1;23021 -1;23127 -1;26337 -1;26394 -1;27196 -1;27247 -1;24941 -1;25024 -1;27336 -1;27374 -1;28775 -1;28853 -1;29491 -1;29582 -1;27986 -1;28043 -1;29503 -1;29594 -1;30079 -1;30170 -1;30236 -1;30272 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05690 P000.0049;16978 P001.0415;17205 P001.0369;18678 P001.0400;18791 P001.0370;22271 P001.0416;22435 P001.0373;23010 P001.0402;23118 P001.0374;19162 P001.0417;19308 P001.0377;23021 P001.0404;23127 P001.0378;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;24941 P001.0419;25024 P001.0385;27336 P001.0408;27374 P001.0386;28775 P001.0420;28853 P001.0389;29491 P001.0410;29582 P001.0390;27986 P001.0421;28043 P001.0393;29503 P001.0412;29594 P001.0394;30079 P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-506565) 67108864, degreeTerms% "05686 1;05689 -1;18164 -1;18343 -1;19143 -1;19293 -1;22271 -1;22435 -1;23010 -1;23118 -1;25705 -1;25726 -1;26316 -1;26382 -1;26337 -1;26394 -1;27196 -1;27247 -1;27635 -1;27690 -1;27965 -1;28031 -1;28775 -1;28853 -1;29491 -1;29582 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;30170 -1;30236 -1;30272 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05689 P000.0049;18164 P001.0423;18343 P001.0371;19143 P001.0401;19293 P001.0372;22271 P001.0416;22435 P001.0373;23010 P001.0402;23118 P001.0374;25705 P001.0424;25726 P001.0379;26316 P001.0405;26382 P001.0380;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;27635 P001.0425;27690 P001.0387;27965 P001.0409;28031 P001.0388;28775 P001.0420;28853 P001.0389;29491 P001.0410;29582 P001.0390;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1042571) 67108864, degreeTerms% "05686 1;05688 -1;18172 -1;18353 -1;22281 -1;22444 -1;19162 -1;19308 -1;23021 -1;23127 -1;25705 -1;25726 -1;26316 -1;26382 -1;26337 -1;26394 -1;27196 -1;27247 -1;27654 -1;27701 -1;28786 -1;28864 -1;27986 -1;28043 -1;29503 -1;29594 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;30170 -1;30236 -1;30272 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05688 P000.0049;18172 P001.0427;18353 P001.0375;22281 P001.0403;22444 P001.0376;19162 P001.0417;19308 P001.0377;23021 P001.0404;23127 P001.0378;25705 P001.0424;25726 P001.0379;26316 P001.0405;26382 P001.0380;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;27654 P001.0428;27701 P001.0391;28786 P001.0411;28864 P001.0392;27986 P001.0421;28043 P001.0393;29503 P001.0412;29594 P001.0394;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (535649) 67108864, degreeTerms% "05686 1;05687 -1;24516 -1;24599 -1;24931 -1;25017 -1;24941 -1;25024 -1;27336 -1;27374 -1;27635 -1;27690 -1;27965 -1;28031 -1;28775 -1;28853 -1;29491 -1;29582 -1;27654 -1;27701 -1;28786 -1;28864 -1;27986 -1;28043 -1;29503 -1;29594 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;30170 -1;30236 -1;30272 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05687 P000.0049;24516 P001.0429;24599 P001.0383;24931 P001.0407;25017 P001.0384;24941 P001.0419;25024 P001.0385;27336 P001.0408;27374 P001.0386;27635 P001.0425;27690 P001.0387;27965 P001.0409;28031 P001.0388;28775 P001.0420;28853 P001.0389;29491 P001.0410;29582 P001.0390;27654 P001.0428;27701 P001.0391;28786 P001.0411;28864 P001.0392;27986 P001.0421;28043 P001.0393;29503 P001.0412;29594 P001.0394;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-69757) 8388608, degreeTerms% "02815 1;02818 -1;05697 -1;07878 -2;10737 -1;10069 -2;11274 -2;13150 -2;14063 -2;14614 -1;14905 -2;15299 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02818 P000.0080;05697 P000.0049;07878 P000.0050;07878 P000.0051;10737 P000.0052;10069 P000.0053;11274 P000.0054;13150 P000.0055;14063 P000.0056;10069 P000.0057;13150 P000.0058;11274 P000.0059;14063 P000.0060;14614 P000.0081;14905 P000.0062;14905 P000.0082;15299 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1167345) 67108864, degreeTerms% "02815 1;02817 -1;06436 -1;07878 -1;10225 -1;10737 -1;10451 -1;11274 -1;13634 -2;14063 -2;12599 -1;13150 -1;14701 -1;14905 -1;15137 -1;15299 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02817 P000.0080;06436 P000.0065;07878 P000.0050;10225 P000.0066;10737 P000.0052;10451 P000.0067;11274 P000.0054;13634 P000.0068;14063 P000.0056;12599 P000.0069;13150 P000.0058;13634 P000.0070;14063 P000.0060;14701 P000.0071;14905 P000.0062;15137 P000.0072;15299 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06064
end
