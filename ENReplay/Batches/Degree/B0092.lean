module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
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
namespace EN.Certificate.ReplayDegreeRows.Rows05888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (164465) 4194304, degreeTerms% "05553 1;05559 -1;16356 -1;17144 -1;17181 -1;18757 -1;18256 -1;19156 -1;22368 -1;23033 -1;18317 -1;22414 -1;19276 -1;23095 -1;25699 -1;26239 -1;26347 -1;27143 -1;24572 -1;24951 -1;24998 -1;27348 -1;27575 -1;27890 -1;28611 -1;29294 -1;27663 -1;28740 -1;27996 -1;29447 -1;29777 -1;29963 -1;30052 -1;30217 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05559 P000.0025;16356 P000.0301;17144 P000.0302;17181 P000.0303;18757 P000.0304;18256 P000.0305;19156 P000.0306;22368 P000.0307;23033 P000.0308;18317 P000.0309;22414 P000.0310;19276 P000.0311;23095 P000.0312;25699 P001.0364;26239 P000.0314;26347 P000.0315;27143 P000.0316;24572 P000.0317;24951 P000.0318;24998 P000.0319;27348 P001.0320;27575 P001.0321;27890 P001.0322;28611 P001.0323;29294 P001.0324;27663 P001.0325;28740 P001.0326;27996 P001.0327;29447 P001.0328;29777 P001.0329;29963 P001.0330;30052 P001.0331;30217 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-310105) 8388608, degreeTerms% "05553 1;05558 -1;16919 -1;17144 -1;18644 -1;18757 -1;18995 -1;19156 -1;22926 -1;23033 -1;22244 -1;22414 -1;22975 -1;23095 -1;26118 -1;26239 -1;27065 -1;27143 -1;24874 -1;24951 -1;27310 -1;27348 -1;27789 -1;27890 -1;29216 -1;29294 -1;28674 -1;28740 -1;29369 -1;29447 -1;29917 -1;29963 -1;30126 -1;30217 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05558 P000.0025;16919 P001.0365;17144 P000.0302;18644 P001.0334;18757 P000.0304;18995 P001.0335;19156 P000.0306;22926 P001.0336;23033 P000.0308;22244 P001.0337;22414 P000.0310;22975 P001.0338;23095 P000.0312;26118 P001.0339;26239 P000.0314;27065 P001.0340;27143 P000.0316;24874 P001.0366;24951 P000.0318;27310 P001.0342;27348 P001.0320;27789 R003.1108;27890 P001.0322;29216 P001.0344;29294 P001.0324;28674 P001.0345;28740 P001.0326;29369 P001.0346;29447 P001.0328;29917 P001.0347;29963 P001.0330;30126 P001.0348;30217 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1887207) 67108864, degreeTerms% "05553 1;05557 -1;16949 -1;17181 -1;18644 -1;18757 -1;22192 -1;22368 -1;22926 -1;23033 -1;19116 -1;19276 -1;22975 -1;23095 -1;26293 -1;26347 -1;27065 -1;27143 -1;24897 -1;24998 -1;27310 -1;27348 -1;28545 -1;28611 -1;29216 -1;29294 -1;27945 -1;27996 -1;29369 -1;29447 -1;30009 -1;30052 -1;30126 -1;30217 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05557 P000.0025;16949 P001.0349;17181 P000.0303;18644 P001.0334;18757 P000.0304;22192 P001.0350;22368 P000.0307;22926 P001.0336;23033 P000.0308;19116 P001.0351;19276 P000.0311;22975 P001.0338;23095 P000.0312;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;24897 P001.0353;24998 P000.0319;27310 P001.0342;27348 P001.0320;28545 P001.0354;28611 P001.0323;29216 P001.0344;29294 P001.0324;27945 P001.0355;27996 P001.0327;29369 P001.0346;29447 P001.0328;30009 P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2055425) 67108864, degreeTerms% "05553 1;05556 -1;18022 -1;18256 -1;18995 -1;19156 -1;22192 -1;22368 -1;22926 -1;23033 -1;25643 -1;25699 -1;26118 -1;26239 -1;26293 -1;26347 -1;27065 -1;27143 -1;27475 -1;27575 -1;27789 -1;27890 -1;28545 -1;28611 -1;29216 -1;29294 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;30217 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05556 P000.0025;18022 P001.0357;18256 P000.0305;18995 P001.0335;19156 P000.0306;22192 P001.0350;22368 P000.0307;22926 P001.0336;23033 P000.0308;25643 R003.1111;25699 P001.0364;26118 P001.0339;26239 P000.0314;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;27475 P001.0359;27575 P001.0321;27789 R003.1108;27890 P001.0322;28545 P001.0354;28611 P001.0323;29216 P001.0344;29294 P001.0324;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-447259) 16777216, degreeTerms% "05553 1;05555 -1;18099 -1;18317 -1;22244 -1;22414 -1;19116 -1;19276 -1;22975 -1;23095 -1;25643 -1;25699 -1;26118 -1;26239 -1;26293 -1;26347 -1;27065 -1;27143 -1;27620 -1;27663 -1;28674 -1;28740 -1;27945 -1;27996 -1;29369 -1;29447 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;30217 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05555 P000.0025;18099 P001.0361;18317 P000.0309;22244 P001.0337;22414 P000.0310;19116 P001.0351;19276 P000.0311;22975 P001.0338;23095 P000.0312;25643 R003.1111;25699 P001.0364;26118 P001.0339;26239 P000.0314;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;27620 P001.0362;27663 P001.0325;28674 P001.0345;28740 P001.0326;27945 P001.0355;27996 P001.0327;29369 P001.0346;29447 P001.0328;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-955071) 16777216, degreeTerms% "05553 1;05554 -1;24489 -1;24572 -1;24874 -1;24951 -1;24897 -1;24998 -1;27310 -1;27348 -1;27475 -1;27575 -1;27789 -1;27890 -1;28545 -1;28611 -1;29216 -1;29294 -1;27620 -1;27663 -1;28674 -1;28740 -1;27945 -1;27996 -1;29369 -1;29447 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;30217 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05554 P000.0025;24489 P001.0363;24572 P000.0317;24874 P001.0366;24951 P000.0318;24897 P001.0353;24998 P000.0319;27310 P001.0342;27348 P001.0320;27475 P001.0359;27575 P001.0321;27789 R003.1108;27890 P001.0322;28545 P001.0354;28611 P001.0323;29216 P001.0344;29294 P001.0324;27620 P001.0362;27663 P001.0325;28674 P001.0345;28740 P001.0326;27945 P001.0355;27996 P001.0327;29369 P001.0346;29447 P001.0328;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1890203) 67108864, degreeTerms% "02669 1;02673 -1;05566 -1;07664 -1;07800 -1;10550 -1;09658 -1;10549 -1;12900 -1;13740 -1;09938 -1;13114 -1;11182 -1;13945 -1;13495 -1;13943 -1;14843 -1;15086 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02673 P000.0000;05566 P000.0029;07664 P000.0026;09658 P000.0036;10549 P000.0028;07800 P000.0003;10550 P000.0004;12900 P000.0007;13740 P000.0008;09938 P000.0019;13114 P000.0020;13495 P000.0037;13943 P000.0024;11182 P000.0011;13945 P000.0012;14843 P000.0015;15086 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-254851) 16777216, degreeTerms% "02669 1;02674 -1;05565 -1;07664 -1;09656 -1;10550 -1;07798 -1;10549 -1;12899 -1;13740 -1;09935 -1;13114 -1;13496 -1;13945 -1;11179 -1;13943 -1;14840 -1;15086 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02674 P000.0000;05565 P000.0025;07664 P000.0026;07798 P000.0027;10549 P000.0028;09656 P000.0002;10550 P000.0004;12899 P000.0006;13740 P000.0008;09935 P000.0018;13114 P000.0020;11179 P000.0022;13943 P000.0024;13496 P000.0010;13945 P000.0012;14840 P000.0014;15086 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (300797) 33554432, degreeTerms% "02669 1;02671 -1;06247 -1;07800 -1;09656 -1;10550 -1;12558 -1;12900 -1;12899 -1;13740 -1;10305 -1;11182 -1;13496 -1;13945 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02671 P000.0000;06247 P000.0001;09656 P000.0002;07800 P000.0003;10550 P000.0004;12558 P000.0046;12899 P000.0006;12900 P000.0007;13740 P000.0008;10305 P000.0009;13496 P000.0010;11182 P000.0011;13945 P000.0012;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-972357) 8388608, degreeTerms% "02669 1;02672 -1;06246 -1;09658 -1;07798 -1;10549 -1;12558 -1;12900 -1;12899 -1;13740 -1;10303 -1;13495 -1;11179 -1;13943 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02672 P000.0000;06246 P000.0032;07798 P000.0027;09658 P000.0036;10549 P000.0028;12558 P000.0046;12899 P000.0006;12900 P000.0007;13740 P000.0008;10303 P000.0021;11179 P000.0022;13495 P000.0037;13943 P000.0024;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5523527) 67108864, degreeTerms% "02669 1;02670 -1;08323 -1;09938 -1;09935 -1;13114 -1;10305 -1;11182 -1;13496 -1;13945 -1;10303 -1;13495 -1;11179 -1;13943 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02670 P000.0000;08323 P000.0017;09935 P000.0018;09938 P000.0019;13114 P000.0020;10303 P000.0021;11179 P000.0022;13495 P000.0037;13943 P000.0024;10305 P000.0009;13496 P000.0010;11182 P000.0011;13945 P000.0012;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4257517) 67108864, degreeTerms% "05560 1;05566 -1;16357 -1;17145 -1;17182 -1;18758 -1;18259 -1;19158 -1;22369 -1;23035 -1;18320 -1;22415 -1;19277 -1;23096 -1;25703 -1;26241 -1;26351 -1;27148 -1;24580 -1;24954 -1;25005 -1;27350 -1;27577 -1;27893 -1;28615 -1;29299 -1;27666 -1;28744 -1;28000 -1;29452 -1;29781 -1;29967 -1;30055 -1;30218 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05566 P000.0025;16357 P000.0301;17145 P000.0302;17182 P000.0303;18758 P000.0304;18259 P000.0305;19158 P000.0306;22369 P000.0307;23035 P000.0308;18320 P000.0309;22415 P000.0310;19277 P000.0311;23096 P000.0312;25703 P001.0364;26241 P000.0314;26351 P000.0315;27148 P000.0316;24580 P000.0317;24954 P000.0318;25005 P000.0319;27350 P001.0320;27577 P001.0321;27893 P001.0322;28615 P001.0323;29299 P001.0324;27666 P001.0325;28744 P001.0326;28000 P001.0327;29452 P001.0328;29781 P001.0329;29967 P001.0330;30055 P001.0331;30218 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-206643) 67108864, degreeTerms% "05560 1;05565 -1;16920 -1;17145 -1;18645 -1;18758 -1;18996 -1;19158 -1;22927 -1;23035 -1;22245 -1;22415 -1;22976 -1;23096 -1;26120 -1;26241 -1;27070 -1;27148 -1;24877 -1;24954 -1;27313 -1;27350 -1;27792 -1;27893 -1;29221 -1;29299 -1;28678 -1;28744 -1;29374 -1;29452 -1;29921 -1;29967 -1;30127 -1;30218 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05565 P000.0025;16920 P001.0365;17145 P000.0302;18645 P001.0334;18758 P000.0304;18996 P001.0335;19158 P000.0306;22927 P001.0336;23035 P000.0308;22245 P001.0337;22415 P000.0310;22976 P001.0338;23096 P000.0312;26120 P001.0339;26241 P000.0314;27070 P001.0340;27148 P000.0316;24877 R003.1113;24954 P000.0318;27313 R003.1114;27350 P001.0320;27792 R003.1108;27893 P001.0322;29221 P001.0344;29299 P001.0324;28678 P001.0345;28744 P001.0326;29374 P001.0346;29452 P001.0328;29921 P001.0347;29967 P001.0330;30127 P001.0348;30218 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-976759) 33554432, degreeTerms% "05560 1;05564 -1;16950 -1;17182 -1;18645 -1;18758 -1;22193 -1;22369 -1;22927 -1;23035 -1;19117 -1;19277 -1;22976 -1;23096 -1;26295 -1;26351 -1;27070 -1;27148 -1;24911 -1;25005 -1;27313 -1;27350 -1;28549 -1;28615 -1;29221 -1;29299 -1;27949 -1;28000 -1;29374 -1;29452 -1;30012 -1;30055 -1;30127 -1;30218 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05564 P000.0025;16950 P001.0349;17182 P000.0303;18645 P001.0334;18758 P000.0304;22193 P001.0350;22369 P000.0307;22927 P001.0336;23035 P000.0308;19117 P001.0351;19277 P000.0311;22976 P001.0338;23096 P000.0312;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;24911 P001.0353;25005 P000.0319;27313 R003.1114;27350 P001.0320;28549 P001.0354;28615 P001.0323;29221 P001.0344;29299 P001.0324;27949 R003.1110;28000 P001.0327;29374 P001.0346;29452 P001.0328;30012 P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6919661) 67108864, degreeTerms% "05560 1;05563 -1;18025 -1;18259 -1;18996 -1;19158 -1;22193 -1;22369 -1;22927 -1;23035 -1;25646 -1;25703 -1;26120 -1;26241 -1;26295 -1;26351 -1;27070 -1;27148 -1;27477 -1;27577 -1;27792 -1;27893 -1;28549 -1;28615 -1;29221 -1;29299 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;30055 -1;30127 -1;30218 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05563 P000.0025;18025 P001.0357;18259 P000.0305;18996 P001.0335;19158 P000.0306;22193 P001.0350;22369 P000.0307;22927 P001.0336;23035 P000.0308;25646 R003.1111;25703 P001.0364;26120 P001.0339;26241 P000.0314;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;27477 P001.0359;27577 P001.0321;27792 R003.1108;27893 P001.0322;28549 P001.0354;28615 P001.0323;29221 P001.0344;29299 P001.0324;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1152773) 67108864, degreeTerms% "05560 1;05562 -1;18102 -1;18320 -1;22245 -1;22415 -1;19117 -1;19277 -1;22976 -1;23096 -1;25646 -1;25703 -1;26120 -1;26241 -1;26295 -1;26351 -1;27070 -1;27148 -1;27623 -1;27666 -1;28678 -1;28744 -1;27949 -1;28000 -1;29374 -1;29452 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;30055 -1;30127 -1;30218 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05562 P000.0025;18102 P001.0361;18320 P000.0309;22245 P001.0337;22415 P000.0310;19117 P001.0351;19277 P000.0311;22976 P001.0338;23096 P000.0312;25646 R003.1111;25703 P001.0364;26120 P001.0339;26241 P000.0314;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;27623 R003.1112;27666 P001.0325;28678 P001.0345;28744 P001.0326;27949 R003.1110;28000 P001.0327;29374 P001.0346;29452 P001.0328;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (7151) 524288, degreeTerms% "05560 1;05561 -1;24497 -1;24580 -1;24877 -1;24954 -1;24911 -1;25005 -1;27313 -1;27350 -1;27477 -1;27577 -1;27792 -1;27893 -1;28549 -1;28615 -1;29221 -1;29299 -1;27623 -1;27666 -1;28678 -1;28744 -1;27949 -1;28000 -1;29374 -1;29452 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;30055 -1;30127 -1;30218 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05561 P000.0025;24497 P001.0363;24580 P000.0317;24877 R003.1113;24954 P000.0318;24911 P001.0353;25005 P000.0319;27313 R003.1114;27350 P001.0320;27477 P001.0359;27577 P001.0321;27792 R003.1108;27893 P001.0322;28549 P001.0354;28615 P001.0323;29221 P001.0344;29299 P001.0324;27623 R003.1112;27666 P001.0325;28678 P001.0345;28744 P001.0326;27949 R003.1110;28000 P001.0327;29374 P001.0346;29452 P001.0328;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (225569) 8388608, degreeTerms% "02690 1;02695 -1;05573 -1;07671 -1;07821 -1;10564 -1;09665 -1;10591 -1;12907 -1;13747 -1;09924 -1;13079 -1;11195 -1;13964 -1;13488 -1;13911 -1;14857 -1;15093 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02695 P000.0000;05573 P000.0025;07671 P000.0026;07821 P000.0027;10564 P000.0028;09665 P000.0002;10591 P000.0004;12907 P000.0006;13747 P000.0008;09924 P000.0018;13079 P000.0039;11195 P000.0022;13964 P000.0024;13488 P000.0010;13911 P000.0012;14857 P000.0014;15093 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1776431) 33554432, degreeTerms% "02690 1;02694 -1;05600 -1;07671 -1;09696 -1;10564 -1;07765 -1;10591 -1;12939 -1;13747 -1;09844 -1;13079 -1;13591 -1;13964 -1;11098 -1;13911 -1;14808 -1;15093 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02694 P000.0000;05600 P000.0029;07671 P000.0026;09696 P000.0036;10564 P000.0028;07765 P000.0003;10591 P000.0004;12939 P000.0007;13747 P000.0008;09844 P000.0019;13079 P000.0039;13591 P000.0023;13964 P000.0024;11098 P000.0011;13911 P000.0012;14808 P000.0015;15093 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1853153) 67108864, degreeTerms% "02690 1;02693 -1;06394 -1;07821 -1;09696 -1;10564 -1;12565 -1;12907 -1;12939 -1;13747 -1;10396 -1;11195 -1;13591 -1;13964 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02693 P000.0000;06394 P000.0032;07821 P000.0027;09696 P000.0036;10564 P000.0028;12565 P000.0005;12907 P000.0006;12939 P000.0007;13747 P000.0008;10396 P000.0040;11195 P000.0022;13591 P000.0023;13964 P000.0024;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2626471) 67108864, degreeTerms% "02690 1;02692 -1;06239 -1;09665 -1;07765 -1;10591 -1;12565 -1;12907 -1;12939 -1;13747 -1;10290 -1;13488 -1;11098 -1;13911 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02692 P000.0000;06239 P000.0001;09665 P000.0002;07765 P000.0003;10591 P000.0004;12565 P000.0005;12907 P000.0006;12939 P000.0007;13747 P000.0008;10290 P000.0009;13488 P000.0010;11098 P000.0011;13911 P000.0012;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193585) 8388608, degreeTerms% "02690 1;02691 -1;08263 -1;09924 -1;09844 -1;13079 -1;10396 -1;11195 -1;13591 -1;13964 -1;10290 -1;13488 -1;11098 -1;13911 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02691 P000.0000;08263 P000.0042;09924 P000.0018;09844 P000.0019;13079 P000.0039;10396 P000.0040;11195 P000.0022;13591 P000.0023;13964 P000.0024;10290 P000.0009;13488 P000.0010;11098 P000.0011;13911 P000.0012;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-237037) 4194304, degreeTerms% "05567 1;05573 -1;16358 -1;17146 -1;17185 -1;18760 -1;18260 -1;19159 -1;22370 -1;23036 -1;18318 -1;22417 -1;19279 -1;23099 -1;25702 -1;26242 -1;26353 -1;27149 -1;24581 -1;24955 -1;25007 -1;27351 -1;27578 -1;27894 -1;28616 -1;29300 -1;27668 -1;28746 -1;28002 -1;29454 -1;29782 -1;29968 -1;30057 -1;30219 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05573 P000.0025;16358 P000.0301;17146 P000.0302;17185 P000.0303;18760 P000.0304;18260 P000.0305;19159 P000.0306;22370 P000.0307;23036 P000.0308;18318 P000.0309;22417 P000.0310;19279 P000.0311;23099 P000.0312;25702 P001.0364;26242 P000.0314;26353 P000.0315;27149 P000.0316;24581 P000.0317;24955 P000.0318;25007 P000.0319;27351 P001.0320;27578 P001.0321;27894 P001.0322;28616 P001.0323;29300 P001.0324;27668 P001.0325;28746 P001.0326;28002 P001.0327;29454 P001.0328;29782 P001.0329;29968 P001.0330;30057 P001.0331;30219 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (165229) 67108864, degreeTerms% "05567 1;05572 -1;16921 -1;17146 -1;18647 -1;18760 -1;18997 -1;19159 -1;22928 -1;23036 -1;22247 -1;22417 -1;22980 -1;23099 -1;26121 -1;26242 -1;27071 -1;27149 -1;24878 -1;24955 -1;27314 -1;27351 -1;27793 -1;27894 -1;29222 -1;29300 -1;28680 -1;28746 -1;29376 -1;29454 -1;29922 -1;29968 -1;30128 -1;30219 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05572 P000.0025;16921 P001.0365;17146 P000.0302;18647 P001.0334;18760 P000.0304;18997 P001.0335;19159 P000.0306;22928 P001.0336;23036 P000.0308;22247 P001.0337;22417 P000.0310;22980 P001.0338;23099 P000.0312;26121 P001.0339;26242 P000.0314;27071 P001.0340;27149 P000.0316;24878 R003.1113;24955 P000.0318;27314 R003.1114;27351 P001.0320;27793 R003.1108;27894 P001.0322;29222 P001.0344;29300 P001.0324;28680 P001.0345;28746 P001.0326;29376 P001.0346;29454 P001.0328;29922 P001.0347;29968 P001.0330;30128 P001.0348;30219 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (852509) 67108864, degreeTerms% "05567 1;05571 -1;16953 -1;17185 -1;18647 -1;18760 -1;22194 -1;22370 -1;22928 -1;23036 -1;19120 -1;19279 -1;22980 -1;23099 -1;26297 -1;26353 -1;27071 -1;27149 -1;24914 -1;25007 -1;27314 -1;27351 -1;28550 -1;28616 -1;29222 -1;29300 -1;27951 -1;28002 -1;29376 -1;29454 -1;30014 -1;30057 -1;30128 -1;30219 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05571 P000.0025;16953 P001.0349;17185 P000.0303;18647 P001.0334;18760 P000.0304;22194 P001.0350;22370 P000.0307;22928 P001.0336;23036 P000.0308;19120 P001.0351;19279 P000.0311;22980 P001.0338;23099 P000.0312;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;24914 P001.0353;25007 P000.0319;27314 R003.1114;27351 P001.0320;28550 P001.0354;28616 P001.0323;29222 P001.0344;29300 P001.0324;27951 R003.1110;28002 P001.0327;29376 P001.0346;29454 P001.0328;30014 P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-821163) 33554432, degreeTerms% "05567 1;05570 -1;18026 -1;18260 -1;18997 -1;19159 -1;22194 -1;22370 -1;22928 -1;23036 -1;25645 -1;25702 -1;26121 -1;26242 -1;26297 -1;26353 -1;27071 -1;27149 -1;27478 -1;27578 -1;27793 -1;27894 -1;28550 -1;28616 -1;29222 -1;29300 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;30057 -1;30128 -1;30219 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05570 P000.0025;18026 P001.0357;18260 P000.0305;18997 P001.0335;19159 P000.0306;22194 P001.0350;22370 P000.0307;22928 P001.0336;23036 P000.0308;25645 R003.1111;25702 P001.0364;26121 P001.0339;26242 P000.0314;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;27478 P001.0359;27578 P001.0321;27793 R003.1108;27894 P001.0322;28550 P001.0354;28616 P001.0323;29222 P001.0344;29300 P001.0324;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1844715) 67108864, degreeTerms% "05567 1;05569 -1;18100 -1;18318 -1;22247 -1;22417 -1;19120 -1;19279 -1;22980 -1;23099 -1;25645 -1;25702 -1;26121 -1;26242 -1;26297 -1;26353 -1;27071 -1;27149 -1;27625 -1;27668 -1;28680 -1;28746 -1;27951 -1;28002 -1;29376 -1;29454 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;30057 -1;30128 -1;30219 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05569 P000.0025;18100 P001.0361;18318 P000.0309;22247 P001.0337;22417 P000.0310;19120 P001.0351;19279 P000.0311;22980 P001.0338;23099 P000.0312;25645 R003.1111;25702 P001.0364;26121 P001.0339;26242 P000.0314;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;27625 R003.1112;27668 P001.0325;28680 P001.0345;28746 P001.0326;27951 R003.1110;28002 P001.0327;29376 P001.0346;29454 P001.0328;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3477189) 33554432, degreeTerms% "05567 1;05568 -1;24498 -1;24581 -1;24878 -1;24955 -1;24914 -1;25007 -1;27314 -1;27351 -1;27478 -1;27578 -1;27793 -1;27894 -1;28550 -1;28616 -1;29222 -1;29300 -1;27625 -1;27668 -1;28680 -1;28746 -1;27951 -1;28002 -1;29376 -1;29454 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;30057 -1;30128 -1;30219 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05568 P000.0025;24498 P001.0363;24581 P000.0317;24878 R003.1113;24955 P000.0318;24914 P001.0353;25007 P000.0319;27314 R003.1114;27351 P001.0320;27478 P001.0359;27578 P001.0321;27793 R003.1108;27894 P001.0322;28550 P001.0354;28616 P001.0323;29222 P001.0344;29300 P001.0324;27625 R003.1112;27668 P001.0325;28680 P001.0345;28746 P001.0326;27951 R003.1110;28002 P001.0327;29376 P001.0346;29454 P001.0328;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1900035) 67108864, degreeTerms% "02711 1;02716 -1;05580 -1;07677 -1;07807 -1;10578 -1;09644 -1;10654 -1;12914 -1;13768 -1;09945 -1;13120 -1;11188 -1;13951 -1;13476 -1;13982 -1;14850 -1;15100 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02716 P000.0000;05580 P000.0025;07677 P000.0026;07807 P000.0027;10578 P000.0028;09644 P000.0002;10654 P000.0004;12914 P000.0006;13768 P000.0008;09945 P000.0018;13120 P000.0020;11188 P000.0022;13951 P000.0024;13476 P000.0010;13982 P000.0012;14850 P000.0014;15100 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3834795) 67108864, degreeTerms% "02711 1;02715 -1;05663 -1;07677 -1;09723 -1;10578 -1;07832 -1;10654 -1;12977 -1;13768 -1;10040 -1;13120 -1;13577 -1;13951 -1;11212 -1;13982 -1;14865 -1;15100 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02715 P000.0000;05663 P000.0029;07677 P000.0026;09723 P000.0036;10578 P000.0028;07832 P000.0003;10654 P000.0004;12977 P000.0007;13768 P000.0008;10040 P000.0019;13120 P000.0020;13577 P000.0037;13951 P000.0024;11212 P000.0011;13982 P000.0012;14865 P000.0015;15100 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1936489) 67108864, degreeTerms% "02711 1;02714 -1;06289 -1;07807 -1;09723 -1;10578 -1;12524 -1;12914 -1;12977 -1;13768 -1;10351 -1;11188 -1;13577 -1;13951 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02714 P000.0000;06289 P000.0032;07807 P000.0027;09723 P000.0036;10578 P000.0028;12524 P000.0043;12914 P000.0006;12977 P000.0007;13768 P000.0008;10351 P000.0040;11188 P000.0022;13577 P000.0037;13951 P000.0024;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5418309) 67108864, degreeTerms% "02711 1;02713 -1;06218 -1;09644 -1;07832 -1;10654 -1;12524 -1;12914 -1;12977 -1;13768 -1;10284 -1;13476 -1;11212 -1;13982 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02713 P000.0000;06218 P000.0001;09644 P000.0002;07832 P000.0003;10654 P000.0004;12524 P000.0043;12914 P000.0006;12977 P000.0007;13768 P000.0008;10284 P000.0034;13476 P000.0010;11212 P000.0011;13982 P000.0012;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2045855) 33554432, degreeTerms% "02711 1;02712 -1;08330 -1;09945 -1;10040 -1;13120 -1;10351 -1;11188 -1;13577 -1;13951 -1;10284 -1;13476 -1;11212 -1;13982 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02712 P000.0000;08330 P000.0017;09945 P000.0018;10040 P000.0019;13120 P000.0020;10351 P000.0040;11188 P000.0022;13577 P000.0037;13951 P000.0024;10284 P000.0034;13476 P000.0010;11212 P000.0011;13982 P000.0012;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-119795) 33554432, degreeTerms% "05574 1;05580 -1;16359 -1;17147 -1;17183 -1;18762 -1;18257 -1;19161 -1;22371 -1;23039 -1;18321 -1;22416 -1;19278 -1;23097 -1;25701 -1;26245 -1;26352 -1;27150 -1;24582 -1;24957 -1;25006 -1;27352 -1;27581 -1;27897 -1;28617 -1;29301 -1;27667 -1;28745 -1;28001 -1;29453 -1;29783 -1;29969 -1;30056 -1;30220 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05580 P000.0025;16359 P000.0301;17147 P000.0302;17183 P000.0303;18762 P000.0304;18257 P000.0305;19161 P000.0306;22371 P000.0307;23039 P000.0308;18321 P000.0309;22416 P000.0310;19278 P000.0311;23097 P000.0312;25701 P001.0364;26245 P000.0314;26352 P000.0315;27150 P000.0316;24582 P000.0317;24957 P000.0318;25006 P000.0319;27352 P001.0320;27581 P001.0321;27897 P001.0322;28617 P001.0323;29301 P001.0324;27667 P001.0325;28745 P001.0326;28001 P001.0327;29453 P001.0328;29783 P001.0329;29969 P001.0330;30056 P001.0331;30220 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1680799) 67108864, degreeTerms% "05574 1;05579 -1;16923 -1;17147 -1;18649 -1;18762 -1;18998 -1;19161 -1;22930 -1;23039 -1;22246 -1;22416 -1;22978 -1;23097 -1;26124 -1;26245 -1;27072 -1;27150 -1;24880 -1;24957 -1;27317 -1;27352 -1;27796 -1;27897 -1;29223 -1;29301 -1;28679 -1;28745 -1;29375 -1;29453 -1;29923 -1;29969 -1;30129 -1;30220 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05579 P000.0025;16923 P001.0365;17147 P000.0302;18649 P001.0334;18762 P000.0304;18998 P001.0335;19161 P000.0306;22930 P001.0336;23039 P000.0308;22246 P001.0337;22416 P000.0310;22978 P001.0338;23097 P000.0312;26124 P001.0339;26245 P000.0314;27072 P001.0340;27150 P000.0316;24880 R003.1113;24957 P000.0318;27317 R003.1114;27352 P001.0320;27796 R003.1108;27897 P001.0322;29223 P001.0344;29301 P001.0324;28679 P001.0345;28745 P001.0326;29375 P001.0346;29453 P001.0328;29923 P001.0347;29969 P001.0330;30129 P001.0348;30220 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3824333) 67108864, degreeTerms% "05574 1;05578 -1;16951 -1;17183 -1;18649 -1;18762 -1;22195 -1;22371 -1;22930 -1;23039 -1;19119 -1;19278 -1;22978 -1;23097 -1;26296 -1;26352 -1;27072 -1;27150 -1;24913 -1;25006 -1;27317 -1;27352 -1;28551 -1;28617 -1;29223 -1;29301 -1;27950 -1;28001 -1;29375 -1;29453 -1;30013 -1;30056 -1;30129 -1;30220 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05578 P000.0025;16951 P001.0349;17183 P000.0303;18649 P001.0334;18762 P000.0304;22195 P001.0350;22371 P000.0307;22930 P001.0336;23039 P000.0308;19119 P001.0351;19278 P000.0311;22978 P001.0338;23097 P000.0312;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;24913 P001.0353;25006 P000.0319;27317 R003.1114;27352 P001.0320;28551 P001.0354;28617 P001.0323;29223 P001.0344;29301 P001.0324;27950 R003.1110;28001 P001.0327;29375 P001.0346;29453 P001.0328;30013 P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2485111) 67108864, degreeTerms% "05574 1;05577 -1;18023 -1;18257 -1;18998 -1;19161 -1;22195 -1;22371 -1;22930 -1;23039 -1;25644 -1;25701 -1;26124 -1;26245 -1;26296 -1;26352 -1;27072 -1;27150 -1;27481 -1;27581 -1;27796 -1;27897 -1;28551 -1;28617 -1;29223 -1;29301 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30056 -1;30129 -1;30220 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05577 P000.0025;18023 P001.0357;18257 P000.0305;18998 P001.0335;19161 P000.0306;22195 P001.0350;22371 P000.0307;22930 P001.0336;23039 P000.0308;25644 P001.0358;25701 P001.0364;26124 P001.0339;26245 P000.0314;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;27481 P001.0359;27581 P001.0321;27796 R003.1108;27897 P001.0322;28551 P001.0354;28617 P001.0323;29223 P001.0344;29301 P001.0324;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-410807) 33554432, degreeTerms% "05574 1;05576 -1;18103 -1;18321 -1;22246 -1;22416 -1;19119 -1;19278 -1;22978 -1;23097 -1;25644 -1;25701 -1;26124 -1;26245 -1;26296 -1;26352 -1;27072 -1;27150 -1;27624 -1;27667 -1;28679 -1;28745 -1;27950 -1;28001 -1;29375 -1;29453 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30056 -1;30129 -1;30220 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05576 P000.0025;18103 P001.0361;18321 P000.0309;22246 P001.0337;22416 P000.0310;19119 P001.0351;19278 P000.0311;22978 P001.0338;23097 P000.0312;25644 P001.0358;25701 P001.0364;26124 P001.0339;26245 P000.0314;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;27624 R003.1112;27667 P001.0325;28679 P001.0345;28745 P001.0326;27950 R003.1110;28001 P001.0327;29375 P001.0346;29453 P001.0328;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1720629) 33554432, degreeTerms% "05574 1;05575 -1;24499 -1;24582 -1;24880 -1;24957 -1;24913 -1;25006 -1;27317 -1;27352 -1;27481 -1;27581 -1;27796 -1;27897 -1;28551 -1;28617 -1;29223 -1;29301 -1;27624 -1;27667 -1;28679 -1;28745 -1;27950 -1;28001 -1;29375 -1;29453 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30056 -1;30129 -1;30220 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05575 P000.0025;24499 P001.0363;24582 P000.0317;24880 R003.1113;24957 P000.0318;24913 P001.0353;25006 P000.0319;27317 R003.1114;27352 P001.0320;27481 P001.0359;27581 P001.0321;27796 R003.1108;27897 P001.0322;28551 P001.0354;28617 P001.0323;29223 P001.0344;29301 P001.0324;27624 R003.1112;27667 P001.0325;28679 P001.0345;28745 P001.0326;27950 R003.1110;28001 P001.0327;29375 P001.0346;29453 P001.0328;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (370909) 33554432, degreeTerms% "02732 1;02737 -1;05587 -1;07684 -1;07754 -1;10585 -1;09672 -1;10689 -1;12934 -1;13775 -1;09805 -1;13061 -1;11081 -1;13900 -1;13603 -1;14042 -1;14786 -1;15107 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02737 P000.0000;05587 P000.0025;07684 P000.0026;07754 P000.0027;10585 P000.0028;09672 P000.0002;10689 P000.0004;12934 P000.0006;13775 P000.0008;09805 P000.0018;13061 P000.0020;11081 P000.0022;13900 P000.0024;13603 P000.0010;14042 P000.0012;14786 P000.0014;15107 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1057641) 67108864, degreeTerms% "02732 1;02736 -1;05670 -1;07684 -1;09737 -1;10585 -1;07864 -1;10689 -1;12989 -1;13775 -1;09984 -1;13061 -1;13525 -1;13900 -1;11246 -1;14042 -1;14873 -1;15107 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02736 P000.0000;05670 P000.0029;07684 P000.0026;09737 P000.0030;10585 P000.0028;07864 P000.0003;10689 P000.0004;12989 P000.0007;13775 P000.0008;09984 P000.0019;13061 P000.0020;13525 P000.0023;13900 P000.0024;11246 P000.0011;14042 P000.0012;14873 P000.0031;15107 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2073067) 67108864, degreeTerms% "02732 1;02735 -1;06366 -1;07754 -1;09737 -1;10585 -1;12572 -1;12934 -1;12989 -1;13775 -1;10357 -1;11081 -1;13525 -1;13900 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02735 P000.0000;06366 P000.0032;07754 P000.0027;09737 P000.0030;10585 P000.0028;12572 P000.0005;12934 P000.0006;12989 P000.0007;13775 P000.0008;10357 P000.0040;11081 P000.0022;13525 P000.0023;13900 P000.0024;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1764935) 67108864, degreeTerms% "02732 1;02734 -1;06400 -1;09672 -1;07864 -1;10689 -1;12572 -1;12934 -1;12989 -1;13775 -1;10376 -1;13603 -1;11246 -1;14042 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02734 P000.0000;06400 P000.0001;09672 P000.0002;07864 P000.0003;10689 P000.0004;12572 P000.0005;12934 P000.0006;12989 P000.0007;13775 P000.0008;10376 P000.0034;13603 P000.0010;11246 P000.0011;14042 P000.0012;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (334205) 33554432, degreeTerms% "02732 1;02733 -1;08232 -1;09805 -1;09984 -1;13061 -1;10357 -1;11081 -1;13525 -1;13900 -1;10376 -1;13603 -1;11246 -1;14042 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02733 P000.0000;08232 P000.0017;09805 P000.0018;09984 P000.0019;13061 P000.0020;10357 P000.0040;11081 P000.0022;13525 P000.0023;13900 P000.0024;10376 P000.0034;13603 P000.0010;11246 P000.0011;14042 P000.0012;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1045077) 67108864, degreeTerms% "05581 1;05587 -1;16360 -1;17148 -1;17173 -1;18763 -1;18261 -1;19170 -1;22374 -1;23040 -1;18298 -1;22404 -1;19259 -1;23087 -1;25705 -1;26246 -1;26337 -1;27151 -1;24584 -1;24965 -1;24996 -1;27353 -1;27589 -1;27906 -1;28618 -1;29302 -1;27654 -1;28730 -1;27986 -1;29436 -1;29784 -1;29970 -1;30042 -1;30221 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05587 P000.0025;16360 P000.0301;17148 P000.0302;17173 P000.0303;18763 P000.0304;18261 P000.0305;19170 P000.0306;22374 P000.0307;23040 P000.0308;18298 P000.0309;22404 P000.0310;19259 P000.0311;23087 P000.0312;25705 P001.0364;26246 P000.0314;26337 P000.0315;27151 P000.0316;24584 P000.0317;24965 P000.0318;24996 R003.1116;27353 R003.1117;27589 P001.0321;27906 P001.0322;28618 P001.0323;29302 P001.0324;27654 P001.0325;28730 P001.0326;27986 P001.0327;29436 P001.0328;29784 P001.0329;29970 P001.0330;30042 P001.0331;30221 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-62239) 67108864, degreeTerms% "05581 1;05586 -1;16924 -1;17148 -1;18650 -1;18763 -1;18999 -1;19170 -1;22931 -1;23040 -1;22235 -1;22404 -1;22965 -1;23087 -1;26125 -1;26246 -1;27073 -1;27151 -1;24881 -1;24965 -1;27318 -1;27353 -1;27804 -1;27906 -1;29224 -1;29302 -1;28664 -1;28730 -1;29358 -1;29436 -1;29924 -1;29970 -1;30130 -1;30221 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05586 P000.0025;16924 P001.0365;17148 P000.0302;18650 P001.0334;18763 P000.0304;18999 P001.0335;19170 P000.0306;22931 P001.0336;23040 P000.0308;22235 P001.0337;22404 P000.0310;22965 P001.0338;23087 P000.0312;26125 P001.0339;26246 P000.0314;27073 P001.0340;27151 P000.0316;24881 P001.0366;24965 P000.0318;27318 P001.0342;27353 R003.1117;27804 R003.1108;27906 P001.0322;29224 P001.0344;29302 P001.0324;28664 P001.0345;28730 P001.0326;29358 P001.0346;29436 P001.0328;29924 P001.0347;29970 P001.0330;30130 P001.0348;30221 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-256195) 16777216, degreeTerms% "05581 1;05585 -1;16941 -1;17173 -1;18650 -1;18763 -1;22198 -1;22374 -1;22931 -1;23040 -1;19098 -1;19259 -1;22965 -1;23087 -1;26282 -1;26337 -1;27073 -1;27151 -1;24903 -1;24996 -1;27318 -1;27353 -1;28552 -1;28618 -1;29224 -1;29302 -1;27934 -1;27986 -1;29358 -1;29436 -1;29999 -1;30042 -1;30130 -1;30221 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05585 P000.0025;16941 P001.0349;17173 P000.0303;18650 P001.0334;18763 P000.0304;22198 P001.0350;22374 P000.0307;22931 P001.0336;23040 P000.0308;19098 P001.0351;19259 P000.0311;22965 P001.0338;23087 P000.0312;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;24903 P001.0353;24996 R003.1116;27318 P001.0342;27353 R003.1117;28552 P001.0354;28618 P001.0323;29224 P001.0344;29302 P001.0324;27934 P001.0355;27986 P001.0327;29358 P001.0346;29436 P001.0328;29999 P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-42485) 16777216, degreeTerms% "05581 1;05584 -1;18034 -1;18261 -1;18999 -1;19170 -1;22198 -1;22374 -1;22931 -1;23040 -1;25647 -1;25705 -1;26125 -1;26246 -1;26282 -1;26337 -1;27073 -1;27151 -1;27489 -1;27589 -1;27804 -1;27906 -1;28552 -1;28618 -1;29224 -1;29302 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;30221 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05584 P000.0025;18034 P001.0357;18261 P000.0305;18999 P001.0335;19170 P000.0306;22198 P001.0350;22374 P000.0307;22931 P001.0336;23040 P000.0308;25647 P001.0358;25705 P001.0364;26125 P001.0339;26246 P000.0314;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;27489 P001.0359;27589 P001.0321;27804 R003.1108;27906 P001.0322;28552 P001.0354;28618 P001.0323;29224 P001.0344;29302 P001.0324;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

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

end EN.Certificate.ReplayDegreeRows.Rows05920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-107793) 67108864, degreeTerms% "05581 1;05583 -1;18083 -1;18298 -1;22235 -1;22404 -1;19098 -1;19259 -1;22965 -1;23087 -1;25647 -1;25705 -1;26125 -1;26246 -1;26282 -1;26337 -1;27073 -1;27151 -1;27610 -1;27654 -1;28664 -1;28730 -1;27934 -1;27986 -1;29358 -1;29436 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;30221 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05583 P000.0025;18083 P001.0361;18298 P000.0309;22235 P001.0337;22404 P000.0310;19098 P001.0351;19259 P000.0311;22965 P001.0338;23087 P000.0312;25647 P001.0358;25705 P001.0364;26125 P001.0339;26246 P000.0314;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;27610 P001.0362;27654 P001.0325;28664 P001.0345;28730 P001.0326;27934 P001.0355;27986 P001.0327;29358 P001.0346;29436 P001.0328;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-666931) 33554432, degreeTerms% "05581 1;05582 -1;24501 -1;24584 -1;24881 -1;24965 -1;24903 -1;24996 -1;27318 -1;27353 -1;27489 -1;27589 -1;27804 -1;27906 -1;28552 -1;28618 -1;29224 -1;29302 -1;27610 -1;27654 -1;28664 -1;28730 -1;27934 -1;27986 -1;29358 -1;29436 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;30221 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05582 P000.0025;24501 P001.0363;24584 P000.0317;24881 P001.0366;24965 P000.0318;24903 P001.0353;24996 R003.1116;27318 P001.0342;27353 R003.1117;27489 P001.0359;27589 P001.0321;27804 R003.1108;27906 P001.0322;28552 P001.0354;28618 P001.0323;29224 P001.0344;29302 P001.0324;27610 P001.0362;27654 P001.0325;28664 P001.0345;28730 P001.0326;27934 P001.0355;27986 P001.0327;29358 P001.0346;29436 P001.0328;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-372333) 16777216, degreeTerms% "05588 1;05594 -1;16361 -1;17150 -1;17175 -1;18764 -1;18263 -1;19171 -1;22375 -1;23041 -1;18302 -1;22407 -1;19262 -1;23089 -1;25707 -1;26247 -1;26339 -1;27152 -1;24573 -1;24959 -1;24997 -1;27354 -1;27583 -1;27899 -1;28619 -1;29303 -1;27656 -1;28732 -1;27988 -1;29438 -1;29785 -1;29971 -1;30044 -1;30222 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05594 P000.0025;16361 P000.0301;17150 P000.0302;17175 P000.0303;18764 P000.0304;18263 P000.0305;19171 P000.0306;22375 P000.0307;23041 P000.0308;18302 P000.0309;22407 P000.0310;19262 P000.0311;23089 P000.0312;25707 P001.0364;26247 P000.0314;26339 P000.0315;27152 P000.0316;24573 P000.0317;24959 P000.0318;24997 P000.0319;27354 P001.0320;27583 P001.0321;27899 P001.0322;28619 P001.0323;29303 P001.0324;27656 P001.0325;28732 P001.0326;27988 P001.0327;29438 P001.0328;29785 P001.0329;29971 P001.0330;30044 P001.0331;30222 P001.0332"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (751393) 67108864, degreeTerms% "05588 1;05593 -1;16925 -1;17150 -1;18651 -1;18764 -1;19000 -1;19171 -1;22932 -1;23041 -1;22237 -1;22407 -1;22967 -1;23089 -1;26126 -1;26247 -1;27074 -1;27152 -1;24875 -1;24959 -1;27311 -1;27354 -1;27798 -1;27899 -1;29225 -1;29303 -1;28666 -1;28732 -1;29360 -1;29438 -1;29925 -1;29971 -1;30131 -1;30222 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05593 P000.0025;16925 P001.0365;17150 P000.0302;18651 P001.0334;18764 P000.0304;19000 P001.0335;19171 P000.0306;22932 P001.0336;23041 P000.0308;22237 P001.0337;22407 P000.0310;22967 P001.0338;23089 P000.0312;26126 P001.0339;26247 P000.0314;27074 P001.0340;27152 P000.0316;24875 P001.0366;24959 P000.0318;27311 P001.0342;27354 P001.0320;27798 R003.1108;27899 P001.0322;29225 P001.0344;29303 P001.0324;28666 P001.0345;28732 P001.0326;29360 P001.0346;29438 P001.0328;29925 P001.0347;29971 P001.0330;30131 P001.0348;30222 P001.0332"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2222551) 67108864, degreeTerms% "05588 1;05592 -1;16943 -1;17175 -1;18651 -1;18764 -1;22199 -1;22375 -1;22932 -1;23041 -1;19101 -1;19262 -1;22967 -1;23089 -1;26285 -1;26339 -1;27074 -1;27152 -1;24896 -1;24997 -1;27311 -1;27354 -1;28553 -1;28619 -1;29225 -1;29303 -1;27936 -1;27988 -1;29360 -1;29438 -1;30001 -1;30044 -1;30131 -1;30222 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05592 P000.0025;16943 P001.0349;17175 P000.0303;18651 P001.0334;18764 P000.0304;22199 P001.0350;22375 P000.0307;22932 P001.0336;23041 P000.0308;19101 P001.0351;19262 P000.0311;22967 P001.0338;23089 P000.0312;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;24896 P001.0353;24997 P000.0319;27311 P001.0342;27354 P001.0320;28553 P001.0354;28619 P001.0323;29225 P001.0344;29303 P001.0324;27936 P001.0355;27988 P001.0327;29360 P001.0346;29438 P001.0328;30001 P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (60807) 16777216, degreeTerms% "05588 1;05591 -1;18035 -1;18263 -1;19000 -1;19171 -1;22199 -1;22375 -1;22932 -1;23041 -1;25649 -1;25707 -1;26126 -1;26247 -1;26285 -1;26339 -1;27074 -1;27152 -1;27483 -1;27583 -1;27798 -1;27899 -1;28553 -1;28619 -1;29225 -1;29303 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;30044 -1;30131 -1;30222 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05591 P000.0025;18035 P001.0357;18263 P000.0305;19000 P001.0335;19171 P000.0306;22199 P001.0350;22375 P000.0307;22932 P001.0336;23041 P000.0308;25649 P001.0358;25707 P001.0364;26126 P001.0339;26247 P000.0314;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;27483 P001.0359;27583 P001.0321;27798 R003.1108;27899 P001.0322;28553 P001.0354;28619 P001.0323;29225 P001.0344;29303 P001.0324;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1693913) 67108864, degreeTerms% "05588 1;05590 -1;18086 -1;18302 -1;22237 -1;22407 -1;19101 -1;19262 -1;22967 -1;23089 -1;25649 -1;25707 -1;26126 -1;26247 -1;26285 -1;26339 -1;27074 -1;27152 -1;27612 -1;27656 -1;28666 -1;28732 -1;27936 -1;27988 -1;29360 -1;29438 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;30044 -1;30131 -1;30222 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05590 P000.0025;18086 P001.0361;18302 P000.0309;22237 P001.0337;22407 P000.0310;19101 P001.0351;19262 P000.0311;22967 P001.0338;23089 P000.0312;25649 P001.0358;25707 P001.0364;26126 P001.0339;26247 P000.0314;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;27612 P001.0362;27656 P001.0325;28666 P001.0345;28732 P001.0326;27936 P001.0355;27988 P001.0327;29360 P001.0346;29438 P001.0328;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-118729) 33554432, degreeTerms% "05588 1;05589 -1;24490 -1;24573 -1;24875 -1;24959 -1;24896 -1;24997 -1;27311 -1;27354 -1;27483 -1;27583 -1;27798 -1;27899 -1;28553 -1;28619 -1;29225 -1;29303 -1;27612 -1;27656 -1;28666 -1;28732 -1;27936 -1;27988 -1;29360 -1;29438 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;30044 -1;30131 -1;30222 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05589 P000.0025;24490 P001.0363;24573 P000.0317;24875 P001.0366;24959 P000.0318;24896 P001.0353;24997 P000.0319;27311 P001.0342;27354 P001.0320;27483 P001.0359;27583 P001.0321;27798 R003.1108;27899 P001.0322;28553 P001.0354;28619 P001.0323;29225 P001.0344;29303 P001.0324;27612 P001.0362;27656 P001.0325;28666 P001.0345;28732 P001.0326;27936 P001.0355;27988 P001.0327;29360 P001.0346;29438 P001.0328;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1027521) 33554432, degreeTerms% "02685 1;02689 -1;05601 -1;07670 -1;07767 -1;10592 -1;09698 -1;10563 -1;12940 -1;13746 -1;09847 -1;13081 -1;11101 -1;13913 -1;13589 -1;13962 -1;14811 -1;15092 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02689 P000.0000;05601 P000.0029;07670 P000.0026;09698 P000.0036;10563 P000.0028;07767 P000.0003;10592 P000.0004;12940 P000.0007;13746 P000.0008;09847 P000.0019;13081 P000.0039;13589 P000.0023;13962 P000.0024;11101 P000.0011;13913 P000.0012;14811 P000.0015;15092 P000.0016"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (89009) 67108864, degreeTerms% "02685 1;02694 -1;05572 -1;07670 -1;09663 -1;10592 -1;07819 -1;10563 -1;12906 -1;13746 -1;09921 -1;13081 -1;13489 -1;13913 -1;11192 -1;13962 -1;14854 -1;15092 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02694 P000.0000;05572 P000.0025;07670 P000.0026;07819 P000.0027;10563 P000.0028;09663 P000.0002;10592 P000.0004;12906 P000.0006;13746 P000.0008;09921 P000.0018;13081 P000.0039;11192 P000.0022;13962 P000.0024;13489 P000.0010;13913 P000.0012;14854 P000.0014;15092 P000.0016"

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-413713) 33554432, degreeTerms% "02685 1;02687 -1;06240 -1;07767 -1;09663 -1;10592 -1;12564 -1;12940 -1;12906 -1;13746 -1;10291 -1;11101 -1;13489 -1;13913 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02687 P000.0000;06240 P000.0001;09663 P000.0002;07767 P000.0003;10592 P000.0004;12564 P000.0005;12906 P000.0006;12940 P000.0007;13746 P000.0008;10291 P000.0034;13489 P000.0010;11101 P000.0011;13913 P000.0012;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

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

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3347219) 67108864, degreeTerms% "02685 1;02688 -1;06393 -1;09698 -1;07819 -1;10563 -1;12564 -1;12940 -1;12906 -1;13746 -1;10395 -1;13589 -1;11192 -1;13962 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02688 P000.0000;06393 P000.0032;07819 P000.0027;09698 P000.0036;10563 P000.0028;12564 P000.0005;12906 P000.0006;12940 P000.0007;13746 P000.0008;10395 P000.0040;11192 P000.0022;13589 P000.0023;13962 P000.0024;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6760493) 67108864, degreeTerms% "02685 1;02686 -1;08265 -1;09847 -1;09921 -1;13081 -1;10291 -1;11101 -1;13489 -1;13913 -1;10395 -1;13589 -1;11192 -1;13962 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02686 P000.0000;08265 P000.0042;09921 P000.0018;09847 P000.0019;13081 P000.0039;10395 P000.0040;11192 P000.0022;13589 P000.0023;13962 P000.0024;10291 P000.0034;13489 P000.0010;11101 P000.0011;13913 P000.0012;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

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

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (2226547) 67108864, degreeTerms% "05595 1;05601 -1;16362 -1;17151 -1;17176 -1;18765 -1;18266 -1;19173 -1;22376 -1;23043 -1;18305 -1;22408 -1;19263 -1;23090 -1;25711 -1;26249 -1;26343 -1;27157 -1;24585 -1;24967 -1;25000 -1;27358 -1;27590 -1;27908 -1;28623 -1;29308 -1;27659 -1;28736 -1;27992 -1;29443 -1;29789 -1;29974 -1;30048 -1;30223 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05601 P000.0025;16362 P000.0301;17151 P000.0302;17176 P000.0303;18765 P000.0304;18266 P000.0305;19173 P000.0306;22376 P000.0307;23043 P000.0308;18305 P000.0309;22408 P000.0310;19263 P000.0311;23090 P000.0312;25711 P001.0364;26249 P000.0314;26343 P000.0315;27157 P000.0316;24585 P000.0317;24967 P000.0318;25000 R003.1116;27358 R003.1117;27590 P001.0321;27908 P001.0322;28623 P001.0323;29308 P001.0324;27659 P001.0325;28736 P001.0326;27992 P001.0327;29443 P001.0328;29789 P001.0329;29974 P001.0330;30048 P001.0331;30223 P001.0332"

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (896867) 67108864, degreeTerms% "05595 1;05600 -1;16921 -1;17151 -1;18652 -1;18765 -1;19001 -1;19173 -1;22933 -1;23043 -1;22238 -1;22408 -1;22968 -1;23090 -1;26128 -1;26249 -1;27079 -1;27157 -1;24878 -1;24967 -1;27319 -1;27358 -1;27800 -1;27908 -1;29230 -1;29308 -1;28670 -1;28736 -1;29365 -1;29443 -1;29928 -1;29974 -1;30132 -1;30223 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05600 P000.0025;16921 P001.0333;17151 P000.0302;18652 P001.0334;18765 P000.0304;19001 P001.0335;19173 P000.0306;22933 P001.0336;23043 P000.0308;22238 P001.0337;22408 P000.0310;22968 P001.0338;23090 P000.0312;26128 P001.0339;26249 P000.0314;27079 P001.0340;27157 P000.0316;24878 R003.1115;24967 P000.0318;27319 P001.0342;27358 R003.1117;27800 P001.0343;27908 P001.0322;29230 P001.0344;29308 P001.0324;28670 P001.0345;28736 P001.0326;29365 P001.0346;29443 P001.0328;29928 P001.0347;29974 P001.0330;30132 P001.0348;30223 P001.0332"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2346037) 67108864, degreeTerms% "05595 1;05599 -1;16944 -1;17176 -1;18652 -1;18765 -1;22200 -1;22376 -1;22933 -1;23043 -1;19102 -1;19263 -1;22968 -1;23090 -1;26287 -1;26343 -1;27079 -1;27157 -1;24905 -1;25000 -1;27319 -1;27358 -1;28557 -1;28623 -1;29230 -1;29308 -1;27939 -1;27992 -1;29365 -1;29443 -1;30005 -1;30048 -1;30132 -1;30223 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05599 P000.0025;16944 P001.0349;17176 P000.0303;18652 P001.0334;18765 P000.0304;22200 P001.0350;22376 P000.0307;22933 P001.0336;23043 P000.0308;19102 P001.0351;19263 P000.0311;22968 P001.0338;23090 P000.0312;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;24905 P001.0353;25000 R003.1116;27319 P001.0342;27358 R003.1117;28557 P001.0354;28623 P001.0323;29230 P001.0344;29308 P001.0324;27939 P001.0355;27992 P001.0327;29365 P001.0346;29443 P001.0328;30005 P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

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

end EN.Certificate.ReplayDegreeRows.Rows05936
end
