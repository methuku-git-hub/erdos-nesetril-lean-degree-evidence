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
namespace EN.Certificate.ReplayDegreeRows.Rows05952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3553431) 67108864, degreeTerms% "05595 1;05598 -1;18038 -1;18266 -1;19001 -1;19173 -1;22200 -1;22376 -1;22933 -1;23043 -1;25654 -1;25711 -1;26128 -1;26249 -1;26287 -1;26343 -1;27079 -1;27157 -1;27490 -1;27590 -1;27800 -1;27908 -1;28557 -1;28623 -1;29230 -1;29308 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30048 -1;30132 -1;30223 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05598 P000.0025;18038 P001.0357;18266 P000.0305;19001 P001.0335;19173 P000.0306;22200 P001.0350;22376 P000.0307;22933 P001.0336;23043 P000.0308;25654 P001.0358;25711 P001.0364;26128 P001.0339;26249 P000.0314;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;27490 P001.0359;27590 P001.0321;27800 P001.0343;27908 P001.0322;28557 P001.0354;28623 P001.0323;29230 P001.0344;29308 P001.0324;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5464175) 67108864, degreeTerms% "05595 1;05597 -1;18089 -1;18305 -1;22238 -1;22408 -1;19102 -1;19263 -1;22968 -1;23090 -1;25654 -1;25711 -1;26128 -1;26249 -1;26287 -1;26343 -1;27079 -1;27157 -1;27614 -1;27659 -1;28670 -1;28736 -1;27939 -1;27992 -1;29365 -1;29443 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30048 -1;30132 -1;30223 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05597 P000.0025;18089 P001.0361;18305 P000.0309;22238 P001.0337;22408 P000.0310;19102 P001.0351;19263 P000.0311;22968 P001.0338;23090 P000.0312;25654 P001.0358;25711 P001.0364;26128 P001.0339;26249 P000.0314;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;27614 P001.0362;27659 P001.0325;28670 P001.0345;28736 P001.0326;27939 P001.0355;27992 P001.0327;29365 P001.0346;29443 P001.0328;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-808955) 33554432, degreeTerms% "05595 1;05596 -1;24502 -1;24585 -1;24878 -1;24967 -1;24905 -1;25000 -1;27319 -1;27358 -1;27490 -1;27590 -1;27800 -1;27908 -1;28557 -1;28623 -1;29230 -1;29308 -1;27614 -1;27659 -1;28670 -1;28736 -1;27939 -1;27992 -1;29365 -1;29443 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30048 -1;30132 -1;30223 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05596 P000.0025;24502 P001.0363;24585 P000.0317;24878 R003.1115;24967 P000.0318;24905 P001.0353;25000 R003.1116;27319 P001.0342;27358 R003.1117;27490 P001.0359;27590 P001.0321;27800 P001.0343;27908 P001.0322;28557 P001.0354;28623 P001.0323;29230 P001.0344;29308 P001.0324;27614 P001.0362;27659 P001.0325;28670 P001.0345;28736 P001.0326;27939 P001.0355;27992 P001.0327;29365 P001.0346;29443 P001.0328;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (98175) 67108864, degreeTerms% "02745 1;02749 -1;05608 -1;07695 -1;07780 -1;10606 -1;09705 -1;10605 -1;12946 -1;13780 -1;09833 -1;13093 -1;11114 -1;13932 -1;13556 -1;13930 -1;14825 -1;15112 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02749 P000.0000;05608 P000.0029;07695 P000.0026;09705 P000.0036;10605 P000.0028;07780 P000.0003;10606 P000.0004;12946 P000.0007;13780 P000.0008;09833 P000.0019;13093 P000.0020;13556 P000.0023;13930 P000.0024;11114 P000.0011;13932 P000.0012;14825 P000.0015;15112 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (347975) 67108864, degreeTerms% "02745 1;02750 -1;05607 -1;07695 -1;09703 -1;10606 -1;07778 -1;10605 -1;12945 -1;13780 -1;09830 -1;13093 -1;13558 -1;13932 -1;11111 -1;13930 -1;14822 -1;15112 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02750 P000.0000;05607 P000.0025;07695 P000.0026;07778 P000.0027;10605 P000.0028;09703 P000.0002;10606 P000.0004;12945 P000.0006;13780 P000.0008;09830 P000.0018;13093 P000.0020;11111 P000.0022;13930 P000.0024;13558 P000.0045;13932 P000.0012;14822 P000.0014;15112 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (197563) 8388608, degreeTerms% "02745 1;02747 -1;06380 -1;07780 -1;09703 -1;10606 -1;12577 -1;12946 -1;12945 -1;13780 -1;10363 -1;11114 -1;13558 -1;13932 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02747 P000.0000;06380 P000.0001;09703 P000.0002;07780 P000.0003;10606 P000.0004;12577 P000.0005;12945 P000.0006;12946 P000.0007;13780 P000.0008;10363 P000.0034;13558 P000.0045;11114 P000.0011;13932 P000.0012;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2279349) 67108864, degreeTerms% "02745 1;02748 -1;06379 -1;09705 -1;07778 -1;10605 -1;12577 -1;12946 -1;12945 -1;13780 -1;10362 -1;13556 -1;11111 -1;13930 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02748 P000.0000;06379 P000.0032;07778 P000.0027;09705 P000.0036;10605 P000.0028;12577 P000.0005;12945 P000.0006;12946 P000.0007;13780 P000.0008;10362 P000.0040;11111 P000.0022;13556 P000.0023;13930 P000.0024;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-549193) 33554432, degreeTerms% "02745 1;02746 -1;08237 -1;09833 -1;09830 -1;13093 -1;10363 -1;11114 -1;13558 -1;13932 -1;10362 -1;13556 -1;11111 -1;13930 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02746 P000.0000;08237 P000.0017;09830 P000.0018;09833 P000.0019;13093 P000.0020;10362 P000.0040;11111 P000.0022;13556 P000.0023;13930 P000.0024;10363 P000.0034;13558 P000.0045;11114 P000.0011;13932 P000.0012;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (110051) 16777216, degreeTerms% "05602 1;05608 -1;16363 -1;17152 -1;17178 -1;18767 -1;18267 -1;19174 -1;22377 -1;23044 -1;18303 -1;22410 -1;19265 -1;23093 -1;25710 -1;26250 -1;26345 -1;27158 -1;24586 -1;24968 -1;25003 -1;27359 -1;27591 -1;27909 -1;28624 -1;29309 -1;27661 -1;28738 -1;27994 -1;29445 -1;29790 -1;29975 -1;30050 -1;30224 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05608 P000.0025;16363 P000.0301;17152 P000.0302;17178 P000.0303;18767 P000.0304;18267 P000.0305;19174 P000.0306;22377 P000.0307;23044 P000.0308;18303 P000.0309;22410 P000.0310;19265 P000.0311;23093 P000.0312;25710 P001.0364;26250 P000.0314;26345 P000.0315;27158 P000.0316;24586 P000.0317;24968 P000.0318;25003 R003.1116;27359 R003.1117;27591 P001.0321;27909 P001.0322;28624 P001.0323;29309 P001.0324;27661 P001.0325;28738 P001.0326;27994 P001.0327;29445 P001.0328;29790 P001.0329;29975 P001.0330;30050 P001.0331;30224 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1010869) 67108864, degreeTerms% "05602 1;05607 -1;16926 -1;17152 -1;18654 -1;18767 -1;19002 -1;19174 -1;22934 -1;23044 -1;22240 -1;22410 -1;22972 -1;23093 -1;26129 -1;26250 -1;27080 -1;27158 -1;24882 -1;24968 -1;27320 -1;27359 -1;27805 -1;27909 -1;29231 -1;29309 -1;28672 -1;28738 -1;29367 -1;29445 -1;29929 -1;29975 -1;30133 -1;30224 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05607 P000.0025;16926 P001.0365;17152 P000.0302;18654 P001.0334;18767 P000.0304;19002 P001.0335;19174 P000.0306;22934 P001.0336;23044 P000.0308;22240 P001.0337;22410 P000.0310;22972 P001.0338;23093 P000.0312;26129 P001.0339;26250 P000.0314;27080 P001.0340;27158 P000.0316;24882 P001.0366;24968 P000.0318;27320 P001.0342;27359 R003.1117;27805 R003.1108;27909 P001.0322;29231 P001.0344;29309 P001.0324;28672 P001.0345;28738 P001.0326;29367 P001.0346;29445 P001.0328;29929 P001.0347;29975 P001.0330;30133 P001.0348;30224 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (284295) 33554432, degreeTerms% "05602 1;05606 -1;16947 -1;17178 -1;18654 -1;18767 -1;22201 -1;22377 -1;22934 -1;23044 -1;19105 -1;19265 -1;22972 -1;23093 -1;26291 -1;26345 -1;27080 -1;27158 -1;24908 -1;25003 -1;27320 -1;27359 -1;28558 -1;28624 -1;29231 -1;29309 -1;27943 -1;27994 -1;29367 -1;29445 -1;30007 -1;30050 -1;30133 -1;30224 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05606 P000.0025;16947 P001.0349;17178 P000.0303;18654 P001.0334;18767 P000.0304;22201 P001.0350;22377 P000.0307;22934 P001.0336;23044 P000.0308;19105 P001.0351;19265 P000.0311;22972 P001.0338;23093 P000.0312;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;24908 P001.0353;25003 R003.1116;27320 P001.0342;27359 R003.1117;28558 P001.0354;28624 P001.0323;29231 P001.0344;29309 P001.0324;27943 P001.0355;27994 P001.0327;29367 P001.0346;29445 P001.0328;30007 P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (43335) 8388608, degreeTerms% "05602 1;05605 -1;18039 -1;18267 -1;19002 -1;19174 -1;22201 -1;22377 -1;22934 -1;23044 -1;25652 -1;25710 -1;26129 -1;26250 -1;26291 -1;26345 -1;27080 -1;27158 -1;27491 -1;27591 -1;27805 -1;27909 -1;28558 -1;28624 -1;29231 -1;29309 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;30050 -1;30133 -1;30224 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05605 P000.0025;18039 P001.0357;18267 P000.0305;19002 P001.0335;19174 P000.0306;22201 P001.0350;22377 P000.0307;22934 P001.0336;23044 P000.0308;25652 P001.0358;25710 P001.0364;26129 P001.0339;26250 P000.0314;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;27491 P001.0359;27591 P001.0321;27805 R003.1108;27909 P001.0322;28558 P001.0354;28624 P001.0323;29231 P001.0344;29309 P001.0324;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2285897) 67108864, degreeTerms% "05602 1;05604 -1;18087 -1;18303 -1;22240 -1;22410 -1;19105 -1;19265 -1;22972 -1;23093 -1;25652 -1;25710 -1;26129 -1;26250 -1;26291 -1;26345 -1;27080 -1;27158 -1;27618 -1;27661 -1;28672 -1;28738 -1;27943 -1;27994 -1;29367 -1;29445 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;30050 -1;30133 -1;30224 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05604 P000.0025;18087 P001.0361;18303 P000.0309;22240 P001.0337;22410 P000.0310;19105 P001.0351;19265 P000.0311;22972 P001.0338;23093 P000.0312;25652 P001.0358;25710 P001.0364;26129 P001.0339;26250 P000.0314;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;27618 P001.0362;27661 P001.0325;28672 P001.0345;28738 P001.0326;27943 P001.0355;27994 P001.0327;29367 P001.0346;29445 P001.0328;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1923979) 67108864, degreeTerms% "05602 1;05603 -1;24503 -1;24586 -1;24882 -1;24968 -1;24908 -1;25003 -1;27320 -1;27359 -1;27491 -1;27591 -1;27805 -1;27909 -1;28558 -1;28624 -1;29231 -1;29309 -1;27618 -1;27661 -1;28672 -1;28738 -1;27943 -1;27994 -1;29367 -1;29445 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;30050 -1;30133 -1;30224 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05603 P000.0025;24503 P001.0363;24586 P000.0317;24882 P001.0366;24968 P000.0318;24908 P001.0353;25003 R003.1116;27320 P001.0342;27359 R003.1117;27491 P001.0359;27591 P001.0321;27805 R003.1108;27909 P001.0322;28558 P001.0354;28624 P001.0323;29231 P001.0344;29309 P001.0324;27618 P001.0362;27661 P001.0325;28672 P001.0345;28738 P001.0326;27943 P001.0355;27994 P001.0327;29367 P001.0346;29445 P001.0328;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2834187) 67108864, degreeTerms% "02766 1;02771 -1;05615 -1;07706 -1;07774 -1;10620 -1;09684 -1;10703 -1;12953 -1;13801 -1;09854 -1;13088 -1;11107 -1;13919 -1;13582 -1;14022 -1;14818 -1;15119 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02771 P000.0000;05615 P000.0025;07706 P000.0026;07774 P000.0027;10620 P000.0028;09684 P000.0002;10703 P000.0004;12953 P000.0006;13801 P000.0008;09854 P000.0018;13088 P000.0020;11107 P000.0022;13919 P000.0024;13582 P000.0010;14022 P000.0012;14818 P000.0014;15119 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5080679) 67108864, degreeTerms% "02766 1;02770 -1;05677 -1;07706 -1;09729 -1;10620 -1;07858 -1;10703 -1;12996 -1;13801 -1;10005 -1;13088 -1;13544 -1;13919 -1;11239 -1;14022 -1;14878 -1;15119 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02770 P000.0000;05677 P000.0029;07706 P000.0026;09729 P000.0036;10620 P000.0028;07858 P000.0003;10703 P000.0004;12996 P000.0007;13801 P000.0008;10005 P000.0019;13088 P000.0020;13544 P000.0023;13919 P000.0024;11239 P000.0011;14022 P000.0012;14878 P000.0015;15119 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4313989) 67108864, degreeTerms% "02766 1;02769 -1;06282 -1;07774 -1;09729 -1;10620 -1;12542 -1;12953 -1;12996 -1;13801 -1;10323 -1;11107 -1;13544 -1;13919 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02769 P000.0000;06282 P000.0032;07774 P000.0027;09729 P000.0036;10620 P000.0028;12542 P000.0046;12953 P000.0006;12996 P000.0007;13801 P000.0008;10323 P000.0040;11107 P000.0022;13544 P000.0023;13919 P000.0024;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1032773) 16777216, degreeTerms% "02766 1;02768 -1;06295 -1;09684 -1;07858 -1;10703 -1;12542 -1;12953 -1;12996 -1;13801 -1;10329 -1;13582 -1;11239 -1;14022 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02768 P000.0000;06295 P000.0001;09684 P000.0002;07858 P000.0003;10703 P000.0004;12542 P000.0046;12953 P000.0006;12996 P000.0007;13801 P000.0008;10329 P000.0034;13582 P000.0010;11239 P000.0011;14022 P000.0012;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-8475251) 67108864, degreeTerms% "02766 1;02767 -1;08272 -1;09854 -1;10005 -1;13088 -1;10323 -1;11107 -1;13544 -1;13919 -1;10329 -1;13582 -1;11239 -1;14022 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02767 P000.0000;08272 P000.0017;09854 P000.0018;10005 P000.0019;13088 P000.0020;10323 P000.0040;11107 P000.0022;13544 P000.0023;13919 P000.0024;10329 P000.0034;13582 P000.0010;11239 P000.0011;14022 P000.0012;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-653477) 33554432, degreeTerms% "05609 1;05615 -1;16364 -1;17154 -1;17177 -1;18769 -1;18264 -1;19176 -1;22378 -1;23047 -1;18306 -1;22409 -1;19264 -1;23091 -1;25709 -1;26253 -1;26344 -1;27159 -1;24587 -1;24970 -1;25001 -1;27360 -1;27594 -1;27912 -1;28625 -1;29310 -1;27660 -1;28737 -1;27993 -1;29444 -1;29791 -1;29976 -1;30049 -1;30225 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05615 P000.0025;16364 P000.0301;17154 P000.0302;17177 P000.0303;18769 P000.0304;18264 P000.0305;19176 P000.0306;22378 P000.0307;23047 P000.0308;18306 P000.0309;22409 P000.0310;19264 P000.0311;23091 P000.0312;25709 P001.0364;26253 P000.0314;26344 P000.0315;27159 P000.0316;24587 P000.0317;24970 P000.0318;25001 R003.1116;27360 R003.1117;27594 P001.0321;27912 P001.0322;28625 P001.0323;29310 P001.0324;27660 P001.0325;28737 P001.0326;27993 P001.0327;29444 P001.0328;29791 P001.0329;29976 P001.0330;30049 P001.0331;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1755743) 67108864, degreeTerms% "05609 1;05614 -1;16928 -1;17154 -1;18656 -1;18769 -1;19003 -1;19176 -1;22936 -1;23047 -1;22239 -1;22409 -1;22970 -1;23091 -1;26132 -1;26253 -1;27081 -1;27159 -1;24883 -1;24970 -1;27322 -1;27360 -1;27808 -1;27912 -1;29232 -1;29310 -1;28671 -1;28737 -1;29366 -1;29444 -1;29930 -1;29976 -1;30134 -1;30225 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05614 P000.0025;16928 P001.0365;17154 P000.0302;18656 P001.0334;18769 P000.0304;19003 P001.0335;19176 P000.0306;22936 P001.0336;23047 P000.0308;22239 P001.0337;22409 P000.0310;22970 P001.0338;23091 P000.0312;26132 P001.0339;26253 P000.0314;27081 P001.0340;27159 P000.0316;24883 P001.0366;24970 P000.0318;27322 P001.0342;27360 R003.1117;27808 R003.1108;27912 P001.0322;29232 P001.0344;29310 P001.0324;28671 P001.0345;28737 P001.0326;29366 P001.0346;29444 P001.0328;29930 P001.0347;29976 P001.0330;30134 P001.0348;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3237775) 67108864, degreeTerms% "05609 1;05613 -1;16945 -1;17177 -1;18656 -1;18769 -1;22202 -1;22378 -1;22936 -1;23047 -1;19104 -1;19264 -1;22970 -1;23091 -1;26288 -1;26344 -1;27081 -1;27159 -1;24907 -1;25001 -1;27322 -1;27360 -1;28559 -1;28625 -1;29232 -1;29310 -1;27940 -1;27993 -1;29366 -1;29444 -1;30006 -1;30049 -1;30134 -1;30225 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05613 P000.0025;16945 P001.0349;17177 P000.0303;18656 P001.0334;18769 P000.0304;22202 P001.0350;22378 P000.0307;22936 P001.0336;23047 P000.0308;19104 P001.0351;19264 P000.0311;22970 P001.0338;23091 P000.0312;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;24907 P001.0353;25001 R003.1116;27322 P001.0342;27360 R003.1117;28559 P001.0354;28625 P001.0323;29232 P001.0344;29310 P001.0324;27940 P001.0355;27993 P001.0327;29366 P001.0346;29444 P001.0328;30006 P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (957621) 33554432, degreeTerms% "05609 1;05612 -1;18036 -1;18264 -1;19003 -1;19176 -1;22202 -1;22378 -1;22936 -1;23047 -1;25650 -1;25709 -1;26132 -1;26253 -1;26288 -1;26344 -1;27081 -1;27159 -1;27494 -1;27594 -1;27808 -1;27912 -1;28559 -1;28625 -1;29232 -1;29310 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;30049 -1;30134 -1;30225 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05612 P000.0025;18036 P001.0357;18264 P000.0305;19003 P001.0335;19176 P000.0306;22202 P001.0350;22378 P000.0307;22936 P001.0336;23047 P000.0308;25650 P001.0358;25709 P001.0364;26132 P001.0339;26253 P000.0314;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;27494 P001.0359;27594 P001.0321;27808 R003.1108;27912 P001.0322;28559 P001.0354;28625 P001.0323;29232 P001.0344;29310 P001.0324;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2576523) 67108864, degreeTerms% "05609 1;05611 -1;18090 -1;18306 -1;22239 -1;22409 -1;19104 -1;19264 -1;22970 -1;23091 -1;25650 -1;25709 -1;26132 -1;26253 -1;26288 -1;26344 -1;27081 -1;27159 -1;27615 -1;27660 -1;28671 -1;28737 -1;27940 -1;27993 -1;29366 -1;29444 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;30049 -1;30134 -1;30225 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05611 P000.0025;18090 P001.0361;18306 P000.0309;22239 P001.0337;22409 P000.0310;19104 P001.0351;19264 P000.0311;22970 P001.0338;23091 P000.0312;25650 P001.0358;25709 P001.0364;26132 P001.0339;26253 P000.0314;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;27615 P001.0362;27660 P001.0325;28671 P001.0345;28737 P001.0326;27940 P001.0355;27993 P001.0327;29366 P001.0346;29444 P001.0328;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-16345) 2097152, degreeTerms% "05609 1;05610 -1;24504 -1;24587 -1;24883 -1;24970 -1;24907 -1;25001 -1;27322 -1;27360 -1;27494 -1;27594 -1;27808 -1;27912 -1;28559 -1;28625 -1;29232 -1;29310 -1;27615 -1;27660 -1;28671 -1;28737 -1;27940 -1;27993 -1;29366 -1;29444 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;30049 -1;30134 -1;30225 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05610 P000.0025;24504 P001.0363;24587 P000.0317;24883 P001.0366;24970 P000.0318;24907 P001.0353;25001 R003.1116;27322 P001.0342;27360 R003.1117;27494 P001.0359;27594 P001.0321;27808 R003.1108;27912 P001.0322;28559 P001.0354;28625 P001.0323;29232 P001.0344;29310 P001.0324;27615 P001.0362;27660 P001.0325;28671 P001.0345;28737 P001.0326;27940 P001.0355;27993 P001.0327;29366 P001.0346;29444 P001.0328;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (426541) 67108864, degreeTerms% "05616 1;05622 -1;16365 -1;17155 -1;17186 -1;18770 -1;18268 -1;19177 -1;22380 -1;23048 -1;18328 -1;22419 -1;19280 -1;23100 -1;25713 -1;26254 -1;26354 -1;27160 -1;24570 -1;24958 -1;24996 -1;27353 -1;27582 -1;27898 -1;28626 -1;29311 -1;27669 -1;28747 -1;28003 -1;29455 -1;29792 -1;29977 -1;30058 -1;30226 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05622 P000.0025;16365 P000.0301;17155 P000.0302;17186 P000.0303;18770 P000.0304;18268 R003.1107;19177 P000.0306;22380 P000.0307;23048 P000.0308;18328 P000.0309;22419 P000.0310;19280 P000.0311;23100 P000.0312;25713 P000.0313;26254 P000.0314;26354 P000.0315;27160 P000.0316;24570 P000.0317;24958 P000.0318;24996 P000.0319;27353 P001.0320;27582 P001.0321;27898 P001.0322;28626 P001.0323;29311 P001.0324;27669 P001.0325;28747 P001.0326;28003 P001.0327;29455 P001.0328;29792 P001.0329;29977 P001.0330;30058 P001.0331;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3112327) 67108864, degreeTerms% "05616 1;05621 -1;16929 -1;17155 -1;18657 -1;18770 -1;19004 -1;19177 -1;22937 -1;23048 -1;22250 -1;22419 -1;22982 -1;23100 -1;26133 -1;26254 -1;27082 -1;27160 -1;24873 -1;24958 -1;27309 -1;27353 -1;27797 -1;27898 -1;29233 -1;29311 -1;28681 -1;28747 -1;29377 -1;29455 -1;29931 -1;29977 -1;30135 -1;30226 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05621 P000.0025;16929 P001.0365;17155 P000.0302;18657 P001.0334;18770 P000.0304;19004 P001.0335;19177 P000.0306;22937 P001.0336;23048 P000.0308;22250 P001.0337;22419 P000.0310;22982 P001.0338;23100 P000.0312;26133 P001.0339;26254 P000.0314;27082 P001.0340;27160 P000.0316;24873 P001.0366;24958 P000.0318;27309 P001.0342;27353 P001.0320;27797 R003.1108;27898 P001.0322;29233 P001.0344;29311 P001.0324;28681 P001.0345;28747 P001.0326;29377 P001.0346;29455 P001.0328;29931 P001.0347;29977 P001.0330;30135 P001.0348;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-344357) 16777216, degreeTerms% "05616 1;05620 -1;16954 -1;17186 -1;18657 -1;18770 -1;22205 -1;22380 -1;22937 -1;23048 -1;19122 -1;19280 -1;22982 -1;23100 -1;26298 -1;26354 -1;27082 -1;27160 -1;24895 -1;24996 -1;27309 -1;27353 -1;28560 -1;28626 -1;29233 -1;29311 -1;27944 -1;28003 -1;29377 -1;29455 -1;30015 -1;30058 -1;30135 -1;30226 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05620 P000.0025;16954 P001.0349;17186 P000.0303;18657 P001.0334;18770 P000.0304;22205 P001.0350;22380 P000.0307;22937 P001.0336;23048 P000.0308;19122 P001.0351;19280 P000.0311;22982 P001.0338;23100 P000.0312;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;24895 P001.0353;24996 P000.0319;27309 P001.0342;27353 P001.0320;28560 P001.0354;28626 P001.0323;29233 P001.0344;29311 P001.0324;27944 P001.0355;28003 P001.0327;29377 P001.0346;29455 P001.0328;30015 P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1069651) 16777216, degreeTerms% "05616 1;05619 -1;18040 -1;18268 -1;19004 -1;19177 -1;22205 -1;22380 -1;22937 -1;23048 -1;25655 -1;25713 -1;26133 -1;26254 -1;26298 -1;26354 -1;27082 -1;27160 -1;27482 -1;27582 -1;27797 -1;27898 -1;28560 -1;28626 -1;29233 -1;29311 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;30058 -1;30135 -1;30226 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05619 P000.0025;18040 P001.0357;18268 R003.1107;19004 P001.0335;19177 P000.0306;22205 P001.0350;22380 P000.0307;22937 P001.0336;23048 P000.0308;25655 R003.1111;25713 P000.0313;26133 P001.0339;26254 P000.0314;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;27482 P001.0359;27582 P001.0321;27797 R003.1108;27898 P001.0322;28560 P001.0354;28626 P001.0323;29233 P001.0344;29311 P001.0324;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-881959) 16777216, degreeTerms% "05616 1;05618 -1;18104 -1;18328 -1;22250 -1;22419 -1;19122 -1;19280 -1;22982 -1;23100 -1;25655 -1;25713 -1;26133 -1;26254 -1;26298 -1;26354 -1;27082 -1;27160 -1;27619 -1;27669 -1;28681 -1;28747 -1;27944 -1;28003 -1;29377 -1;29455 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;30058 -1;30135 -1;30226 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05618 P000.0025;18104 P001.0361;18328 P000.0309;22250 P001.0337;22419 P000.0310;19122 P001.0351;19280 P000.0311;22982 P001.0338;23100 P000.0312;25655 R003.1111;25713 P000.0313;26133 P001.0339;26254 P000.0314;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;27619 P001.0362;27669 P001.0325;28681 P001.0345;28747 P001.0326;27944 P001.0355;28003 P001.0327;29377 P001.0346;29455 P001.0328;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (404157) 67108864, degreeTerms% "05616 1;05617 -1;24488 -1;24570 -1;24873 -1;24958 -1;24895 -1;24996 -1;27309 -1;27353 -1;27482 -1;27582 -1;27797 -1;27898 -1;28560 -1;28626 -1;29233 -1;29311 -1;27619 -1;27669 -1;28681 -1;28747 -1;27944 -1;28003 -1;29377 -1;29455 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;30058 -1;30135 -1;30226 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05617 P000.0025;24488 P001.0363;24570 P000.0317;24873 P001.0366;24958 P000.0318;24895 P001.0353;24996 P000.0319;27309 P001.0342;27353 P001.0320;27482 P001.0359;27582 P001.0321;27797 R003.1108;27898 P001.0322;28560 P001.0354;28626 P001.0323;29233 P001.0344;29311 P001.0324;27619 P001.0362;27669 P001.0325;28681 P001.0345;28747 P001.0326;27944 P001.0355;28003 P001.0327;29377 P001.0346;29455 P001.0328;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-213693) 8388608, degreeTerms% "05623 1;05629 -1;16367 -1;17156 -1;17187 -1;18771 -1;18269 -1;19179 -1;22381 -1;23050 -1;18331 -1;22420 -1;19281 -1;23101 -1;25715 -1;26256 -1;26358 -1;27165 -1;24574 -1;24961 -1;24999 -1;27356 -1;27584 -1;27901 -1;28630 -1;29316 -1;27672 -1;28751 -1;28007 -1;29460 -1;29796 -1;29979 -1;30060 -1;30227 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05629 P000.0025;16367 P000.0301;17156 P000.0302;17187 P000.0303;18771 P000.0304;18269 R003.1107;19179 P000.0306;22381 P000.0307;23050 P000.0308;18331 P000.0309;22420 P000.0310;19281 P000.0311;23101 P000.0312;25715 P000.0313;26256 P000.0314;26358 P000.0315;27165 P000.0316;24574 P000.0317;24961 P000.0318;24999 P000.0319;27356 P001.0320;27584 P001.0321;27901 P001.0322;28630 P001.0323;29316 P001.0324;27672 P001.0325;28751 P001.0326;28007 P001.0327;29460 P001.0328;29796 P001.0329;29979 P001.0330;30060 P001.0331;30227 P001.0332"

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

end EN.Certificate.ReplayDegreeRows.Rows05968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-387581) 16777216, degreeTerms% "05623 1;05628 -1;16922 -1;17156 -1;18658 -1;18771 -1;19005 -1;19179 -1;22938 -1;23050 -1;22251 -1;22420 -1;22983 -1;23101 -1;26135 -1;26256 -1;27087 -1;27165 -1;24876 -1;24961 -1;27312 -1;27356 -1;27799 -1;27901 -1;29238 -1;29316 -1;28685 -1;28751 -1;29382 -1;29460 -1;29933 -1;29979 -1;30136 -1;30227 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05628 P000.0025;16922 P001.0333;17156 P000.0302;18658 P001.0334;18771 P000.0304;19005 P001.0335;19179 P000.0306;22938 P001.0336;23050 P000.0308;22251 P001.0337;22420 P000.0310;22983 P001.0338;23101 P000.0312;26135 P001.0339;26256 P000.0314;27087 P001.0340;27165 P000.0316;24876 P001.0366;24961 P000.0318;27312 P001.0342;27356 P001.0320;27799 R003.1108;27901 P001.0322;29238 P001.0344;29316 P001.0324;28685 P001.0345;28751 P001.0326;29382 P001.0346;29460 P001.0328;29933 P001.0347;29979 P001.0330;30136 P001.0348;30227 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4720745) 67108864, degreeTerms% "05623 1;05627 -1;16955 -1;17187 -1;18658 -1;18771 -1;22206 -1;22381 -1;22938 -1;23050 -1;19123 -1;19281 -1;22983 -1;23101 -1;26300 -1;26358 -1;27087 -1;27165 -1;24898 -1;24999 -1;27312 -1;27356 -1;28564 -1;28630 -1;29238 -1;29316 -1;27947 -1;28007 -1;29382 -1;29460 -1;30017 -1;30060 -1;30136 -1;30227 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05627 P000.0025;16955 P001.0349;17187 P000.0303;18658 P001.0334;18771 P000.0304;22206 P001.0350;22381 P000.0307;22938 P001.0336;23050 P000.0308;19123 P001.0351;19281 P000.0311;22983 P001.0338;23101 P000.0312;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;24898 P001.0353;24999 P000.0319;27312 P001.0342;27356 P001.0320;28564 P001.0354;28630 P001.0323;29238 P001.0344;29316 P001.0324;27947 P001.0355;28007 P001.0327;29382 P001.0346;29460 P001.0328;30017 P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6358347) 33554432, degreeTerms% "05623 1;05626 -1;18043 -1;18269 -1;19005 -1;19179 -1;22206 -1;22381 -1;22938 -1;23050 -1;25658 -1;25715 -1;26135 -1;26256 -1;26300 -1;26358 -1;27087 -1;27165 -1;27484 -1;27584 -1;27799 -1;27901 -1;28564 -1;28630 -1;29238 -1;29316 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30060 -1;30136 -1;30227 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05626 P000.0025;18043 P001.0357;18269 R003.1107;19005 P001.0335;19179 P000.0306;22206 P001.0350;22381 P000.0307;22938 P001.0336;23050 P000.0308;25658 R003.1111;25715 P000.0313;26135 P001.0339;26256 P000.0314;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;27484 P001.0359;27584 P001.0321;27799 R003.1108;27901 P001.0322;28564 P001.0354;28630 P001.0323;29238 P001.0344;29316 P001.0324;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7972733) 67108864, degreeTerms% "05623 1;05625 -1;18107 -1;18331 -1;22251 -1;22420 -1;19123 -1;19281 -1;22983 -1;23101 -1;25658 -1;25715 -1;26135 -1;26256 -1;26300 -1;26358 -1;27087 -1;27165 -1;27621 -1;27672 -1;28685 -1;28751 -1;27947 -1;28007 -1;29382 -1;29460 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30060 -1;30136 -1;30227 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05625 P000.0025;18107 P001.0361;18331 P000.0309;22251 P001.0337;22420 P000.0310;19123 P001.0351;19281 P000.0311;22983 P001.0338;23101 P000.0312;25658 R003.1111;25715 P000.0313;26135 P001.0339;26256 P000.0314;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;27621 P001.0362;27672 P001.0325;28685 P001.0345;28751 P001.0326;27947 P001.0355;28007 P001.0327;29382 P001.0346;29460 P001.0328;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4932589) 67108864, degreeTerms% "05623 1;05624 -1;24491 -1;24574 -1;24876 -1;24961 -1;24898 -1;24999 -1;27312 -1;27356 -1;27484 -1;27584 -1;27799 -1;27901 -1;28564 -1;28630 -1;29238 -1;29316 -1;27621 -1;27672 -1;28685 -1;28751 -1;27947 -1;28007 -1;29382 -1;29460 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30060 -1;30136 -1;30227 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05624 P000.0025;24491 P001.0363;24574 P000.0317;24876 P001.0366;24961 P000.0318;24898 P001.0353;24999 P000.0319;27312 P001.0342;27356 P001.0320;27484 P001.0359;27584 P001.0321;27799 R003.1108;27901 P001.0322;28564 P001.0354;28630 P001.0323;29238 P001.0344;29316 P001.0324;27621 P001.0362;27672 P001.0325;28685 P001.0345;28751 P001.0326;27947 P001.0355;28007 P001.0327;29382 P001.0346;29460 P001.0328;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1865263) 67108864, degreeTerms% "05630 1;05636 -1;16368 -1;17157 -1;17189 -1;18773 -1;18270 -1;19180 -1;22382 -1;23051 -1;18329 -1;22422 -1;19283 -1;23104 -1;25714 -1;26257 -1;26360 -1;27166 -1;24575 -1;24962 -1;25002 -1;27357 -1;27585 -1;27902 -1;28631 -1;29317 -1;27674 -1;28753 -1;28009 -1;29462 -1;29797 -1;29980 -1;30062 -1;30228 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05636 P000.0025;16368 P000.0301;17157 P000.0302;17189 P000.0303;18773 P000.0304;18270 R003.1107;19180 P000.0306;22382 P000.0307;23051 P000.0308;18329 P000.0309;22422 P000.0310;19283 P000.0311;23104 P000.0312;25714 P000.0313;26257 P000.0314;26360 P000.0315;27166 P000.0316;24575 P000.0317;24962 P000.0318;25002 P000.0319;27357 P001.0320;27585 P001.0321;27902 P001.0322;28631 P001.0323;29317 P001.0324;27674 P001.0325;28753 P001.0326;28009 P001.0327;29462 P001.0328;29797 P001.0329;29980 P001.0330;30062 P001.0331;30228 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (302599) 16777216, degreeTerms% "05630 1;05635 -1;16927 -1;17157 -1;18660 -1;18773 -1;19006 -1;19180 -1;22939 -1;23051 -1;22253 -1;22422 -1;22987 -1;23104 -1;26136 -1;26257 -1;27088 -1;27166 -1;24878 -1;24962 -1;27314 -1;27357 -1;27800 -1;27902 -1;29239 -1;29317 -1;28687 -1;28753 -1;29384 -1;29462 -1;29934 -1;29980 -1;30137 -1;30228 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05635 P000.0025;16927 P001.0333;17157 P000.0302;18660 P001.0334;18773 P000.0304;19006 P001.0335;19180 P000.0306;22939 P001.0336;23051 P000.0308;22253 P001.0337;22422 P000.0310;22987 P001.0338;23104 P000.0312;26136 P001.0339;26257 P000.0314;27088 P001.0340;27166 P000.0316;24878 P001.0366;24962 P000.0318;27314 P001.0342;27357 P001.0320;27800 R003.1108;27902 P001.0322;29239 P001.0344;29317 P001.0324;28687 P001.0345;28753 P001.0326;29384 P001.0346;29462 P001.0328;29934 P001.0347;29980 P001.0330;30137 P001.0348;30228 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-66809) 16777216, degreeTerms% "05630 1;05634 -1;16958 -1;17189 -1;18660 -1;18773 -1;22207 -1;22382 -1;22939 -1;23051 -1;19126 -1;19283 -1;22987 -1;23104 -1;26302 -1;26360 -1;27088 -1;27166 -1;24901 -1;25002 -1;27314 -1;27357 -1;28565 -1;28631 -1;29239 -1;29317 -1;27951 -1;28009 -1;29384 -1;29462 -1;30019 -1;30062 -1;30137 -1;30228 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05634 P000.0025;16958 P001.0349;17189 P000.0303;18660 P001.0334;18773 P000.0304;22207 P001.0350;22382 P000.0307;22939 P001.0336;23051 P000.0308;19126 P001.0351;19283 P000.0311;22987 P001.0338;23104 P000.0312;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;24901 P001.0353;25002 P000.0319;27314 P001.0342;27357 P001.0320;28565 P001.0354;28631 P001.0323;29239 P001.0344;29317 P001.0324;27951 P001.0355;28009 P001.0327;29384 P001.0346;29462 P001.0328;30019 P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-300749) 16777216, degreeTerms% "05630 1;05633 -1;18044 -1;18270 -1;19006 -1;19180 -1;22207 -1;22382 -1;22939 -1;23051 -1;25657 -1;25714 -1;26136 -1;26257 -1;26302 -1;26360 -1;27088 -1;27166 -1;27485 -1;27585 -1;27800 -1;27902 -1;28565 -1;28631 -1;29239 -1;29317 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;30062 -1;30137 -1;30228 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05633 P000.0025;18044 P001.0357;18270 R003.1107;19006 P001.0335;19180 P000.0306;22207 P001.0350;22382 P000.0307;22939 P001.0336;23051 P000.0308;25657 R003.1111;25714 P000.0313;26136 P001.0339;26257 P000.0314;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;27485 P001.0359;27585 P001.0321;27800 R003.1108;27902 P001.0322;28565 P001.0354;28631 P001.0323;29239 P001.0344;29317 P001.0324;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3961989) 67108864, degreeTerms% "05630 1;05632 -1;18105 -1;18329 -1;22253 -1;22422 -1;19126 -1;19283 -1;22987 -1;23104 -1;25657 -1;25714 -1;26136 -1;26257 -1;26302 -1;26360 -1;27088 -1;27166 -1;27625 -1;27674 -1;28687 -1;28753 -1;27951 -1;28009 -1;29384 -1;29462 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;30062 -1;30137 -1;30228 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05632 P000.0025;18105 P001.0361;18329 P000.0309;22253 P001.0337;22422 P000.0310;19126 P001.0351;19283 P000.0311;22987 P001.0338;23104 P000.0312;25657 R003.1111;25714 P000.0313;26136 P001.0339;26257 P000.0314;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;27625 P001.0362;27674 P001.0325;28687 P001.0345;28753 P001.0326;27951 P001.0355;28009 P001.0327;29384 P001.0346;29462 P001.0328;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2621383) 67108864, degreeTerms% "05630 1;05631 -1;24492 -1;24575 -1;24878 -1;24962 -1;24901 -1;25002 -1;27314 -1;27357 -1;27485 -1;27585 -1;27800 -1;27902 -1;28565 -1;28631 -1;29239 -1;29317 -1;27625 -1;27674 -1;28687 -1;28753 -1;27951 -1;28009 -1;29384 -1;29462 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;30062 -1;30137 -1;30228 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05631 P000.0025;24492 P001.0363;24575 P000.0317;24878 P001.0366;24962 P000.0318;24901 P001.0353;25002 P000.0319;27314 P001.0342;27357 P001.0320;27485 P001.0359;27585 P001.0321;27800 R003.1108;27902 P001.0322;28565 P001.0354;28631 P001.0323;29239 P001.0344;29317 P001.0324;27625 P001.0362;27674 P001.0325;28687 P001.0345;28753 P001.0326;27951 P001.0355;28009 P001.0327;29384 P001.0346;29462 P001.0328;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2457657) 67108864, degreeTerms% "05637 1;05643 -1;16369 -1;17158 -1;17188 -1;18775 -1;18269 -1;19182 -1;22383 -1;23054 -1;18332 -1;22421 -1;19282 -1;23102 -1;25715 -1;26260 -1;26359 -1;27167 -1;24576 -1;24964 -1;25001 -1;27360 -1;27588 -1;27905 -1;28632 -1;29318 -1;27673 -1;28752 -1;28008 -1;29461 -1;29798 -1;29981 -1;30061 -1;30229 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05643 P000.0025;16369 P000.0301;17158 P000.0302;17188 P000.0303;18775 P000.0304;18269 P000.0305;19182 P000.0306;22383 P000.0307;23054 P000.0308;18332 P000.0309;22421 P000.0310;19282 P000.0311;23102 P000.0312;25715 P001.0364;26260 P000.0314;26359 P000.0315;27167 P000.0316;24576 P000.0317;24964 P000.0318;25001 P000.0319;27360 P001.0320;27588 P001.0321;27905 P001.0322;28632 P001.0323;29318 P001.0324;27673 P001.0325;28752 P001.0326;28008 P001.0327;29461 P001.0328;29798 P001.0329;29981 P001.0330;30061 P001.0331;30229 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (370411) 4194304, degreeTerms% "05637 1;05642 -1;16931 -1;17158 -1;18662 -1;18775 -1;19007 -1;19182 -1;22941 -1;23054 -1;22252 -1;22421 -1;22985 -1;23102 -1;26139 -1;26260 -1;27089 -1;27167 -1;24879 -1;24964 -1;27316 -1;27360 -1;27803 -1;27905 -1;29240 -1;29318 -1;28686 -1;28752 -1;29383 -1;29461 -1;29935 -1;29981 -1;30138 -1;30229 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05642 P000.0025;16931 P001.0365;17158 P000.0302;18662 P001.0334;18775 P000.0304;19007 P001.0335;19182 P000.0306;22941 P001.0336;23054 P000.0308;22252 P001.0337;22421 P000.0310;22985 P001.0338;23102 P000.0312;26139 P001.0339;26260 P000.0314;27089 P001.0340;27167 P000.0316;24879 P001.0366;24964 P000.0318;27316 P001.0342;27360 P001.0320;27803 R003.1108;27905 P001.0322;29240 P001.0344;29318 P001.0324;28686 P001.0345;28752 P001.0326;29383 P001.0346;29461 P001.0328;29935 P001.0347;29981 P001.0330;30138 P001.0348;30229 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3228819) 33554432, degreeTerms% "05637 1;05641 -1;16956 -1;17188 -1;18662 -1;18775 -1;22208 -1;22383 -1;22941 -1;23054 -1;19125 -1;19282 -1;22985 -1;23102 -1;26301 -1;26359 -1;27089 -1;27167 -1;24900 -1;25001 -1;27316 -1;27360 -1;28566 -1;28632 -1;29240 -1;29318 -1;27948 -1;28008 -1;29383 -1;29461 -1;30018 -1;30061 -1;30138 -1;30229 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05641 P000.0025;16956 P001.0349;17188 P000.0303;18662 P001.0334;18775 P000.0304;22208 P001.0350;22383 P000.0307;22941 P001.0336;23054 P000.0308;19125 P001.0351;19282 P000.0311;22985 P001.0338;23102 P000.0312;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;24900 P001.0353;25001 P000.0319;27316 P001.0342;27360 P001.0320;28566 P001.0354;28632 P001.0323;29240 P001.0344;29318 P001.0324;27948 P001.0355;28008 P001.0327;29383 P001.0346;29461 P001.0328;30018 P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6729349) 33554432, degreeTerms% "05637 1;05640 -1;18041 -1;18269 -1;19007 -1;19182 -1;22208 -1;22383 -1;22941 -1;23054 -1;25656 -1;25715 -1;26139 -1;26260 -1;26301 -1;26359 -1;27089 -1;27167 -1;27488 -1;27588 -1;27803 -1;27905 -1;28566 -1;28632 -1;29240 -1;29318 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;30061 -1;30138 -1;30229 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05640 P000.0025;18041 P001.0357;18269 P000.0305;19007 P001.0335;19182 P000.0306;22208 P001.0350;22383 P000.0307;22941 P001.0336;23054 P000.0308;25656 P001.0358;25715 P001.0364;26139 P001.0339;26260 P000.0314;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;27488 P001.0359;27588 P001.0321;27803 R003.1108;27905 P001.0322;28566 P001.0354;28632 P001.0323;29240 P001.0344;29318 P001.0324;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12956811) 67108864, degreeTerms% "05637 1;05639 -1;18108 -1;18332 -1;22252 -1;22421 -1;19125 -1;19282 -1;22985 -1;23102 -1;25656 -1;25715 -1;26139 -1;26260 -1;26301 -1;26359 -1;27089 -1;27167 -1;27622 -1;27673 -1;28686 -1;28752 -1;27948 -1;28008 -1;29383 -1;29461 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;30061 -1;30138 -1;30229 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05639 P000.0025;18108 P001.0361;18332 P000.0309;22252 P001.0337;22421 P000.0310;19125 P001.0351;19282 P000.0311;22985 P001.0338;23102 P000.0312;25656 P001.0358;25715 P001.0364;26139 P001.0339;26260 P000.0314;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;27622 P001.0362;27673 P001.0325;28686 P001.0345;28752 P001.0326;27948 P001.0355;28008 P001.0327;29383 P001.0346;29461 P001.0328;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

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

end EN.Certificate.ReplayDegreeRows.Rows05984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1313313) 67108864, degreeTerms% "05637 1;05638 -1;24493 -1;24576 -1;24879 -1;24964 -1;24900 -1;25001 -1;27316 -1;27360 -1;27488 -1;27588 -1;27803 -1;27905 -1;28566 -1;28632 -1;29240 -1;29318 -1;27622 -1;27673 -1;28686 -1;28752 -1;27948 -1;28008 -1;29383 -1;29461 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;30061 -1;30138 -1;30229 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05638 P000.0025;24493 P001.0363;24576 P000.0317;24879 P001.0366;24964 P000.0318;24900 P001.0353;25001 P000.0319;27316 P001.0342;27360 P001.0320;27488 P001.0359;27588 P001.0321;27803 R003.1108;27905 P001.0322;28566 P001.0354;28632 P001.0323;29240 P001.0344;29318 P001.0324;27622 P001.0362;27673 P001.0325;28686 P001.0345;28752 P001.0326;27948 P001.0355;28008 P001.0327;29383 P001.0346;29461 P001.0328;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1429767) 33554432, degreeTerms% "02630 1;02634 -1;05650 -1;07652 -1;07827 -1;10627 -1;09712 -1;10535 -1;12965 -1;13727 -1;10036 -1;13108 -1;11202 -1;13971 -1;13570 -1;13936 -1;14861 -1;15073 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02634 P000.0000;05650 P000.0029;07652 P000.0026;09712 P000.0030;10535 P000.0028;07827 P000.0003;10627 P000.0004;12965 P000.0007;13727 P000.0008;10036 P000.0019;13108 P000.0020;13570 P000.0023;13936 P000.0300;11202 P000.0011;13971 P000.0012;14861 P000.0031;15073 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2327391) 67108864, degreeTerms% "02630 1;02639 -1;05544 -1;07652 -1;09616 -1;10627 -1;07785 -1;10535 -1;12879 -1;13727 -1;09907 -1;13108 -1;13463 -1;13971 -1;11172 -1;13936 -1;14829 -1;15073 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02639 P000.0000;05544 P000.0025;07652 P000.0026;07785 P000.0027;10535 P000.0028;09616 P000.0002;10627 P000.0004;12879 P000.0006;13727 P000.0008;09907 P000.0018;13108 P000.0020;11172 P000.0299;13936 P000.0300;13463 P000.0010;13971 P000.0012;14829 P000.0014;15073 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-605467) 67108864, degreeTerms% "02630 1;02632 -1;06212 -1;07827 -1;09616 -1;10627 -1;12548 -1;12965 -1;12879 -1;13727 -1;10279 -1;11202 -1;13463 -1;13971 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02632 P000.0000;06212 P000.0001;09616 P000.0002;07827 P000.0003;10627 P000.0004;12548 P000.0043;12879 P000.0006;12965 P000.0007;13727 P000.0008;10279 P000.0034;13463 P000.0010;11202 P000.0011;13971 P000.0012;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1103785) 33554432, degreeTerms% "02630 1;02633 -1;06386 -1;09712 -1;07785 -1;10535 -1;12548 -1;12965 -1;12879 -1;13727 -1;10402 -1;13570 -1;11172 -1;13936 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02633 P000.0000;06386 P000.0032;07785 P000.0027;09712 P000.0030;10535 P000.0028;12548 P000.0043;12879 P000.0006;12965 P000.0007;13727 P000.0008;10402 P000.0021;11172 P000.0299;13570 P000.0023;13936 P000.0300;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-118873) 4194304, degreeTerms% "02630 1;02631 -1;08316 -1;10036 -1;09907 -1;13108 -1;10279 -1;11202 -1;13463 -1;13971 -1;10402 -1;13570 -1;11172 -1;13936 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02631 P000.0000;08316 P000.0017;09907 P000.0018;10036 P000.0019;13108 P000.0020;10402 P000.0021;11172 P000.0299;13570 P000.0023;13936 P000.0300;10279 P000.0034;13463 P000.0010;11202 P000.0011;13971 P000.0012;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (437899) 33554432, degreeTerms% "05644 1;05650 -1;16370 -1;17159 -1;17190 -1;18776 -1;18271 -1;19188 -1;22385 -1;23061 -1;18340 -1;22424 -1;19284 -1;23105 -1;25722 -1;26267 -1;26376 -1;27190 -1;24589 -1;24976 -1;25008 -1;27365 -1;27595 -1;27919 -1;28648 -1;29341 -1;27684 -1;28769 -1;28025 -1;29485 -1;29814 -1;29982 -1;30063 -1;30230 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05650 P000.0025;16370 P000.0301;17159 P000.0302;17190 P000.0303;18776 P000.0304;18271 R003.1107;19188 P000.0306;22385 P000.0307;23061 P000.0308;18340 P000.0309;22424 P000.0310;19284 P000.0311;23105 P000.0312;25722 P000.0313;26267 P000.0314;26376 P000.0315;27190 P000.0316;24589 P000.0317;24976 P000.0318;25008 P000.0319;27365 P001.0320;27595 P001.0321;27919 P001.0322;28648 P001.0323;29341 P001.0324;27684 P001.0325;28769 P001.0326;28025 P001.0327;29485 P001.0328;29814 P001.0329;29982 P001.0330;30063 P001.0331;30230 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2712059) 67108864, degreeTerms% "05644 1;05649 -1;16917 -1;17159 -1;18663 -1;18776 -1;19008 -1;19188 -1;22942 -1;23061 -1;22256 -1;22424 -1;22989 -1;23105 -1;26146 -1;26267 -1;27112 -1;27190 -1;24873 -1;24976 -1;27323 -1;27365 -1;27797 -1;27919 -1;29263 -1;29341 -1;28703 -1;28769 -1;29407 -1;29485 -1;29936 -1;29982 -1;30139 -1;30230 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05649 P000.0025;16917 P001.0333;17159 P000.0302;18663 P001.0334;18776 P000.0304;19008 P001.0335;19188 P000.0306;22942 P001.0336;23061 P000.0308;22256 P001.0337;22424 P000.0310;22989 P001.0338;23105 P000.0312;26146 P001.0339;26267 P000.0314;27112 P001.0340;27190 P000.0316;24873 R003.1115;24976 P000.0318;27323 P001.0342;27365 P001.0320;27797 P001.0343;27919 P001.0322;29263 P001.0344;29341 P001.0324;28703 P001.0345;28769 P001.0326;29407 P001.0346;29485 P001.0328;29936 P001.0347;29982 P001.0330;30139 P001.0348;30230 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1325953) 33554432, degreeTerms% "05644 1;05648 -1;16959 -1;17190 -1;18663 -1;18776 -1;22211 -1;22385 -1;22942 -1;23061 -1;19128 -1;19284 -1;22989 -1;23105 -1;26307 -1;26376 -1;27112 -1;27190 -1;24916 -1;25008 -1;27323 -1;27365 -1;28582 -1;28648 -1;29263 -1;29341 -1;27956 -1;28025 -1;29407 -1;29485 -1;30020 -1;30063 -1;30139 -1;30230 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05648 P000.0025;16959 P001.0349;17190 P000.0303;18663 P001.0334;18776 P000.0304;22211 P001.0350;22385 P000.0307;22942 P001.0336;23061 P000.0308;19128 P001.0351;19284 P000.0311;22989 P001.0338;23105 P000.0312;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;24916 P001.0353;25008 P000.0319;27323 P001.0342;27365 P001.0320;28582 P001.0354;28648 P001.0323;29263 P001.0344;29341 P001.0324;27956 P001.0355;28025 P001.0327;29407 P001.0346;29485 P001.0328;30020 P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-39133) 8388608, degreeTerms% "05644 1;05647 -1;18052 -1;18271 -1;19008 -1;19188 -1;22211 -1;22385 -1;22942 -1;23061 -1;25666 -1;25722 -1;26146 -1;26267 -1;26307 -1;26376 -1;27112 -1;27190 -1;27495 -1;27595 -1;27797 -1;27919 -1;28582 -1;28648 -1;29263 -1;29341 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;30063 -1;30139 -1;30230 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05647 P000.0025;18052 P001.0357;18271 R003.1107;19008 P001.0335;19188 P000.0306;22211 P001.0350;22385 P000.0307;22942 P001.0336;23061 P000.0308;25666 R003.1111;25722 P000.0313;26146 P001.0339;26267 P000.0314;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;27495 P001.0359;27595 P001.0321;27797 P001.0343;27919 P001.0322;28582 P001.0354;28648 P001.0323;29263 P001.0344;29341 P001.0324;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1942515) 33554432, degreeTerms% "05644 1;05646 -1;18116 -1;18340 -1;22256 -1;22424 -1;19128 -1;19284 -1;22989 -1;23105 -1;25666 -1;25722 -1;26146 -1;26267 -1;26307 -1;26376 -1;27112 -1;27190 -1;27626 -1;27684 -1;28703 -1;28769 -1;27956 -1;28025 -1;29407 -1;29485 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;30063 -1;30139 -1;30230 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05646 P000.0025;18116 P001.0361;18340 P000.0309;22256 P001.0337;22424 P000.0310;19128 P001.0351;19284 P000.0311;22989 P001.0338;23105 P000.0312;25666 R003.1111;25722 P000.0313;26146 P001.0339;26267 P000.0314;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;27626 P001.0362;27684 P001.0325;28703 P001.0345;28769 P001.0326;27956 P001.0355;28025 P001.0327;29407 P001.0346;29485 P001.0328;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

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
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-960393) 33554432, degreeTerms% "05644 1;05645 -1;24506 -1;24589 -1;24873 -1;24976 -1;24916 -1;25008 -1;27323 -1;27365 -1;27495 -1;27595 -1;27797 -1;27919 -1;28582 -1;28648 -1;29263 -1;29341 -1;27626 -1;27684 -1;28703 -1;28769 -1;27956 -1;28025 -1;29407 -1;29485 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;30063 -1;30139 -1;30230 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05645 P000.0025;24506 P001.0363;24589 P000.0317;24873 R003.1115;24976 P000.0318;24916 P001.0353;25008 P000.0319;27323 P001.0342;27365 P001.0320;27495 P001.0359;27595 P001.0321;27797 P001.0343;27919 P001.0322;28582 P001.0354;28648 P001.0323;29263 P001.0344;29341 P001.0324;27626 P001.0362;27684 P001.0325;28703 P001.0345;28769 P001.0326;27956 P001.0355;28025 P001.0327;29407 P001.0346;29485 P001.0328;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-92169) 33554432, degreeTerms% "02651 1;02655 -1;05657 -1;07659 -1;07840 -1;10641 -1;09719 -1;10542 -1;12971 -1;13734 -1;10001 -1;13072 -1;11222 -1;13998 -1;13530 -1;13904 -1;14867 -1;15080 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02655 P000.0000;05657 P000.0029;07659 P000.0026;09719 P000.0030;10542 P000.0028;07840 P000.0003;10641 P000.0004;12971 P000.0007;13734 P000.0008;10001 P000.0019;13072 P000.0020;13530 P000.0023;13904 P000.0300;11222 P000.0011;13998 P000.0012;14867 P000.0031;15080 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-23475) 8388608, degreeTerms% "02651 1;02660 -1;05551 -1;07659 -1;09628 -1;10641 -1;07759 -1;10542 -1;12892 -1;13734 -1;09816 -1;13072 -1;13503 -1;13998 -1;11091 -1;13904 -1;14790 -1;15080 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02660 P000.0000;05551 P000.0025;07659 P000.0026;07759 P000.0027;10542 P000.0028;09628 P000.0002;10641 P000.0004;12892 P000.0006;13734 P000.0008;09816 P000.0018;13072 P000.0020;11091 P000.0299;13904 P000.0300;13503 P000.0010;13998 P000.0012;14790 P000.0014;15080 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-511419) 67108864, degreeTerms% "02651 1;02653 -1;06254 -1;07840 -1;09628 -1;10641 -1;12554 -1;12971 -1;12892 -1;13734 -1;10297 -1;11222 -1;13503 -1;13998 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02653 P000.0000;06254 P000.0001;09628 P000.0002;07840 P000.0003;10641 P000.0004;12554 P000.0005;12892 P000.0006;12971 P000.0007;13734 P000.0008;10297 P000.0034;13503 P000.0010;11222 P000.0011;13998 P000.0012;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-448283) 67108864, degreeTerms% "02651 1;02654 -1;06372 -1;09719 -1;07759 -1;10542 -1;12554 -1;12971 -1;12892 -1;13734 -1;10369 -1;13530 -1;11091 -1;13904 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02654 P000.0000;06372 P000.0032;07759 P000.0027;09719 P000.0030;10542 P000.0028;12554 P000.0005;12892 P000.0006;12971 P000.0007;13734 P000.0008;10369 P000.0021;11091 P000.0299;13530 P000.0023;13904 P000.0300;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06000
end
