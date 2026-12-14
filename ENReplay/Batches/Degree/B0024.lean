module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-371005) 16777216, degreeTerms% "00196 1;00209 -1;00779 -1;01155 -1;01884 -1;02127 -1;01318 -1;02079 -1;02646 -1;03043 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00209 P001.0464;00779 P001.0452;01155 P001.0453;01318 P001.0454;02079 P001.0455;01884 P001.0456;02127 P001.0457;02646 P001.0458;03043 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1294215) 67108864, degreeTerms% "00196 1;00197 -1;01050 -1;01350 -1;01884 -1;02127 -1;02528 -1;02716 -1;02646 -1;03043 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00197 P001.0464;01050 P001.0474;01884 P001.0456;01350 P001.0466;02127 P001.0457;02528 P001.0467;02646 P001.0458;02716 P001.0463;03043 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (738115) 67108864, degreeTerms% "00196 1;00198 -1;01027 -1;01858 -1;01318 -1;02079 -1;02528 -1;02716 -1;02646 -1;03043 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00198 P001.0464;01027 P001.0460;01318 P001.0454;01858 P001.0461;02079 P001.0455;02528 P001.0467;02646 P001.0458;02716 P001.0463;03043 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (382237) 33554432, degreeTerms% "00797 1;00801 -1;03810 -1;03997 -1;04091 -1;04589 -1;04775 -2;05254 -2;05580 -2;06507 -2;07154 -1;07527 -1;07677 -1;08039 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00801 P001.0452;03810 P001.0501;03997 P001.0502;04091 P001.0503;04589 P001.0504;04775 P001.0486;05254 P001.0488;05580 P001.0490;06507 P001.0492;04775 P001.0505;05254 P001.0506;05580 P001.0507;06507 P001.0508;07154 P001.0494;07527 P001.0496;07677 P001.0498;08039 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2702649) 67108864, degreeTerms% "00797 1;00800 -1;03880 -1;03997 -1;04508 -1;04589 -1;05006 -2;05254 -2;06255 -2;06507 -2;07437 -1;07527 -1;07839 -1;08039 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00800 P001.0452;03880 P001.0519;03997 P001.0502;04508 P001.0510;04589 P001.0504;05006 P001.0520;05254 P001.0488;06255 P001.0491;06507 P001.0492;05006 P001.0521;05254 P001.0506;06255 P001.0512;06507 P001.0508;07437 P001.0495;07527 P001.0496;07839 P001.0499;08039 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-962959) 33554432, degreeTerms% "00797 1;00799 -1;03915 -1;04091 -1;04508 -1;04589 -1;05448 -2;05580 -2;06255 -2;06507 -2;07593 -1;07677 -1;07839 -1;08039 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00799 P001.0452;03915 P001.0513;04091 P001.0503;04508 P001.0510;04589 P001.0504;05448 P004.1302;05580 P001.0490;06255 P001.0491;06507 P001.0492;05448 P004.1303;05580 P001.0507;06255 P001.0512;06507 P001.0508;07593 P001.0497;07677 P001.0498;07839 P001.0499;08039 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-16095) 2097152, degreeTerms% "00797 1;00798 -1;04719 -1;04775 -1;05006 -1;05254 -1;05448 -1;05580 -1;06255 -1;06507 -1;07036 -1;07154 -1;07437 -1;07527 -1;07593 -1;07677 -1;07839 -1;08039 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00798 P001.0484;04719 P001.0522;04775 P001.0486;05006 P001.0520;05254 P001.0488;05448 P004.1302;05580 P001.0490;06255 P001.0491;06507 P001.0492;07036 P001.0493;07154 P001.0494;07437 P001.0495;07527 P001.0496;07593 P001.0497;07677 P001.0498;07839 P001.0499;08039 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-16095) 2097152, degreeTerms% "00797 1;00798 -1;04719 -1;04775 -1;05006 -1;05254 -1;05448 -1;05580 -1;06255 -1;06507 -1;07036 -1;07154 -1;07437 -1;07527 -1;07593 -1;07677 -1;07839 -1;08039 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00798 P001.0484;04719 P001.0522;04775 P001.0486;05006 P001.0520;05254 P001.0488;05448 P004.1302;05580 P001.0490;06255 P001.0491;06507 P001.0492;07036 P001.0493;07154 P001.0494;07437 P001.0495;07527 P001.0496;07593 P001.0497;07677 P001.0498;07839 P001.0499;08039 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (398704986526240043652410527629) 10141204801825835211973625643008, degreeTerms% "03806 1;03810 -1;15943 -1;15979 -1;15994 -1;16156 -1;16189 -3;16309 -3;16359 -3;16593 -3;16801 -3;17092 -3;17147 -3;17366 -3;17473 -1;17535 -1;17561 -1;17618 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03810 P001.0501;15943 P004.1304;15979 P004.1305;15994 P004.1306;16156 P004.1307;16189 P004.1308;16309 P004.1309;16359 P004.1310;16593 P004.1311;16189 P004.1312;16309 P004.1313;16359 P004.1314;16593 P004.1315;16801 P004.1316;17092 P004.1317;17147 P004.1318;17366 P004.1319;16189 P004.1320;16309 P004.1321;16359 P004.1322;16593 P004.1323;16801 P004.1324;17092 P004.1325;17147 P004.1326;17366 P004.1327;16801 P004.1328;17092 P004.1329;17147 P004.1330;17366 P004.1331;17473 P004.1332;17535 P004.1333;17561 P004.1334;17618 P004.1335"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-46041277041765117505864493303) 10141204801825835211973625643008, degreeTerms% "03806 1;03809 -1;15958 -1;15979 -1;16142 -1;16156 -1;16264 -3;16309 -3;16556 -3;16593 -3;17061 -3;17092 -3;17327 -3;17366 -3;17520 -1;17535 -1;17587 -1;17618 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03809 P001.0501;15958 P004.1336;15979 P004.1305;16142 P004.1337;16156 P004.1307;16264 P004.1338;16309 P004.1309;16556 P004.1339;16593 P004.1311;16264 P004.1340;16309 P004.1313;16556 P004.1341;16593 P004.1315;17061 P004.1342;17092 P004.1317;17327 P004.1343;17366 P004.1319;16264 P004.1344;16309 P004.1321;16556 P004.1345;16593 P004.1323;17061 P004.1346;17092 P004.1325;17327 P004.1347;17366 P004.1327;17061 P004.1348;17092 P004.1329;17327 P004.1349;17366 P004.1331;17520 P004.1350;17535 P004.1333;17587 P004.1351;17618 P004.1335"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-93750433452173743947569405631430163) 6928187166872959493434445777785061376, degreeTerms% "03806 1;03808 -1;15966 -1;15994 -1;16142 -1;16156 -1;16338 -3;16359 -3;16556 -3;16593 -3;17116 -3;17147 -3;17327 -3;17366 -3;17546 -1;17561 -1;17587 -1;17618 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03808 P001.0501;15966 P004.1352;15994 P004.1306;16142 P004.1337;16156 P004.1307;16338 P004.1353;16359 P004.1310;16556 P004.1339;16593 P004.1311;16338 P004.1354;16359 P004.1314;16556 P004.1341;16593 P004.1315;17116 P004.1355;17147 P004.1318;17327 P004.1343;17366 P004.1319;16338 P004.1356;16359 P004.1322;16556 P004.1345;16593 P004.1323;17116 P004.1357;17147 P004.1326;17327 P004.1347;17366 P004.1327;17116 P004.1358;17147 P004.1330;17327 P004.1349;17366 P004.1331;17546 P004.1359;17561 P004.1334;17587 P004.1351;17618 P004.1335"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-79353) 16777216, degreeTerms% "03806 1;03807 -1;16179 -1;16189 -1;16264 -1;16309 -1;16338 -1;16359 -1;16556 -1;16593 -1;16777 -2;16801 -2;17061 -2;17092 -2;17116 -2;17147 -2;17327 -2;17366 -2;17455 -1;17473 -1;17520 -1;17535 -1;17546 -1;17561 -1;17587 -1;17618 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03807 P004.1360;16179 P004.1361;16189 P004.1308;16264 P004.1338;16309 P004.1309;16338 P004.1353;16359 P004.1310;16556 P004.1339;16593 P004.1311;16777 P004.1362;16801 P004.1316;17061 P004.1342;17092 P004.1317;17116 P004.1355;17147 P004.1318;17327 P004.1343;17366 P004.1319;16777 P004.1363;16801 P004.1324;17061 P004.1346;17092 P004.1325;17116 P004.1357;17147 P004.1326;17327 P004.1347;17366 P004.1327;17455 P004.1364;17473 P004.1332;17520 P004.1350;17535 P004.1333;17546 P004.1359;17561 P004.1334;17587 P004.1351;17618 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-79353) 16777216, degreeTerms% "03806 1;03807 -1;16179 -1;16189 -1;16264 -1;16309 -1;16338 -1;16359 -1;16556 -1;16593 -1;16777 -2;16801 -2;17061 -2;17092 -2;17116 -2;17147 -2;17327 -2;17366 -2;17455 -1;17473 -1;17520 -1;17535 -1;17546 -1;17561 -1;17587 -1;17618 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03807 P004.1360;16179 P004.1361;16189 P004.1308;16264 P004.1338;16309 P004.1309;16338 P004.1353;16359 P004.1310;16556 P004.1339;16593 P004.1311;16777 P004.1362;16801 P004.1316;17061 P004.1342;17092 P004.1317;17116 P004.1355;17147 P004.1318;17327 P004.1343;17366 P004.1319;16777 P004.1363;16801 P004.1324;17061 P004.1346;17092 P004.1325;17116 P004.1357;17147 P004.1326;17327 P004.1347;17366 P004.1327;17455 P004.1364;17473 P004.1332;17520 P004.1350;17535 P004.1333;17546 P004.1359;17561 P004.1334;17587 P004.1351;17618 P004.1335"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-79353) 16777216, degreeTerms% "03806 1;03807 -1;16179 -1;16189 -1;16264 -1;16309 -1;16338 -1;16359 -1;16556 -1;16593 -1;16777 -2;16801 -2;17061 -2;17092 -2;17116 -2;17147 -2;17327 -2;17366 -2;17455 -1;17473 -1;17520 -1;17535 -1;17546 -1;17561 -1;17587 -1;17618 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03807 P004.1360;16179 P004.1361;16189 P004.1308;16264 P004.1338;16309 P004.1309;16338 P004.1353;16359 P004.1310;16556 P004.1339;16593 P004.1311;16777 P004.1362;16801 P004.1316;17061 P004.1342;17092 P004.1317;17116 P004.1355;17147 P004.1318;17327 P004.1343;17366 P004.1319;16777 P004.1363;16801 P004.1324;17061 P004.1346;17092 P004.1325;17116 P004.1357;17147 P004.1326;17327 P004.1347;17366 P004.1327;17455 P004.1364;17473 P004.1332;17520 P004.1350;17535 P004.1333;17546 P004.1359;17561 P004.1334;17587 P004.1351;17618 P004.1335"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00003 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-929281) 16777216, degreeTerms% "00003 1;00004 -1;00043 -1;00081 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00004 P001.0469;00043 P001.0470;00081 P001.0443"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00003 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2943215) 67108864, degreeTerms% "00003 1;00008 -1;00024 -1;00081 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00008 P001.0469;00024 P001.0442;00081 P001.0443"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (926473) 67108864, degreeTerms% "00038 1;00044 -1;00134 -1;00420 -1;00300 -1;00606 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00044 P001.0442;00134 P001.0471;00300 P001.0445;00420 P001.0472;00606 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2892361) 67108864, degreeTerms% "00038 1;00039 -1;00248 -1;00420 -1;00484 -1;00606 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00039 P001.0442;00248 P001.0450;00420 P001.0472;00484 P001.0582;00606 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-9948771) 67108864, degreeTerms% "00038 1;00041 -1;00175 -1;00300 -1;00484 -1;00606 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00041 P001.0442;00175 P001.0583;00300 P001.0445;00484 P001.0582;00606 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-151683) 16777216, degreeTerms% "00245 1;00249 -1;00822 -1;01258 -1;01387 -1;02164 -1;01968 -1;02253 -1;02737 -1;03069 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00249 P001.0464;00822 P001.0452;01258 P001.0453;01387 P001.0454;02164 P001.0455;01968 P001.0456;02253 P001.0457;02737 P001.0458;03069 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1798999) 67108864, degreeTerms% "00245 1;00248 -1;00870 -1;01258 -1;01916 -1;02164 -1;01418 -1;02253 -1;02777 -1;03069 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00248 P001.0464;00870 P001.0465;01258 P001.0453;01916 P001.0461;02164 P001.0455;01418 P001.0466;02253 P001.0457;02777 P001.0463;03069 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1325335) 33554432, degreeTerms% "00245 1;00247 -1;01093 -1;01387 -1;01916 -1;02164 -1;02518 -1;02737 -1;02777 -1;03069 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00247 P001.0464;01093 P001.0460;01387 P001.0454;01916 P001.0461;02164 P001.0455;02518 P001.0473;02737 P001.0458;02777 P001.0463;03069 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2915365) 67108864, degreeTerms% "00245 1;00246 -1;01006 -1;01968 -1;01418 -1;02253 -1;02518 -1;02737 -1;02777 -1;03069 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00246 P001.0464;01006 P001.0474;01968 P001.0456;01418 P001.0466;02253 P001.0457;02518 P001.0473;02737 P001.0458;02777 P001.0463;03069 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4200507) 67108864, degreeTerms% "00037 1;00043 -1;00133 -1;00299 -1;00418 -1;00605 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00043 P001.0442;00133 P001.0448;00299 P001.0445;00418 P001.0449;00605 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8323059) 67108864, degreeTerms% "00037 1;00040 -1;00173 -1;00299 -1;00477 -1;00605 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00040 P001.0442;00173 P001.0583;00299 P001.0445;00477 P001.0582;00605 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-193279) 1048576, degreeTerms% "00037 1;00038 -1;00245 -1;00418 -1;00477 -1;00605 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00038 P001.0442;00245 P001.0450;00418 P001.0449;00477 P001.0582;00605 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-400545) 67108864, degreeTerms% "00127 1;00134 -1;00734 -1;00955 -1;00888 -1;01537 -1;00953 -1;01633 -1;01536 -1;01787 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00134 P001.0448;00734 P001.0584;00888 P001.0585;00953 P001.0586;01536 P001.0587;00955 P001.0588;01537 P001.0589;01633 P001.0590;01787 P001.0591"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (10385) 8388608, degreeTerms% "00127 1;00128 -1;00821 -1;00955 -1;01289 -1;01537 -1;01385 -1;01633 -1;01706 -1;01787 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00128 P001.0448;00821 P001.0592;00955 P001.0588;01289 P001.0593;01537 P001.0589;01385 P001.0594;01633 P001.0590;01706 P001.0595;01787 P001.0591"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (929891) 67108864, degreeTerms% "00127 1;00131 -1;00761 -1;00888 -1;01289 -1;01537 -1;01288 -1;01536 -1;01706 -1;01787 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00131 P001.0448;00761 P001.0596;00888 P001.0585;01288 P001.0597;01536 P001.0587;01289 P001.0593;01537 P001.0589;01706 P001.0595;01787 P001.0591"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (844635) 33554432, degreeTerms% "00127 1;00129 -1;00818 -1;00953 -1;01385 -1;01633 -1;01288 -1;01536 -1;01706 -1;01787 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00129 P001.0448;00818 P001.0598;00953 P001.0586;01288 P001.0597;01536 P001.0587;01385 P001.0594;01633 P001.0590;01706 P001.0595;01787 P001.0591"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (119773) 67108864, degreeTerms% "00817 1;00822 -1;03816 -1;04029 -1;04103 -1;04601 -1;04788 -1;05310 -1;05587 -1;06514 -1;04821 -1;05345 -1;05622 -1;06556 -1;07161 -1;07534 -1;07684 -1;08046 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00822 P001.0452;03816 P001.0501;04029 P001.0502;04103 P001.0503;04601 P001.0504;04788 P001.0486;05310 P001.0488;05587 P001.0490;06514 P001.0492;04821 P001.0505;05345 P001.0506;05622 P001.0507;06556 P001.0508;07161 P001.0494;07534 P001.0496;07684 P001.0498;08046 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2772723) 67108864, degreeTerms% "00817 1;00821 -1;03887 -1;04029 -1;04519 -1;04601 -1;05018 -1;05310 -1;06262 -1;06514 -1;05050 -1;05345 -1;06304 -1;06556 -1;07444 -1;07534 -1;07846 -1;08046 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00821 P001.0452;03887 P001.0509;04029 P001.0502;04519 P001.0510;04601 P001.0504;05018 P001.0487;05310 P001.0488;06262 P001.0491;06514 P001.0492;05050 P001.0511;05345 P001.0506;06304 P001.0512;06556 P001.0508;07444 P001.0495;07534 P001.0496;07846 P001.0499;08046 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (597683) 33554432, degreeTerms% "00817 1;00820 -1;03928 -1;04103 -1;04519 -1;04601 -1;05415 -1;05587 -1;06262 -1;06514 -1;05453 -1;05622 -1;06304 -1;06556 -1;07600 -1;07684 -1;07846 -1;08046 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00820 P001.0452;03928 P001.0513;04103 P001.0503;04519 P001.0510;04601 P001.0504;05415 P001.0489;05587 P001.0490;06262 P001.0491;06514 P001.0492;05453 P001.0514;05622 P001.0507;06304 P001.0512;06556 P001.0508;07600 P001.0497;07684 P001.0498;07846 P001.0499;08046 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2966581) 67108864, degreeTerms% "00817 1;00819 -1;04700 -1;04788 -1;05018 -1;05310 -1;05415 -1;05587 -1;06262 -1;06514 -1;07043 -1;07161 -1;07444 -1;07534 -1;07600 -1;07684 -1;07846 -1;08046 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00819 P001.0452;04700 P001.0485;04788 P001.0486;05018 P001.0487;05310 P001.0488;05415 P001.0489;05587 P001.0490;06262 P001.0491;06514 P001.0492;07043 P001.0493;07161 P001.0494;07444 P001.0495;07534 P001.0496;07600 P001.0497;07684 P001.0498;07846 P001.0499;08046 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4388115) 67108864, degreeTerms% "00817 1;00818 -1;04731 -1;04821 -1;05050 -1;05345 -1;05453 -1;05622 -1;06304 -1;06556 -1;07043 -1;07161 -1;07444 -1;07534 -1;07600 -1;07684 -1;07846 -1;08046 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00818 P001.0452;04731 P001.0515;04821 P001.0505;05050 P001.0511;05345 P001.0506;05453 P001.0514;05622 P001.0507;06304 P001.0512;06556 P001.0508;07043 P001.0493;07161 P001.0494;07444 P001.0495;07534 P001.0496;07600 P001.0497;07684 P001.0498;07846 P001.0499;08046 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (48493) 8388608, degreeTerms% "00126 1;00133 -1;00733 -1;00887 -1;00952 -2;01535 -2;01631 -1;01786 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00133 P001.0448;00733 P003.1205;00887 P001.0585;00952 P001.0586;01535 P001.0587;00952 P003.1206;01535 P001.0589;01631 P001.0590;01786 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (828835) 67108864, degreeTerms% "00126 1;00130 -1;00760 -1;00887 -1;01287 -2;01535 -2;01705 -1;01786 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00130 P001.0448;00760 P001.0596;00887 P001.0585;01287 P001.0597;01535 P001.0587;01287 P001.0593;01535 P001.0589;01705 P001.0595;01786 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-187213) 33554432, degreeTerms% "00126 1;00127 -1;00817 -1;00952 -1;01287 -1;01535 -1;01383 -1;01631 -1;01705 -1;01786 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00127 P001.0471;00817 P001.0598;00952 P001.0586;01287 P001.0597;01535 P001.0587;01383 P001.0594;01631 P001.0590;01705 P001.0595;01786 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-187213) 33554432, degreeTerms% "00126 1;00127 -1;00817 -1;00952 -1;01287 -1;01535 -1;01383 -1;01631 -1;01705 -1;01786 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00127 P001.0471;00817 P001.0598;00952 P001.0586;01287 P001.0597;01535 P001.0587;01383 P001.0594;01631 P001.0590;01705 P001.0595;01786 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-193055) 8388608, degreeTerms% "00727 1;00734 -1;03788 -1;03857 -1;03835 -1;04152 -1;03855 -2;04183 -2;04151 -2;04396 -2;04181 -1;04427 -1;04395 -1;04475 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00734 P003.1205;03788 P004.1369;03835 P003.1208;03855 P003.1209;04151 P003.1210;03855 P003.1211;04151 P003.1212;04181 P003.1213;04395 P003.1214;03857 P004.1370;04152 P003.1216;04183 P003.1217;04396 P003.1218;04183 P003.1219;04396 P003.1220;04427 P003.1221;04475 P003.1222"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (53435) 67108864, degreeTerms% "00727 1;00728 -1;03815 -1;03857 -1;04070 -1;04152 -1;04101 -2;04183 -2;04320 -2;04396 -2;04351 -1;04427 -1;04449 -1;04475 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00728 P003.1205;03815 P004.1371;03857 P004.1370;04070 P003.1227;04152 P003.1216;04101 P003.1234;04183 P003.1217;04320 P003.1228;04396 P003.1218;04101 P004.1295;04183 P003.1219;04320 P003.1229;04396 P003.1220;04351 P003.1235;04427 P003.1221;04449 P003.1230;04475 P003.1222"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (510331) 67108864, degreeTerms% "00727 1;00731 -1;03796 -1;03835 -1;04070 -1;04152 -1;04069 -2;04151 -2;04320 -2;04396 -2;04319 -1;04395 -1;04449 -1;04475 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00731 P003.1205;03796 P003.1223;03835 P003.1208;04069 P003.1224;04151 P003.1210;04069 P003.1225;04151 P003.1212;04319 P003.1226;04395 P003.1214;04070 P003.1227;04152 P003.1216;04320 P003.1228;04396 P003.1218;04320 P003.1229;04396 P003.1220;04449 P003.1230;04475 P003.1222"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-109825) 67108864, degreeTerms% "00727 1;00729 -1;03812 -1;03855 -1;04101 -1;04183 -1;04069 -1;04151 -1;04320 -1;04396 -1;04099 -1;04181 -1;04351 -1;04427 -1;04319 -1;04395 -1;04449 -1;04475 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00729 P004.1372;03812 P003.1232;03855 P003.1209;04069 P003.1224;04151 P003.1210;04099 P003.1233;04181 P003.1213;04319 P003.1226;04395 P003.1214;04101 P003.1234;04183 P003.1217;04320 P003.1228;04396 P003.1218;04351 P003.1235;04427 P003.1221;04449 P003.1230;04475 P003.1222"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-109825) 67108864, degreeTerms% "00727 1;00729 -1;03812 -1;03855 -1;04101 -1;04183 -1;04069 -1;04151 -1;04320 -1;04396 -1;04099 -1;04181 -1;04351 -1;04427 -1;04319 -1;04395 -1;04449 -1;04475 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00729 P004.1372;03812 P003.1232;03855 P003.1209;04069 P003.1224;04151 P003.1210;04099 P003.1233;04181 P003.1213;04319 P003.1226;04395 P003.1214;04101 P003.1234;04183 P003.1217;04320 P003.1228;04396 P003.1218;04351 P003.1235;04427 P003.1221;04449 P003.1230;04475 P003.1222"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1042492596587273677631432068300708303) 24288266630011289939358529204009304064, degreeTerms% "03811 1;03816 -1;15944 -1;15984 -1;15996 -1;16158 -1;16191 -1;16317 -1;16360 -1;16594 -1;16196 -2;16322 -2;16365 -2;16600 -2;16802 -2;17093 -2;17148 -2;17367 -2;16808 -1;17100 -1;17155 -1;17375 -1;17474 -1;17536 -1;17562 -1;17619 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03816 P001.0501;15944 P004.1304;15984 P004.1305;15996 P004.1306;16158 P004.1307;16191 P004.1308;16317 P004.1309;16360 P004.1310;16594 P004.1311;16196 P004.1312;16322 P004.1313;16365 P004.1314;16600 P004.1315;16802 P004.1316;17093 P004.1317;17148 P004.1318;17367 P004.1319;16196 P004.1320;16322 P004.1321;16365 P004.1322;16600 P004.1323;16802 P004.1324;17093 P004.1325;17148 P004.1326;17367 P004.1327;16808 P004.1328;17100 P004.1329;17155 P004.1330;17375 P004.1331;17474 P004.1332;17536 P004.1333;17562 P004.1334;17619 P004.1335"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-47139031106913055732738442820771961) 1734876187857949281382752086000664576, degreeTerms% "03811 1;03815 -1;15959 -1;15984 -1;16144 -1;16158 -1;16266 -1;16317 -1;16557 -1;16594 -1;16271 -2;16322 -2;16563 -2;16600 -2;17062 -2;17093 -2;17328 -2;17367 -2;17069 -1;17100 -1;17336 -1;17375 -1;17521 -1;17536 -1;17588 -1;17619 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03815 P001.0501;15959 P004.1336;15984 P004.1305;16144 P004.1337;16158 P004.1307;16266 P004.1338;16317 P004.1309;16557 P004.1339;16594 P004.1311;16271 P004.1340;16322 P004.1313;16563 P004.1341;16600 P004.1315;17062 P004.1342;17093 P004.1317;17328 P004.1343;17367 P004.1319;16271 P004.1344;16322 P004.1321;16563 P004.1345;16600 P004.1323;17062 P004.1346;17093 P004.1325;17328 P004.1347;17367 P004.1327;17069 P004.1348;17100 P004.1329;17336 P004.1349;17375 P004.1331;17521 P004.1350;17536 P004.1333;17588 P004.1351;17619 P004.1335"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-93798133245968923056670216622317231) 12144133315005644969679264602004652032, degreeTerms% "03811 1;03814 -1;15968 -1;15996 -1;16144 -1;16158 -1;16333 -1;16360 -1;16557 -1;16594 -1;16339 -2;16365 -2;16563 -2;16600 -2;17117 -2;17148 -2;17328 -2;17367 -2;17124 -1;17155 -1;17336 -1;17375 -1;17547 -1;17562 -1;17588 -1;17619 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03814 P001.0501;15968 P004.1352;15996 P004.1306;16144 P004.1337;16158 P004.1307;16333 P004.1365;16360 P004.1310;16557 P004.1339;16594 P004.1311;16339 P004.1373;16365 P004.1314;16563 P004.1341;16600 P004.1315;17117 P004.1355;17148 P004.1318;17328 P004.1343;17367 P004.1319;16339 P004.1374;16365 P004.1322;16563 P004.1345;16600 P004.1323;17117 P004.1357;17148 P004.1326;17328 P004.1347;17367 P004.1327;17124 P004.1358;17155 P004.1330;17336 P004.1349;17375 P004.1331;17547 P004.1359;17562 P004.1334;17588 P004.1351;17619 P004.1335"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-101653668775829832550333352491822003) 16192177753340859959572352802672869376, degreeTerms% "03811 1;03813 -1;16176 -1;16191 -1;16266 -1;16317 -1;16333 -1;16360 -1;16557 -1;16594 -1;16778 -2;16802 -2;17062 -2;17093 -2;17117 -2;17148 -2;17328 -2;17367 -2;17456 -1;17474 -1;17521 -1;17536 -1;17547 -1;17562 -1;17588 -1;17619 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03813 P001.0501;16176 P004.1375;16191 P004.1308;16266 P004.1338;16317 P004.1309;16333 P004.1365;16360 P004.1310;16557 P004.1339;16594 P004.1311;16778 P004.1362;16802 P004.1316;17062 P004.1342;17093 P004.1317;17117 P004.1355;17148 P004.1318;17328 P004.1343;17367 P004.1319;16778 P004.1363;16802 P004.1324;17062 P004.1346;17093 P004.1325;17117 P004.1357;17148 P004.1326;17328 P004.1347;17367 P004.1327;17456 P004.1364;17474 P004.1332;17521 P004.1350;17536 P004.1333;17547 P004.1359;17562 P004.1334;17588 P004.1351;17619 P004.1335"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (369507) 33554432, degreeTerms% "03811 1;03812 -1;16181 -1;16196 -1;16271 -1;16322 -1;16339 -1;16365 -1;16563 -1;16600 -1;16778 -1;16802 -1;17062 -1;17093 -1;17117 -1;17148 -1;17328 -1;17367 -1;16784 -1;16808 -1;17069 -1;17100 -1;17124 -1;17155 -1;17336 -1;17375 -1;17456 -1;17474 -1;17521 -1;17536 -1;17547 -1;17562 -1;17588 -1;17619 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03812 P004.1366;16181 P004.1367;16196 P004.1312;16271 P004.1340;16322 P004.1313;16339 P004.1373;16365 P004.1314;16563 P004.1341;16600 P004.1315;16778 P004.1362;16802 P004.1316;17062 P004.1342;17093 P004.1317;17117 P004.1355;17148 P004.1318;17328 P004.1343;17367 P004.1319;16784 P004.1368;16808 P004.1328;17069 P004.1348;17100 P004.1329;17124 P004.1358;17155 P004.1330;17336 P004.1349;17375 P004.1331;17456 P004.1364;17474 P004.1332;17521 P004.1350;17536 P004.1333;17547 P004.1359;17562 P004.1334;17588 P004.1351;17619 P004.1335"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (369507) 33554432, degreeTerms% "03811 1;03812 -1;16181 -1;16196 -1;16271 -1;16322 -1;16339 -1;16365 -1;16563 -1;16600 -1;16778 -1;16802 -1;17062 -1;17093 -1;17117 -1;17148 -1;17328 -1;17367 -1;16784 -1;16808 -1;17069 -1;17100 -1;17124 -1;17155 -1;17336 -1;17375 -1;17456 -1;17474 -1;17521 -1;17536 -1;17547 -1;17562 -1;17588 -1;17619 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03812 P004.1366;16181 P004.1367;16196 P004.1312;16271 P004.1340;16322 P004.1313;16339 P004.1373;16365 P004.1314;16563 P004.1341;16600 P004.1315;16778 P004.1362;16802 P004.1316;17062 P004.1342;17093 P004.1317;17117 P004.1355;17148 P004.1318;17328 P004.1343;17367 P004.1319;16784 P004.1368;16808 P004.1328;17069 P004.1348;17100 P004.1329;17124 P004.1358;17155 P004.1330;17336 P004.1349;17375 P004.1331;17456 P004.1364;17474 P004.1332;17521 P004.1350;17536 P004.1333;17547 P004.1359;17562 P004.1334;17588 P004.1351;17619 P004.1335"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10212685) 67108864, degreeTerms% "00062 1;00066 -1;00157 -1;00358 -2;00630 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00066 P001.0442;00157 P001.0448;00358 P001.0445;00358 P001.0449;00630 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8849053) 67108864, degreeTerms% "00062 1;00063 -1;00210 -1;00358 -1;00509 -1;00630 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00063 P001.0599;00210 P001.0444;00358 P001.0445;00509 P001.0446;00630 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-8849053) 67108864, degreeTerms% "00062 1;00063 -1;00210 -1;00358 -1;00509 -1;00630 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00063 P001.0599;00210 P001.0444;00358 P001.0445;00509 P001.0446;00630 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-303109) 33554432, degreeTerms% "00151 1;00158 -1;00746 -1;00967 -1;00920 -2;01574 -2;01553 -1;01803 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00158 P001.0448;00746 P001.0584;00920 P001.0585;00920 P001.0586;01553 P001.0587;00967 P001.0588;01574 P001.0589;01574 P001.0590;01803 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (191199) 67108864, degreeTerms% "00151 1;00152 -1;00837 -1;00967 -1;01326 -2;01574 -2;01722 -1;01803 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00152 P001.0448;00837 P001.0592;00967 P001.0588;01326 P001.0593;01574 P001.0589;01326 P001.0594;01574 P001.0590;01722 P001.0595;01803 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (690609) 33554432, degreeTerms% "00151 1;00154 -1;00781 -1;00920 -1;01326 -1;01574 -1;01305 -1;01553 -1;01722 -1;01803 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00154 P001.0600;00781 P001.0596;00920 P001.0585;01305 P001.0597;01553 P001.0587;01326 P001.0593;01574 P001.0589;01722 P001.0595;01803 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (690609) 33554432, degreeTerms% "00151 1;00154 -1;00781 -1;00920 -1;01326 -1;01574 -1;01305 -1;01553 -1;01722 -1;01803 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00154 P001.0600;00781 P001.0596;00920 P001.0585;01305 P001.0597;01553 P001.0587;01326 P001.0593;01574 P001.0589;01722 P001.0595;01803 P001.0591"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-790485) 67108864, degreeTerms% "00834 1;00838 -1;03822 -1;04035 -1;04108 -1;04606 -1;04801 -2;05317 -2;05594 -2;06521 -2;07167 -1;07540 -1;07690 -1;08052 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00838 P001.0452;03822 P001.0501;04035 P001.0502;04108 P001.0503;04606 P001.0504;04801 P001.0486;05317 P001.0488;05594 P001.0490;06521 P001.0492;04801 P001.0505;05317 P001.0506;05594 P001.0507;06521 P001.0508;07167 P001.0494;07540 P001.0496;07690 P001.0498;08052 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1453363) 67108864, degreeTerms% "00834 1;00837 -1;03892 -1;04035 -1;04524 -1;04606 -1;05025 -2;05317 -2;06269 -2;06521 -2;07450 -1;07540 -1;07852 -1;08052 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00837 P001.0452;03892 P001.0509;04035 P001.0502;04524 P001.0510;04606 P001.0504;05025 P001.0487;05317 P001.0488;06269 P001.0491;06521 P001.0492;05025 P001.0511;05317 P001.0506;06269 P001.0512;06521 P001.0508;07450 P001.0495;07540 P001.0496;07852 P001.0499;08052 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1153877) 16777216, degreeTerms% "00834 1;00836 -1;03934 -1;04108 -1;04524 -1;04606 -1;05427 -2;05594 -2;06269 -2;06521 -2;07606 -1;07690 -1;07852 -1;08052 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00836 P001.0452;03934 P001.0513;04108 P001.0503;04524 P001.0510;04606 P001.0504;05427 P001.0489;05594 P001.0490;06269 P001.0491;06521 P001.0492;05427 P001.0514;05594 P001.0507;06269 P001.0512;06521 P001.0508;07606 P001.0497;07690 P001.0498;07852 P001.0499;08052 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (173863) 16777216, degreeTerms% "00834 1;00835 -1;04712 -1;04801 -1;05025 -1;05317 -1;05427 -1;05594 -1;06269 -1;06521 -1;07049 -1;07167 -1;07450 -1;07540 -1;07606 -1;07690 -1;07852 -1;08052 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00835 P001.0484;04712 P001.0485;04801 P001.0486;05025 P001.0487;05317 P001.0488;05427 P001.0489;05594 P001.0490;06269 P001.0491;06521 P001.0492;07049 P001.0493;07167 P001.0494;07450 P001.0495;07540 P001.0496;07606 P001.0497;07690 P001.0498;07852 P001.0499;08052 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (173863) 16777216, degreeTerms% "00834 1;00835 -1;04712 -1;04801 -1;05025 -1;05317 -1;05427 -1;05594 -1;06269 -1;06521 -1;07049 -1;07167 -1;07450 -1;07540 -1;07606 -1;07690 -1;07852 -1;08052 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00835 P001.0484;04712 P001.0485;04801 P001.0486;05025 P001.0487;05317 P001.0488;05427 P001.0489;05594 P001.0490;06269 P001.0491;06521 P001.0492;07049 P001.0493;07167 P001.0494;07450 P001.0495;07540 P001.0496;07606 P001.0497;07690 P001.0498;07852 P001.0499;08052 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4337909) 67108864, degreeTerms% "00150 1;00157 -1;00745 -1;00919 -2;01552 -1;00965 -1;01572 -2;01802 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00157 P001.0448;00745 P003.1205;00919 P001.0585;00919 P001.0586;01552 P001.0587;00965 P003.1206;01572 P001.0589;01572 P001.0590;01802 P001.0591"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4713005) 67108864, degreeTerms% "00150 1;00153 -1;00780 -1;00919 -1;01304 -1;01552 -1;01324 -1;01572 -1;01721 -1;01802 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00153 P001.0600;00780 P001.0596;00919 P001.0585;01304 P001.0597;01552 P001.0587;01324 P001.0593;01572 P001.0589;01721 P001.0595;01802 P001.0591"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01584
end
