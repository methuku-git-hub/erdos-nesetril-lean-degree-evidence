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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P029
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-309991) 67108864, degreeTerms% "03791 1;03792 -1;15945 -1;15953 -1;15993 -2;16007 -2;16066 -1;16080 -1;15997 -2;16011 -2;16067 -4;16081 -4;16109 -2;16122 -2;16071 -1;16085 -1;16110 -2;16123 -2;16131 -1;16137 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03792 P004.1297;15945 P004.1298;15953 P003.1240;15993 P003.1270;16007 P003.1241;15993 P004.1286;16007 P003.1242;16066 P003.1271;16080 P003.1243;15997 P004.1299;16011 P003.1248;16067 P003.1274;16081 P003.1249;16067 P004.1288;16081 P003.1250;16109 P003.1275;16122 P003.1251;15997 P004.1300;16011 P003.1256;16067 P003.1278;16081 P003.1257;16067 P004.1290;16081 P003.1258;16109 P003.1279;16122 P003.1259;16071 P004.1301;16085 P003.1264;16110 P004.1282;16123 P003.1265;16110 P004.1292;16123 P003.1266;16131 P004.1283;16137 P003.1267"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_31_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00008 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2695395) 67108864, degreeTerms% "00008 1;00009 -1;00045 -1;00089 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00009 P001.0469;00045 P001.0470;00089 P001.0443"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00008 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-187145) 8388608, degreeTerms% "00008 1;00011 -1;00036 -1;00089 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00011 P001.0469;00036 P001.0442;00089 P001.0443"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00024 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-803699) 67108864, degreeTerms% "00024 1;00026 -1;00176 -1;00288 -1;00479 -1;00584 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00026 P001.0442;00176 P001.0444;00288 P001.0445;00479 P001.0446;00584 P001.0447"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00024 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (534891) 67108864, degreeTerms% "00024 1;00036 -1;00125 -1;00288 -1;00401 -1;00584 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00036 P001.0442;00125 P001.0448;00288 P001.0445;00401 P001.0449;00584 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00024 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5919945) 67108864, degreeTerms% "00024 1;00025 -1;00218 -1;00479 -1;00401 -1;00584 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00025 P001.0442;00218 P001.0450;00401 P001.0449;00479 P001.0446;00584 P001.0447"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00040 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2637871) 67108864, degreeTerms% "00040 1;00045 -1;00135 -1;00302 -1;00419 -1;00607 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00045 P001.0442;00135 P001.0448;00302 P001.0445;00419 P001.0449;00607 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00040 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1871527) 67108864, degreeTerms% "00040 1;00042 -1;00179 -1;00302 -1;00488 -1;00607 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00042 P001.0442;00179 P001.0583;00302 P001.0445;00488 P001.0582;00607 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00040 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-10084255) 67108864, degreeTerms% "00040 1;00041 -1;00246 -1;00419 -1;00488 -1;00607 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00041 P001.0442;00246 P001.0450;00419 P001.0449;00488 P001.0582;00607 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00173 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (14219) 33554432, degreeTerms% "00173 1;00176 -1;00764 -1;01118 -1;01292 -1;02048 -1;01842 -1;02042 -1;02640 -1;03028 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00176 P001.0464;00764 P001.0465;01118 P001.0453;01842 P001.0461;02042 P001.0455;01292 P001.0466;02048 P001.0457;02640 P001.0463;03028 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00173 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-415859) 16777216, degreeTerms% "00173 1;00179 -1;00759 -1;01118 -1;01847 -1;02048 -1;01281 -1;02042 -1;02625 -1;03028 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00179 P001.0464;00759 P001.0452;01118 P001.0453;01281 P001.0454;02042 P001.0455;01847 P001.0456;02048 P001.0457;02625 P001.0458;03028 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00173 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2566355) 67108864, degreeTerms% "00173 1;00174 -1;01017 -1;01292 -1;01847 -1;02048 -1;02518 -1;02640 -1;02625 -1;03028 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00174 P001.0464;01017 P001.0468;01847 P001.0456;01292 P001.0466;02048 P001.0457;02518 P001.0462;02625 P001.0458;02640 P001.0463;03028 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00173 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1620349) 33554432, degreeTerms% "00173 1;00175 -1;01006 -1;01842 -1;01281 -1;02042 -1;02518 -1;02640 -1;02625 -1;03028 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00175 P001.0464;01006 P001.0460;01281 P001.0454;01842 P001.0461;02042 P001.0455;02518 P001.0462;02625 P001.0458;02640 P001.0463;03028 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00130 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (451671) 33554432, degreeTerms% "00130 1;00135 -1;00735 -1;00890 -1;00954 -2;01538 -2;01632 -1;01788 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00135 P001.0448;00735 P003.1205;00890 P001.0585;00954 P001.0586;01538 P001.0587;00954 P003.1206;01538 P001.0589;01632 P001.0590;01788 P001.0591"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00130 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1134715) 33554432, degreeTerms% "00130 1;00132 -1;00763 -1;00890 -1;01290 -2;01538 -2;01707 -1;01788 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00132 P001.0448;00763 P001.0596;00890 P001.0585;01290 P001.0597;01538 P001.0587;01290 P001.0593;01538 P001.0589;01707 P001.0595;01788 P001.0591"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00130 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1793463) 67108864, degreeTerms% "00130 1;00131 -1;00819 -1;00954 -1;01290 -1;01538 -1;01384 -1;01632 -1;01707 -1;01788 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00131 P001.0471;00819 P001.0598;00954 P001.0586;01290 P001.0597;01538 P001.0587;01384 P001.0594;01632 P001.0590;01707 P001.0595;01788 P001.0591"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00130 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1793463) 67108864, degreeTerms% "00130 1;00131 -1;00819 -1;00954 -1;01290 -1;01538 -1;01384 -1;01632 -1;01707 -1;01788 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00131 P001.0471;00819 P001.0598;00954 P001.0586;01290 P001.0597;01538 P001.0587;01384 P001.0594;01632 P001.0590;01707 P001.0595;01788 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00760 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (92513) 67108864, degreeTerms% "00760 1;00764 -1;03799 -1;03972 -1;04073 -1;04565 -1;04756 -2;05219 -2;05545 -2;06465 -2;07134 -1;07502 -1;07653 -1;08026 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00764 P001.0452;03799 P001.0501;03972 P001.0502;04073 P001.0503;04565 P001.0504;04756 P001.0486;05219 P001.0488;05545 P001.0490;06465 P001.0492;04756 P001.0505;05219 P001.0506;05545 P001.0507;06465 P001.0508;07134 P001.0494;07502 P001.0496;07653 P001.0498;08026 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00760 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5912135) 67108864, degreeTerms% "00760 1;00763 -1;03875 -1;03972 -1;04496 -1;04565 -1;04993 -2;05219 -2;06213 -2;06465 -2;07412 -1;07502 -1;07826 -1;08026 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00763 P001.0452;03875 P001.0519;03972 P001.0502;04496 P001.0510;04565 P001.0504;04993 P001.0520;05219 P001.0488;06213 P001.0491;06465 P001.0492;04993 P001.0521;05219 P001.0506;06213 P001.0512;06465 P001.0508;07412 P001.0495;07502 P001.0496;07826 P001.0499;08026 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00760 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (947529) 67108864, degreeTerms% "00760 1;00762 -1;03902 -1;04073 -1;04496 -1;04565 -1;05415 -2;05545 -2;06213 -2;06465 -2;07569 -1;07653 -1;07826 -1;08026 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00762 P001.0452;03902 P001.0513;04073 P001.0503;04496 P001.0510;04565 P001.0504;05415 P004.1302;05545 P001.0490;06213 P001.0491;06465 P001.0492;05415 P004.1303;05545 P001.0507;06213 P001.0512;06465 P001.0508;07569 P001.0497;07653 P001.0498;07826 P001.0499;08026 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00760 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (299581) 67108864, degreeTerms% "00760 1;00761 -1;04700 -1;04756 -1;04993 -1;05219 -1;05415 -1;05545 -1;06213 -1;06465 -1;07016 -1;07134 -1;07412 -1;07502 -1;07569 -1;07653 -1;07826 -1;08026 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00761 P001.0484;04700 P001.0522;04756 P001.0486;04993 P001.0520;05219 P001.0488;05415 P004.1302;05545 P001.0490;06213 P001.0491;06465 P001.0492;07016 P001.0493;07134 P001.0494;07412 P001.0495;07502 P001.0496;07569 P001.0497;07653 P001.0498;07826 P001.0499;08026 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00760 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (299581) 67108864, degreeTerms% "00760 1;00761 -1;04700 -1;04756 -1;04993 -1;05219 -1;05415 -1;05545 -1;06213 -1;06465 -1;07016 -1;07134 -1;07412 -1;07502 -1;07569 -1;07653 -1;07826 -1;08026 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00761 P001.0484;04700 P001.0522;04756 P001.0486;04993 P001.0520;05219 P001.0488;05415 P004.1302;05545 P001.0490;06213 P001.0491;06465 P001.0492;07016 P001.0493;07134 P001.0494;07412 P001.0495;07502 P001.0496;07569 P001.0497;07653 P001.0498;07826 P001.0499;08026 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00730 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (30997) 8388608, degreeTerms% "00730 1;00735 -1;03789 -1;03837 -1;03856 -3;04153 -3;04182 -3;04397 -3;04426 -1;04476 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00735 P003.1205;03789 P003.1207;03837 P003.1208;03856 P003.1209;04153 P003.1210;03856 P003.1211;04153 P003.1212;04182 P003.1213;04397 P003.1214;03856 P003.1215;04153 P003.1216;04182 P003.1217;04397 P003.1218;04182 P003.1219;04397 P003.1220;04426 P003.1221;04476 P003.1222"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00730 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (491473) 33554432, degreeTerms% "00730 1;00732 -1;03798 -1;03837 -1;04071 -3;04153 -3;04321 -3;04397 -3;04450 -1;04476 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00732 P003.1205;03798 P003.1223;03837 P003.1208;04071 P003.1224;04153 P003.1210;04071 P003.1225;04153 P003.1212;04321 P003.1226;04397 P003.1214;04071 P003.1227;04153 P003.1216;04321 P003.1228;04397 P003.1218;04321 P003.1229;04397 P003.1220;04450 P003.1230;04476 P003.1222"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00730 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1030383) 67108864, degreeTerms% "00730 1;00731 -1;03813 -1;03856 -1;04071 -1;04153 -1;04100 -2;04182 -2;04321 -2;04397 -2;04350 -1;04426 -1;04450 -1;04476 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00731 P003.1231;03813 P003.1232;03856 P003.1209;04071 P003.1224;04153 P003.1210;04100 P003.1233;04182 P003.1213;04321 P003.1226;04397 P003.1214;04100 P003.1234;04182 P003.1217;04321 P003.1228;04397 P003.1218;04350 P003.1235;04426 P003.1221;04450 P003.1230;04476 P003.1222"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00730 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1030383) 67108864, degreeTerms% "00730 1;00731 -1;03813 -1;03856 -1;04071 -1;04153 -1;04100 -2;04182 -2;04321 -2;04397 -2;04350 -1;04426 -1;04450 -1;04476 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00731 P003.1231;03813 P003.1232;03856 P003.1209;04071 P003.1224;04153 P003.1210;04100 P003.1233;04182 P003.1213;04321 P003.1226;04397 P003.1214;04100 P003.1234;04182 P003.1217;04321 P003.1228;04397 P003.1218;04350 P003.1235;04426 P003.1221;04450 P003.1230;04476 P003.1222"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00730 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1030383) 67108864, degreeTerms% "00730 1;00731 -1;03813 -1;03856 -1;04071 -1;04153 -1;04100 -2;04182 -2;04321 -2;04397 -2;04350 -1;04426 -1;04450 -1;04476 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00731 P003.1231;03813 P003.1232;03856 P003.1209;04071 P003.1224;04153 P003.1210;04100 P003.1233;04182 P003.1213;04321 P003.1226;04397 P003.1214;04100 P003.1234;04182 P003.1217;04321 P003.1228;04397 P003.1218;04350 P003.1235;04426 P003.1221;04450 P003.1230;04476 P003.1222"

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
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-446269759043706632298028250077221233) 48576533260022579878717058408018608128, degreeTerms% "03795 1;03799 -1;15941 -1;15975 -1;15991 -1;16152 -1;16186 -3;16304 -3;16354 -3;16587 -3;16797 -3;17087 -3;17142 -3;17360 -3;17470 -1;17531 -1;17557 -1;17616 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03799 P001.0501;15941 P004.1304;15975 P004.1305;15991 P004.1306;16152 P004.1307;16186 P004.1308;16304 P004.1309;16354 P004.1310;16587 P004.1311;16186 P004.1312;16304 P004.1313;16354 P004.1314;16587 P004.1315;16797 P004.1316;17087 P004.1317;17142 P004.1318;17360 P004.1319;16186 P004.1320;16304 P004.1321;16354 P004.1322;16587 P004.1323;16797 P004.1324;17087 P004.1325;17142 P004.1326;17360 P004.1327;16797 P004.1328;17087 P004.1329;17142 P004.1330;17360 P004.1331;17470 P004.1332;17531 P004.1333;17557 P004.1334;17616 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (24931940439194045355824952517049123) 48576533260022579878717058408018608128, degreeTerms% "03795 1;03798 -1;15956 -1;15975 -1;16140 -1;16152 -1;16260 -3;16304 -3;16550 -3;16587 -3;17056 -3;17087 -3;17321 -3;17360 -3;17516 -1;17531 -1;17585 -1;17616 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03798 P001.0501;15956 P004.1336;15975 P004.1305;16140 P004.1337;16152 P004.1307;16260 P004.1338;16304 P004.1309;16550 P004.1339;16587 P004.1311;16260 P004.1340;16304 P004.1313;16550 P004.1341;16587 P004.1315;17056 P004.1342;17087 P004.1317;17321 P004.1343;17360 P004.1319;16260 P004.1344;16304 P004.1321;16550 P004.1345;16587 P004.1323;17056 P004.1346;17087 P004.1325;17321 P004.1347;17360 P004.1327;17056 P004.1348;17087 P004.1329;17321 P004.1349;17360 P004.1331;17516 P004.1350;17531 P004.1333;17585 P004.1351;17616 P004.1335"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1816996484838477502383722489818835057) 48576533260022579878717058408018608128, degreeTerms% "03795 1;03797 -1;15964 -1;15991 -1;16140 -1;16152 -1;16333 -3;16354 -3;16550 -3;16587 -3;17111 -3;17142 -3;17321 -3;17360 -3;17542 -1;17557 -1;17585 -1;17616 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03797 P001.0501;15964 P004.1352;15991 P004.1306;16140 P004.1337;16152 P004.1307;16333 P004.1353;16354 P004.1310;16550 P004.1339;16587 P004.1311;16333 P004.1354;16354 P004.1314;16550 P004.1341;16587 P004.1315;17111 P004.1355;17142 P004.1318;17321 P004.1343;17360 P004.1319;16333 P004.1356;16354 P004.1322;16550 P004.1345;16587 P004.1323;17111 P004.1357;17142 P004.1326;17321 P004.1347;17360 P004.1327;17111 P004.1358;17142 P004.1330;17321 P004.1349;17360 P004.1331;17542 P004.1359;17557 P004.1334;17585 P004.1351;17616 P004.1335"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-16465505405039376410184013542280819) 8096088876670429979786176401336434688, degreeTerms% "03795 1;03796 -1;16176 -1;16186 -1;16260 -1;16304 -1;16333 -1;16354 -1;16550 -1;16587 -1;16773 -2;16797 -2;17056 -2;17087 -2;17111 -2;17142 -2;17321 -2;17360 -2;17452 -1;17470 -1;17516 -1;17531 -1;17542 -1;17557 -1;17585 -1;17616 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03796 P004.1360;16176 P004.1361;16186 P004.1308;16260 P004.1338;16304 P004.1309;16333 P004.1353;16354 P004.1310;16550 P004.1339;16587 P004.1311;16773 P004.1362;16797 P004.1316;17056 P004.1342;17087 P004.1317;17111 P004.1355;17142 P004.1318;17321 P004.1343;17360 P004.1319;16773 P004.1363;16797 P004.1324;17056 P004.1346;17087 P004.1325;17111 P004.1357;17142 P004.1326;17321 P004.1347;17360 P004.1327;17452 P004.1364;17470 P004.1332;17516 P004.1350;17531 P004.1333;17542 P004.1359;17557 P004.1334;17585 P004.1351;17616 P004.1335"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-136483) 67108864, degreeTerms% "03795 1;03796 -1;16176 -1;16186 -1;16260 -1;16304 -1;16333 -1;16354 -1;16550 -1;16587 -1;16773 -2;16797 -2;17056 -2;17087 -2;17111 -2;17142 -2;17321 -2;17360 -2;17452 -1;17470 -1;17516 -1;17531 -1;17542 -1;17557 -1;17585 -1;17616 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03796 P004.1360;16176 P004.1361;16186 P004.1308;16260 P004.1338;16304 P004.1309;16333 P004.1353;16354 P004.1310;16550 P004.1339;16587 P004.1311;16773 P004.1362;16797 P004.1316;17056 P004.1342;17087 P004.1317;17111 P004.1355;17142 P004.1318;17321 P004.1343;17360 P004.1319;16773 P004.1363;16797 P004.1324;17056 P004.1346;17087 P004.1325;17111 P004.1357;17142 P004.1326;17321 P004.1347;17360 P004.1327;17452 P004.1364;17470 P004.1332;17516 P004.1350;17531 P004.1333;17542 P004.1359;17557 P004.1334;17585 P004.1351;17616 P004.1335"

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

end EN.Certificate.ReplayDegreeRows.Rows01488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03795 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-136483) 67108864, degreeTerms% "03795 1;03796 -1;16176 -1;16186 -1;16260 -1;16304 -1;16333 -1;16354 -1;16550 -1;16587 -1;16773 -2;16797 -2;17056 -2;17087 -2;17111 -2;17142 -2;17321 -2;17360 -2;17452 -1;17470 -1;17516 -1;17531 -1;17542 -1;17557 -1;17585 -1;17616 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03796 P004.1360;16176 P004.1361;16186 P004.1308;16260 P004.1338;16304 P004.1309;16333 P004.1353;16354 P004.1310;16550 P004.1339;16587 P004.1311;16773 P004.1362;16797 P004.1316;17056 P004.1342;17087 P004.1317;17111 P004.1355;17142 P004.1318;17321 P004.1343;17360 P004.1319;16773 P004.1363;16797 P004.1324;17056 P004.1346;17087 P004.1325;17111 P004.1357;17142 P004.1326;17321 P004.1347;17360 P004.1327;17452 P004.1364;17470 P004.1332;17516 P004.1350;17531 P004.1333;17542 P004.1359;17557 P004.1334;17585 P004.1351;17616 P004.1335"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00063 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4893707) 67108864, degreeTerms% "00063 1;00067 -1;00159 -1;00361 -1;00359 -1;00631 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00067 P001.0442;00159 P001.0448;00359 P001.0445;00361 P001.0449;00631 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00063 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1966439) 33554432, degreeTerms% "00063 1;00064 -1;00213 -1;00361 -1;00510 -1;00631 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00064 P001.0442;00213 P001.0450;00361 P001.0449;00510 P001.0446;00631 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00063 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9843095) 67108864, degreeTerms% "00063 1;00065 -1;00211 -1;00359 -1;00510 -1;00631 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00065 P001.0442;00211 P001.0444;00359 P001.0445;00510 P001.0446;00631 P001.0447"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1673641) 33554432, degreeTerms% "00210 1;00214 -1;00785 -1;01161 -1;01329 -1;02085 -1;01878 -1;02121 -1;02661 -1;03048 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00214 P001.0464;00785 P001.0452;01161 P001.0453;01329 P001.0454;02085 P001.0455;01878 P001.0456;02121 P001.0457;02661 P001.0458;03048 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1765101) 67108864, degreeTerms% "00210 1;00213 -1;00796 -1;01161 -1;01863 -1;02085 -1;01339 -1;02121 -1;02701 -1;03048 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00213 P001.0464;00796 P001.0465;01161 P001.0453;01863 P001.0461;02085 P001.0455;01339 P001.0466;02121 P001.0457;02701 P001.0463;03048 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1177481) 16777216, degreeTerms% "00210 1;00212 -1;01038 -1;01329 -1;01863 -1;02085 -1;02538 -1;02661 -1;02701 -1;03048 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00212 P001.0464;01038 P001.0460;01329 P001.0454;01863 P001.0461;02085 P001.0455;02538 P001.0467;02661 P001.0458;02701 P001.0463;03048 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1708931) 67108864, degreeTerms% "00210 1;00211 -1;01045 -1;01878 -1;01339 -1;02121 -1;02538 -1;02661 -1;02701 -1;03048 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00211 P001.0464;01045 P001.0468;01878 P001.0456;01339 P001.0466;02121 P001.0457;02538 P001.0467;02661 P001.0458;02701 P001.0463;03048 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00153 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-164471) 67108864, degreeTerms% "00153 1;00159 -1;00747 -1;00923 -1;00921 -1;01554 -1;00966 -1;01575 -1;01573 -1;01804 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00159 P001.0448;00747 P003.1205;00921 P001.0585;00923 P001.0586;01554 P001.0587;00966 P003.1206;01573 P001.0589;01575 P001.0590;01804 P001.0591"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00153 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3972543) 67108864, degreeTerms% "00153 1;00155 -1;00784 -1;00923 -1;01306 -1;01554 -1;01327 -1;01575 -1;01723 -1;01804 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00155 P001.0448;00784 P001.0598;00923 P001.0586;01306 P001.0597;01554 P001.0587;01327 P001.0594;01575 P001.0590;01723 P001.0595;01804 P001.0591"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00153 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (725991) 67108864, degreeTerms% "00153 1;00156 -1;00782 -1;00921 -1;01306 -1;01554 -1;01325 -1;01573 -1;01723 -1;01804 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00156 P001.0448;00782 P001.0596;00921 P001.0585;01306 P001.0597;01554 P001.0587;01325 P001.0593;01573 P001.0589;01723 P001.0595;01804 P001.0591"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00153 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2427279) 67108864, degreeTerms% "00153 1;00154 -1;00835 -1;00966 -1;01327 -1;01575 -1;01325 -1;01573 -1;01723 -1;01804 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00154 P001.0448;00835 P001.0592;00966 P003.1206;01325 P001.0593;01573 P001.0589;01327 P001.0594;01575 P001.0590;01723 P001.0595;01804 P001.0591"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00780 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (872203) 33554432, degreeTerms% "00780 1;00785 -1;03805 -1;03985 -1;04085 -1;04577 -1;04763 -1;05233 -1;05552 -1;06472 -1;04769 -1;05240 -1;05559 -1;06479 -1;07141 -1;07509 -1;07660 -1;08033 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00785 P001.0452;03805 P001.0501;03985 P001.0502;04085 P001.0503;04577 P001.0504;04763 P001.0486;05233 P001.0488;05552 P001.0490;06472 P001.0492;04769 P001.0505;05240 P001.0506;05559 P001.0507;06479 P001.0508;07141 P001.0494;07509 P001.0496;07660 P001.0498;08033 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3137011) 33554432, degreeTerms% "00780 1;00784 -1;03881 -1;03985 -1;04502 -1;04577 -1;05000 -1;05233 -1;06220 -1;06472 -1;05007 -1;05240 -1;06227 -1;06479 -1;07419 -1;07509 -1;07833 -1;08033 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00784 P001.0452;03881 P001.0509;03985 P001.0502;04502 P001.0510;04577 P001.0504;05000 P001.0487;05233 P001.0488;06220 P001.0491;06472 P001.0492;05007 P001.0511;05240 P001.0506;06227 P001.0512;06479 P001.0508;07419 P001.0495;07509 P001.0496;07833 P001.0499;08033 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-88025) 33554432, degreeTerms% "00780 1;00783 -1;03909 -1;04085 -1;04502 -1;04577 -1;05420 -1;05552 -1;06220 -1;06472 -1;05427 -1;05559 -1;06227 -1;06479 -1;07576 -1;07660 -1;07833 -1;08033 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00783 P001.0452;03909 P001.0513;04085 P001.0503;04502 P001.0510;04577 P001.0504;05420 P001.0489;05552 P001.0490;06220 P001.0491;06472 P001.0492;05427 P004.1303;05559 P001.0507;06227 P001.0512;06479 P001.0508;07576 P001.0497;07660 P001.0498;07833 P001.0499;08033 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00780 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (228873) 16777216, degreeTerms% "00780 1;00782 -1;04705 -1;04763 -1;05000 -1;05233 -1;05420 -1;05552 -1;06220 -1;06472 -1;07023 -1;07141 -1;07419 -1;07509 -1;07576 -1;07660 -1;07833 -1;08033 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00782 P001.0452;04705 P001.0522;04763 P001.0486;05000 P001.0487;05233 P001.0488;05420 P001.0489;05552 P001.0490;06220 P001.0491;06472 P001.0492;07023 P001.0493;07141 P001.0494;07419 P001.0495;07509 P001.0496;07576 P001.0497;07660 P001.0498;07833 P001.0499;08033 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00780 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2374179) 67108864, degreeTerms% "00780 1;00781 -1;04712 -1;04769 -1;05007 -1;05240 -1;05427 -1;05559 -1;06227 -1;06479 -1;07023 -1;07141 -1;07419 -1;07509 -1;07576 -1;07660 -1;07833 -1;08033 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00781 P001.0452;04712 P001.0515;04769 P001.0505;05007 P001.0511;05240 P001.0506;05427 P004.1303;05559 P001.0507;06227 P001.0512;06479 P001.0508;07023 P001.0493;07141 P001.0494;07419 P001.0495;07509 P001.0496;07576 P001.0497;07660 P001.0498;07833 P001.0499;08033 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00741 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-362143) 33554432, degreeTerms% "00741 1;00747 -1;03793 -1;03847 -1;03845 -1;04158 -1;03861 -2;04165 -2;04163 -2;04403 -2;04187 -1;04409 -1;04407 -1;04481 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00747 P003.1205;03793 P003.1207;03845 P003.1208;03847 P003.1209;04158 P003.1210;03861 P003.1211;04163 P003.1212;04165 P003.1213;04403 P003.1214;03861 P003.1215;04163 P003.1216;04165 P003.1217;04403 P003.1218;04187 P003.1219;04407 P003.1220;04409 P003.1221;04481 P003.1222"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00741 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-237027) 33554432, degreeTerms% "00741 1;00743 -1;03804 -1;03847 -1;04076 -1;04158 -1;04083 -2;04165 -2;04327 -2;04403 -2;04333 -1;04409 -1;04455 -1;04481 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00743 P003.1205;03804 P003.1232;03847 P003.1209;04076 P003.1224;04158 P003.1210;04083 P003.1233;04165 P003.1213;04327 P003.1226;04403 P003.1214;04083 P003.1234;04165 P003.1217;04327 P003.1228;04403 P003.1218;04333 P003.1235;04409 P003.1221;04455 P003.1230;04481 P003.1222"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00741 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (10525) 67108864, degreeTerms% "00741 1;00744 -1;03802 -1;03845 -1;04076 -1;04158 -1;04081 -2;04163 -2;04327 -2;04403 -2;04331 -1;04407 -1;04455 -1;04481 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00744 P003.1205;03802 P003.1223;03845 P003.1208;04076 P003.1224;04158 P003.1210;04081 P003.1225;04163 P003.1212;04327 P003.1226;04403 P003.1214;04081 P003.1227;04163 P003.1216;04327 P003.1228;04403 P003.1218;04331 P003.1229;04407 P003.1220;04455 P003.1230;04481 P003.1222"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-139245) 8388608, degreeTerms% "00741 1;00742 -1;03819 -1;03861 -1;04083 -1;04165 -1;04081 -1;04163 -1;04327 -1;04403 -1;04105 -1;04187 -1;04333 -1;04409 -1;04331 -1;04407 -1;04455 -1;04481 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00742 P001.0584;03819 P004.1294;03861 P003.1211;04081 P003.1225;04163 P003.1212;04083 P003.1233;04165 P003.1213;04327 P003.1226;04403 P003.1214;04105 P004.1295;04187 P003.1219;04331 P003.1229;04407 P003.1220;04333 P003.1235;04409 P003.1221;04455 P003.1230;04481 P003.1222"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-139245) 8388608, degreeTerms% "00741 1;00742 -1;03819 -1;03861 -1;04083 -1;04165 -1;04081 -1;04163 -1;04327 -1;04403 -1;04105 -1;04187 -1;04333 -1;04409 -1;04331 -1;04407 -1;04455 -1;04481 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00742 P001.0584;03819 P004.1294;03861 P003.1211;04081 P003.1225;04163 P003.1212;04083 P003.1233;04165 P003.1213;04327 P003.1226;04403 P003.1214;04105 P004.1295;04187 P003.1219;04331 P003.1229;04407 P003.1220;04333 P003.1235;04409 P003.1221;04455 P003.1230;04481 P003.1222"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-350490783527005152305270925492811535) 13856374333745918986868891555570122752, degreeTerms% "03800 1;03805 -1;15942 -1;15977 -1;15993 -1;16154 -1;16187 -1;16306 -1;16355 -1;16588 -1;16188 -2;16307 -2;16356 -2;16589 -2;16798 -2;17088 -2;17143 -2;17361 -2;16799 -1;17089 -1;17144 -1;17362 -1;17471 -1;17532 -1;17558 -1;17617 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03805 P001.0501;15942 P004.1304;15977 P004.1305;15993 P004.1306;16154 P004.1307;16187 P004.1308;16306 P004.1309;16355 P004.1310;16588 P004.1311;16188 P004.1312;16307 P004.1313;16356 P004.1314;16589 P004.1315;16798 P004.1316;17088 P004.1317;17143 P004.1318;17361 P004.1319;16188 P004.1320;16307 P004.1321;16356 P004.1322;16589 P004.1323;16798 P004.1324;17088 P004.1325;17143 P004.1326;17361 P004.1327;16799 P004.1328;17089 P004.1329;17144 P004.1330;17362 P004.1331;17471 P004.1332;17532 P004.1333;17558 P004.1334;17617 P004.1335"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (51884124829957665153760229228376697) 1732046791718239873358611444446265344, degreeTerms% "03800 1;03804 -1;15957 -1;15977 -1;16141 -1;16154 -1;16261 -1;16306 -1;16551 -1;16588 -1;16262 -2;16307 -2;16552 -2;16589 -2;17057 -2;17088 -2;17322 -2;17361 -2;17058 -1;17089 -1;17323 -1;17362 -1;17517 -1;17532 -1;17586 -1;17617 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03804 P001.0501;15957 P004.1336;15977 P004.1305;16141 P004.1337;16154 P004.1307;16261 P004.1338;16306 P004.1309;16551 P004.1339;16588 P004.1311;16262 P004.1340;16307 P004.1313;16552 P004.1341;16589 P004.1315;17057 P004.1342;17088 P004.1317;17322 P004.1343;17361 P004.1319;16262 P004.1344;16307 P004.1321;16552 P004.1345;16589 P004.1323;17057 P004.1346;17088 P004.1325;17322 P004.1347;17361 P004.1327;17058 P004.1348;17089 P004.1329;17323 P004.1349;17362 P004.1331;17517 P004.1350;17532 P004.1333;17586 P004.1351;17617 P004.1335"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (255427341727375580293695622661026391) 6928187166872959493434445777785061376, degreeTerms% "03800 1;03803 -1;15965 -1;15993 -1;16141 -1;16154 -1;16334 -1;16355 -1;16551 -1;16588 -1;16335 -2;16356 -2;16552 -2;16589 -2;17112 -2;17143 -2;17322 -2;17361 -2;17113 -1;17144 -1;17323 -1;17362 -1;17543 -1;17558 -1;17586 -1;17617 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03803 P001.0501;15965 P004.1352;15993 P004.1306;16141 P004.1337;16154 P004.1307;16334 P004.1365;16355 P004.1310;16551 P004.1339;16588 P004.1311;16335 P004.1354;16356 P004.1314;16552 P004.1341;16589 P004.1315;17112 P004.1355;17143 P004.1318;17322 P004.1343;17361 P004.1319;16335 P004.1356;16356 P004.1322;16552 P004.1345;16589 P004.1323;17112 P004.1357;17143 P004.1326;17322 P004.1347;17361 P004.1327;17113 P004.1358;17144 P004.1330;17323 P004.1349;17362 P004.1331;17543 P004.1359;17558 P004.1334;17586 P004.1351;17617 P004.1335"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1330555) 67108864, degreeTerms% "03800 1;03802 -1;16177 -1;16187 -1;16261 -1;16306 -1;16334 -1;16355 -1;16551 -1;16588 -1;16774 -2;16798 -2;17057 -2;17088 -2;17112 -2;17143 -2;17322 -2;17361 -2;17453 -1;17471 -1;17517 -1;17532 -1;17543 -1;17558 -1;17586 -1;17617 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03802 P001.0501;16177 P004.1361;16187 P004.1308;16261 P004.1338;16306 P004.1309;16334 P004.1365;16355 P004.1310;16551 P004.1339;16588 P004.1311;16774 P004.1362;16798 P004.1316;17057 P004.1342;17088 P004.1317;17112 P004.1355;17143 P004.1318;17322 P004.1343;17361 P004.1319;16774 P004.1363;16798 P004.1324;17057 P004.1346;17088 P004.1325;17112 P004.1357;17143 P004.1326;17322 P004.1347;17361 P004.1327;17453 P004.1364;17471 P004.1332;17517 P004.1350;17532 P004.1333;17543 P004.1359;17558 P004.1334;17586 P004.1351;17617 P004.1335"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1168307) 67108864, degreeTerms% "03800 1;03801 -1;16178 -1;16188 -1;16262 -1;16307 -1;16335 -1;16356 -1;16552 -1;16589 -1;16774 -1;16798 -1;17057 -1;17088 -1;17112 -1;17143 -1;17322 -1;17361 -1;16775 -1;16799 -1;17058 -1;17089 -1;17113 -1;17144 -1;17323 -1;17362 -1;17453 -1;17471 -1;17517 -1;17532 -1;17543 -1;17558 -1;17586 -1;17617 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03801 P004.1366;16178 P004.1367;16188 P004.1312;16262 P004.1340;16307 P004.1313;16335 P004.1354;16356 P004.1314;16552 P004.1341;16589 P004.1315;16774 P004.1362;16798 P004.1316;17057 P004.1342;17088 P004.1317;17112 P004.1355;17143 P004.1318;17322 P004.1343;17361 P004.1319;16775 P004.1368;16799 P004.1328;17058 P004.1348;17089 P004.1329;17113 P004.1358;17144 P004.1330;17323 P004.1349;17362 P004.1331;17453 P004.1364;17471 P004.1332;17517 P004.1350;17532 P004.1333;17543 P004.1359;17558 P004.1334;17586 P004.1351;17617 P004.1335"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03800 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1168307) 67108864, degreeTerms% "03800 1;03801 -1;16178 -1;16188 -1;16262 -1;16307 -1;16335 -1;16356 -1;16552 -1;16589 -1;16774 -1;16798 -1;17057 -1;17088 -1;17112 -1;17143 -1;17322 -1;17361 -1;16775 -1;16799 -1;17058 -1;17089 -1;17113 -1;17144 -1;17323 -1;17362 -1;17453 -1;17471 -1;17517 -1;17532 -1;17543 -1;17558 -1;17586 -1;17617 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03801 P004.1366;16178 P004.1367;16188 P004.1312;16262 P004.1340;16307 P004.1313;16335 P004.1354;16356 P004.1314;16552 P004.1341;16589 P004.1315;16774 P004.1362;16798 P004.1316;17057 P004.1342;17088 P004.1317;17112 P004.1355;17143 P004.1318;17322 P004.1343;17361 P004.1319;16775 P004.1368;16799 P004.1328;17058 P004.1348;17089 P004.1329;17113 P004.1358;17144 P004.1330;17323 P004.1349;17362 P004.1331;17453 P004.1364;17471 P004.1332;17517 P004.1350;17532 P004.1333;17543 P004.1359;17558 P004.1334;17586 P004.1351;17617 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00050 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1541435) 67108864, degreeTerms% "00050 1;00051 -1;00199 -1;00347 -1;00492 -1;00613 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00051 P001.0442;00199 P001.0450;00347 P001.0449;00492 P001.0446;00613 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00050 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (267351) 8388608, degreeTerms% "00050 1;00059 -1;00146 -1;00347 -1;00331 -1;00613 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00059 P001.0442;00146 P001.0448;00331 P001.0445;00347 P001.0449;00613 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00050 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-468499) 16777216, degreeTerms% "00050 1;00054 -1;00183 -1;00492 -1;00331 -1;00613 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00054 P001.0442;00183 P001.0444;00331 P001.0445;00492 P001.0446;00613 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1925027) 67108864, degreeTerms% "00196 1;00199 -1;00801 -1;01155 -1;01350 -1;02127 -1;01858 -1;02079 -1;02716 -1;03043 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00199 P001.0464;00801 P001.0465;01155 P001.0453;01858 P001.0461;02079 P001.0455;01350 P001.0466;02127 P001.0457;02716 P001.0463;03043 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01520
end
