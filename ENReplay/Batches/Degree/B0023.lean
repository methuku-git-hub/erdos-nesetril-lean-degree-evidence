module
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

noncomputable def row0 : WeightedRow := ⟨mkRat (-309991) 67108864, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03792, EN.Certificate.DegreeTransfer.P004.m1297), (EN.Certificate.SharedKeys.v15945, EN.Certificate.DegreeTransfer.P004.m1298), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1240), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1299), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1248), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1300), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1256), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16071, EN.Certificate.DegreeTransfer.P004.m1301), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P003.m1264), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16131, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-2695395) 67108864, #[(⟨2, 1, 0, 0, #[1, 3]⟩, 1), (⟨2, 1, 0, 0, #[1, 4]⟩, -1), (⟨3, 3, 0, 0, #[3, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 3, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00009, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00045, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00089, EN.Certificate.DegreeTransfer.P001.m0443)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-187145) 8388608, #[(⟨2, 1, 0, 0, #[1, 3]⟩, 1), (⟨2, 1, 0, 0, #[2, 3]⟩, -1), (⟨3, 3, 0, 0, #[1, 3, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 3, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00011, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00036, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00089, EN.Certificate.DegreeTransfer.P001.m0443)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-803699) 67108864, #[(⟨3, 3, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 4, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00026, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00176, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00288, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00479, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00584, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (534891) 67108864, #[(⟨3, 3, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00036, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00125, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00288, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00401, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00584, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-5919945) 67108864, #[(⟨3, 3, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 3, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00025, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00218, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00401, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00479, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00584, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-2637871) 67108864, #[(⟨3, 3, 0, 0, #[2, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00045, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00135, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00302, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00419, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (1871527) 67108864, #[(⟨3, 3, 0, 0, #[2, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00042, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00179, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00302, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00488, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-10084255) 67108864, #[(⟨3, 3, 0, 0, #[2, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00041, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00246, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00419, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00488, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (14219) 33554432, #[(⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00176, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00764, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01118, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01842, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02048, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-415859) 16777216, #[(⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00179, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00759, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01118, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01847, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02048, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02625, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-2566355) 67108864, #[(⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00174, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01017, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01847, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02048, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02625, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (1620349) 33554432, #[(⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00175, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01006, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01842, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02625, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (451671) 33554432, #[(⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00135, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00735, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00890, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00954, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00954, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01632, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01788, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-1134715) 33554432, #[(⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00132, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00763, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00890, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01707, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01788, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (1793463) 67108864, #[(⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00131, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00819, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00954, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01384, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01632, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01707, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01788, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (1793463) 67108864, #[(⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00131, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00819, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00954, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01384, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01632, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01707, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01788, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (92513) 67108864, #[(⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00764, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03799, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03972, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04565, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04756, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04756, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07134, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07502, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-5912135) 67108864, #[(⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00763, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03875, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v03972, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04496, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04565, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07412, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07502, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (947529) 67108864, #[(⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00762, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03902, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04496, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04565, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07569, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (299581) 67108864, #[(⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00761, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04700, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04756, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07016, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07134, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07412, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07502, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07569, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (299581) 67108864, #[(⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00761, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04700, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04756, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07016, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07134, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07412, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07502, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07569, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (30997) 8388608, #[(⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -3), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00735, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03789, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v03837, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1215), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04426, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04476, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (491473) 33554432, #[(⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00732, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03798, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03837, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04450, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04476, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-1030383) 67108864, #[(⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00731, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03813, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04350, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04426, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04450, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04476, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1030383) 67108864, #[(⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00731, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03813, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04350, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04426, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04450, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04476, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-1030383) 67108864, #[(⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00731, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03813, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04350, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04426, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04450, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04476, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-446269759043706632298028250077221233) 48576533260022579878717058408018608128, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03799, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15941, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15975, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16152, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17470, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17531, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17557, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (24931940439194045355824952517049123) 48576533260022579878717058408018608128, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03798, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15956, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15975, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16140, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16152, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17516, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17531, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17585, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-1816996484838477502383722489818835057) 48576533260022579878717058408018608128, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03797, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15964, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16140, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16152, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1354), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1356), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17557, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17585, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-16465505405039376410184013542280819) 8096088876670429979786176401336434688, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03796, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16176, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17452, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17470, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17516, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17531, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17557, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17585, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-136483) 67108864, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03796, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16176, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17452, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17470, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17516, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17531, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17557, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17585, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-136483) 67108864, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03796, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16176, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17452, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17470, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17516, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17531, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17557, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17585, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17616, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (4893707) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00067, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00159, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00359, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00361, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00631, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (1966439) 33554432, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00064, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00213, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00361, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00510, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00631, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-9843095) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00065, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00211, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00359, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00510, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00631, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-1673641) 33554432, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00214, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00785, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01161, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02085, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01878, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02121, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02661, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-1765101) 67108864, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00213, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00796, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01161, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01863, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02085, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01339, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02121, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (1177481) 16777216, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00212, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01038, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01863, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02085, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02538, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02661, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (1708931) 67108864, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00211, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01045, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01878, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01339, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02121, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02538, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02661, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-164471) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00159, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00747, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00921, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00923, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01554, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00966, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01573, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01804, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-3972543) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00155, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00784, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00923, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01306, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01554, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01327, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01723, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01804, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (725991) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00156, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00782, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00921, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01306, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01554, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01325, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01573, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01723, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01804, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (2427279) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00154, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00835, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00966, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01325, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01573, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01327, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01723, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01804, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (872203) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00785, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03805, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03985, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04577, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04763, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05233, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05552, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04769, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07141, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07509, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-3137011) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00784, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03881, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v03985, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04502, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04577, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05000, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05233, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06227, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07419, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07509, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-88025) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00783, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03909, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04502, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04577, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05420, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05552, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06227, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07576, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (228873) 16777216, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00782, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04705, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04763, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05000, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05233, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05420, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05552, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07023, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07141, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07419, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07509, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07576, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-2374179) 67108864, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00781, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04712, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04769, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06227, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07023, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07141, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07419, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07509, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07576, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-362143) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00747, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03793, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v03845, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03847, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04158, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03861, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03861, EN.Certificate.DegreeTransfer.P003.m1215), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04187, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04407, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04409, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04481, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-237027) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00743, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03804, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03847, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04076, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04158, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04333, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04409, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04455, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04481, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (10525) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00744, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03802, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03845, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04076, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04158, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04081, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04081, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04331, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04407, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04455, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04481, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-139245) 8388608, #[(⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00742, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v03819, EN.Certificate.DegreeTransfer.P004.m1294), (EN.Certificate.SharedKeys.v03861, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04081, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04105, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04187, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04331, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04407, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04333, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04409, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04455, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04481, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-139245) 8388608, #[(⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00742, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v03819, EN.Certificate.DegreeTransfer.P004.m1294), (EN.Certificate.SharedKeys.v03861, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04081, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04105, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04187, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04331, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04407, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04333, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04409, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04455, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04481, EN.Certificate.DegreeTransfer.P003.m1222)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-350490783527005152305270925492811535) 13856374333745918986868891555570122752, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03805, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15942, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15977, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16154, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16187, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16306, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16355, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16188, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16188, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16799, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17089, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17471, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17532, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (51884124829957665153760229228376697) 1732046791718239873358611444446265344, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03804, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15957, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15977, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16141, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16154, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16261, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16306, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17058, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17089, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17517, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17532, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17586, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (255427341727375580293695622661026391) 6928187166872959493434445777785061376, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03803, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15965, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16141, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16154, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16334, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16355, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1354), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1356), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17586, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (1330555) 67108864, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2355, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03802, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v16177, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16187, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16261, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16306, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16334, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16355, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16774, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16774, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17453, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17471, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17517, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17532, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17586, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (1168307) 67108864, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03801, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16178, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16188, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1354), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16774, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16775, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16799, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17058, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17089, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17453, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17471, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17517, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17532, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17586, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (1168307) 67108864, #[(⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03801, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16178, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16188, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1354), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16774, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16775, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16799, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17058, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17089, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17453, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17471, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17517, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17532, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17586, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17617, EN.Certificate.DegreeTransfer.P004.m1335)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-1541435) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 4]⟩, -1), (⟨4, 13, 0, 2, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 3, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00051, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00199, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00347, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00492, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00613, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (267351) 8388608, #[(⟨3, 3, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00059, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00146, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00331, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00347, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00613, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-468499) 16777216, #[(⟨3, 3, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00054, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00183, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00331, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00492, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00613, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-1925027) 67108864, #[(⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00199, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00801, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01155, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01858, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02079, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01350, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02127, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02716, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03043, EN.Certificate.DegreeTransfer.P001.m0459)]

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
