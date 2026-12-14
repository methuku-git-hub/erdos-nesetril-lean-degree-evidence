module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3084933) 67108864, degreeTerms% "00074 1;00075 -1;00450 -1;00595 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00075 P001.0443;00450 P001.0483;00579 P001.0482;00595 P001.0479;00683 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-259685) 33554432, degreeTerms% "00270 1;00290 -1;00877 -1;01447 -1;01521 -1;02277 -1;02423 -1;02788 -1;02925 -1;03336 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00290 P001.0481;00877 P001.0566;01447 P001.0524;01521 P001.0525;02277 P001.0526;02423 P003.0965;02788 P001.0528;02925 P001.0529;03336 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-296853) 33554432, degreeTerms% "00270 1;00280 -1;01108 -1;01447 -1;02029 -1;02277 -1;02555 -1;02788 -1;03090 -1;03336 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00280 P001.0481;01108 P001.0572;01447 P001.0524;02029 P001.0532;02277 P001.0526;02555 P001.0573;02788 P001.0528;03090 P001.0534;03336 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (979249) 67108864, degreeTerms% "00270 1;00274 -1;01163 -1;01521 -1;02029 -1;02277 -1;02720 -1;02925 -1;03090 -1;03336 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00274 P001.0481;01163 P001.0535;01521 P001.0525;02029 P001.0532;02277 P001.0526;02720 P001.0536;02925 P001.0529;03090 P001.0534;03336 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1266981) 33554432, degreeTerms% "00270 1;00271 -1;01969 -1;02423 -1;02555 -1;02788 -1;02720 -1;02925 -1;03090 -1;03336 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00271 P001.0481;01969 P001.0537;02423 P003.0965;02555 P001.0573;02788 P001.0528;02720 P001.0536;02925 P001.0529;03090 P001.0534;03336 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3304253) 67108864, degreeTerms% "01955 1;01956 -1;06030 -1;07219 -1;09511 -1;09803 -1;09578 -1;09950 -1;12751 -1;13060 -1;12288 -1;12337 -1;12518 -1;12588 -1;12568 -1;12712 -1;13005 -1;13364 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01956 P002.0921;06030 P002.0951;12288 R004.1381;07219 P002.0942;12337 P002.0931;09511 P002.0949;12518 P003.0963;09803 P002.0943;12588 P002.0933;09578 P002.0952;12568 P002.0934;09950 P002.0944;12712 P002.0935;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1226603) 33554432, degreeTerms% "01955 1;01965 -1;04784 -1;07219 -1;07099 -1;09803 -1;07158 -1;09950 -1;11983 -1;13060 -1;06163 -1;12337 -1;08804 -1;12588 -1;08867 -1;12712 -1;12102 -1;13364 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01965 P002.0921;04784 P002.0938;06163 P002.0923;07099 P002.0939;08804 P002.0925;07158 P002.0940;08867 P002.0927;11983 P002.0941;12102 P002.0929;07219 P002.0942;12337 P002.0931;09803 P002.0943;12588 P002.0933;09950 P002.0944;12712 P002.0935;13060 P002.0945;13364 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1080197) 67108864, degreeTerms% "01955 1;01961 -1;05068 -1;09511 -1;07099 -1;09803 -1;08617 -1;12751 -1;11983 -1;13060 -1;06334 -1;12518 -1;08804 -1;12588 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01961 P002.0921;05068 P002.0947;06334 P002.0924;07099 P002.0939;08804 P002.0925;08617 P002.0948;09155 P002.0928;11983 P002.0941;12102 P002.0929;09511 P002.0949;12518 P003.0963;09803 P002.0943;12588 P002.0933;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (8119) 33554432, degreeTerms% "01955 1;01958 -1;05208 -1;09578 -1;07158 -1;09950 -1;08617 -1;12751 -1;11983 -1;13060 -1;06397 -1;12568 -1;08867 -1;12712 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01958 P002.0921;05208 P002.0956;06397 P002.0926;07158 P002.0940;08867 P002.0927;08617 P002.0948;09155 P002.0928;11983 P002.0941;12102 P002.0929;09578 P002.0952;12568 P002.0934;09950 P002.0944;12712 P002.0935;12751 P002.0950;13005 P002.0936;13060 P002.0945;13364 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01955 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1311119) 67108864, degreeTerms% "01955 1;01970 -1;04539 -1;12288 -1;06163 -1;12337 -1;06334 -1;12518 -1;08804 -1;12588 -1;06397 -1;12568 -1;08867 -1;12712 -1;09155 -1;13005 -1;12102 -1;13364 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01970 P002.0921;04539 R000.0223;06163 P002.0923;06334 P002.0924;08804 P002.0925;06397 P002.0926;08867 P002.0927;09155 P002.0928;12102 P002.0929;12288 R004.1381;12337 P002.0931;12518 P003.0963;12588 P002.0933;12568 P002.0934;12712 P002.0935;13005 P002.0936;13364 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2189621) 67108864, degreeTerms% "06024 1;06030 -1;16520 -1;17288 -1;18624 -1;19529 -1;18627 -1;19540 -1;22903 -1;23267 -1;22075 -1;24281 -1;25852 -1;26745 -1;25861 -1;26763 -1;30449 -1;30932 -1;25125 -1;25155 -1;28256 -1;28312 -1;28265 -1;28331 -1;31342 -1;31691 -1;32050 -1;32121 -1;32200 -1;32321 -1;32204 -1;32325 -1;32411 -1;32517 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06030 R004.1301;16520 R004.1302;17288 R004.1303;18624 R004.1374;19529 R004.1305;18627 R004.1375;19540 R004.1307;22903 R004.1308;23267 R004.1309;22075 R004.1310;24281 R004.1311;25852 R004.1376;26745 R004.1313;25861 R004.1377;26763 R004.1315;30449 R004.1316;30932 R004.1317;25125 R004.1367;25155 R004.1319;28256 R004.1368;28312 R004.1321;28265 R004.1369;28331 R004.1323;31342 R004.1324;31691 R004.1325;32050 R004.1326;32121 R004.1327;32200 R004.1328;32321 R004.1329;32204 R004.1330;32325 R004.1331;32411 R004.1332;32517 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2797081) 33554432, degreeTerms% "06024 1;06029 -1;16722 -1;17288 -1;19391 -1;19529 -1;19395 -1;19540 -1;23208 -1;23267 -1;24164 -1;24281 -1;26514 -1;26745 -1;26532 -1;26763 -1;30880 -1;30932 -1;24543 -1;25155 -1;27510 -1;28312 -1;27527 -1;28331 -1;31639 -1;31691 -1;32078 -1;32121 -1;32255 -1;32321 -1;32259 -1;32325 -1;32459 -1;32517 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06029 R004.1301;16722 R004.1334;17288 R004.1303;19391 R004.1335;19529 R004.1305;19395 R004.1336;19540 R004.1307;23208 R004.1337;23267 R004.1309;24164 R004.1338;24281 R004.1311;26514 R004.1339;26745 R004.1313;26532 R004.1340;26763 R004.1315;30880 R004.1341;30932 R004.1317;24543 R004.1342;25155 R004.1319;27510 R004.1343;28312 R004.1321;27527 R004.1344;28331 R004.1323;31639 R004.1365;31691 R004.1325;32078 R004.1378;32121 R004.1327;32255 R004.1347;32321 R004.1329;32259 R004.1348;32325 R004.1331;32459 R004.1349;32517 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-9073693) 67108864, degreeTerms% "06024 1;06028 -1;17991 -1;18624 -1;19391 -1;19529 -1;22665 -1;22903 -1;23208 -1;23267 -1;24675 -1;25852 -1;26514 -1;26745 -1;30406 -1;30449 -1;30880 -1;30932 -1;27398 -1;28256 -1;27510 -1;28312 -1;31299 -1;31342 -1;31639 -1;31691 -1;32151 -1;32200 -1;32255 -1;32321 -1;32363 -1;32411 -1;32459 -1;32517 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06028 R004.1301;17991 R004.1351;18624 R004.1374;19391 R004.1335;19529 R004.1305;22665 R004.1352;22903 R004.1308;23208 R004.1337;23267 R004.1309;24675 R004.1353;25852 R004.1376;26514 R004.1339;26745 R004.1313;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;27398 R004.1355;28256 R004.1368;27510 R004.1343;28312 R004.1321;31299 R004.1366;31342 R004.1324;31639 R004.1365;31691 R004.1325;32151 R004.1379;32200 R004.1328;32255 R004.1347;32321 R004.1329;32363 R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (107761) 67108864, degreeTerms% "06024 1;06027 -1;18018 -1;18627 -1;19395 -1;19540 -1;22665 -1;22903 -1;23208 -1;23267 -1;24710 -1;25861 -1;26532 -1;26763 -1;30406 -1;30449 -1;30880 -1;30932 -1;27410 -1;28265 -1;27527 -1;28331 -1;31299 -1;31342 -1;31639 -1;31691 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;32411 -1;32459 -1;32517 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06027 R004.1301;18018 R004.1370;18627 R004.1375;19395 R004.1336;19540 R004.1307;22665 R004.1352;22903 R004.1308;23208 R004.1337;23267 R004.1309;24710 R004.1360;25861 R004.1377;26532 R004.1340;26763 R004.1315;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;27410 R004.1364;28265 R004.1369;27527 R004.1344;28331 R004.1323;31299 R004.1366;31342 R004.1324;31639 R004.1365;31691 R004.1325;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2584123) 33554432, degreeTerms% "06024 1;06026 -1;21639 -1;22075 -1;24164 -1;24281 -1;24675 -1;25852 -1;26514 -1;26745 -1;24710 -1;25861 -1;26532 -1;26763 -1;30406 -1;30449 -1;30880 -1;30932 -1;23497 -1;32050 -1;32078 -1;32121 -1;32151 -1;32200 -1;32255 -1;32321 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;32411 -1;32459 -1;32517 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06026 R004.1301;21639 R004.1359;22075 R004.1310;24164 R004.1338;24281 R004.1311;24675 R004.1353;25852 R004.1376;26514 R004.1339;26745 R004.1313;24710 R004.1360;25861 R004.1377;26532 R004.1340;26763 R004.1315;30406 R004.1354;30449 R004.1316;30880 R004.1341;30932 R004.1317;23497 R004.1361;32050 R004.1326;32078 R004.1378;32121 R004.1327;32151 R004.1379;32200 R004.1328;32255 R004.1347;32321 R004.1329;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06024 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2796577) 67108864, degreeTerms% "06024 1;06025 -1;22046 -1;25125 -1;24543 -1;25155 -1;27398 -1;28256 -1;27510 -1;28312 -1;27410 -1;28265 -1;27527 -1;28331 -1;31299 -1;31342 -1;31639 -1;31691 -1;23497 -1;32050 -1;32078 -1;32121 -1;32151 -1;32200 -1;32255 -1;32321 -1;32153 -1;32204 -1;32259 -1;32325 -1;32363 -1;32411 -1;32459 -1;32517 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06025 R004.1301;22046 R004.1363;25125 R004.1367;24543 R004.1342;25155 R004.1319;27398 R004.1355;28256 R004.1368;27510 R004.1343;28312 R004.1321;27410 R004.1364;28265 R004.1369;27527 R004.1344;28331 R004.1323;31299 R004.1366;31342 R004.1324;31639 R004.1365;31691 R004.1325;23497 R004.1361;32050 R004.1326;32078 R004.1378;32121 R004.1327;32151 R004.1379;32200 R004.1328;32255 R004.1347;32321 R004.1329;32153 R004.1380;32204 R004.1330;32259 R004.1348;32325 R004.1331;32363 R004.1358;32411 R004.1332;32459 R004.1349;32517 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-11029667) 67108864, degreeTerms% "00100 1;00106 -1;00317 -1;00560 -2;00706 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00106 P001.0443;00317 P001.0481;00560 P001.0478;00560 P001.0482;00706 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0569;00373 P001.0477;00560 P001.0478;00638 P001.0479;00706 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (21955) 4194304, degreeTerms% "00305 1;00318 -1;00893 -1;01463 -2;02293 -1;02452 -1;02843 -2;03357 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00318 P001.0481;00893 P001.0566;01463 P001.0524;01463 P001.0525;02293 P001.0526;02452 P003.0965;02843 P001.0528;02843 P001.0570;03357 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (392119) 67108864, degreeTerms% "00305 1;00309 -1;01121 -1;01463 -1;02050 -1;02293 -1;02589 -1;02843 -1;03111 -1;03357 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00309 P001.0571;01121 P001.0572;01463 P001.0524;02050 P001.0532;02293 P001.0526;02589 P001.0573;02843 P001.0528;03111 P001.0534;03357 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (392119) 67108864, degreeTerms% "00305 1;00309 -1;01121 -1;01463 -1;02050 -1;02293 -1;02589 -1;02843 -1;03111 -1;03357 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4197693) 33554432, degreeTerms% "00305 1;00306 -1;01986 -1;02452 -1;02589 -2;02843 -2;03111 -1;03357 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00306 P001.0481;01986 P001.0537;02452 P003.0965;02589 P001.0573;02843 P001.0528;02589 P001.0536;02843 P001.0570;03111 P001.0534;03357 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2284495) 67108864, degreeTerms% "01976 1;01977 -1;06036 -1;07224 -1;09524 -2;09824 -2;12757 -1;13066 -1;12300 -1;12350 -1;12530 -2;12609 -2;13012 -1;13371 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01977 P002.0921;06036 P002.0951;12300 R004.1381;07224 P002.0942;12350 P002.0931;09524 P002.0949;12530 P002.0932;09824 P002.0943;12609 P002.0933;09524 P002.0952;12530 P002.0934;09824 P002.0944;12609 P002.0935;12757 P002.0950;13012 P002.0936;13066 P002.0945;13371 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-579895) 33554432, degreeTerms% "01976 1;01983 -1;04791 -1;07224 -1;07112 -2;09824 -2;11989 -1;13066 -1;06170 -1;12350 -1;08818 -2;12609 -2;12109 -1;13371 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01983 P002.0921;04791 P002.0938;06170 P002.0923;07112 P002.0939;08818 P002.0925;07112 P002.0940;08818 P002.0927;11989 P002.0941;12109 P002.0929;07224 P002.0942;12350 P002.0931;09824 P002.0943;12609 P002.0933;09824 P002.0944;12609 P002.0935;13066 P002.0945;13371 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (207111) 67108864, degreeTerms% "01976 1;01979 -1;05103 -1;09524 -1;07112 -1;09824 -1;08631 -1;12757 -1;11989 -1;13066 -1;06355 -1;12530 -1;08818 -1;12609 -1;09168 -1;13012 -1;12109 -1;13371 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01979 P002.0946;05103 P002.0947;06355 P002.0924;07112 P002.0939;08818 P002.0925;08631 P002.0948;09168 P002.0928;11989 P002.0941;12109 P002.0929;09524 P002.0949;12530 P002.0932;09824 P002.0943;12609 P002.0933;12757 P002.0950;13012 P002.0936;13066 P002.0945;13371 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (207111) 67108864, degreeTerms% "01976 1;01979 -1;05103 -1;09524 -1;07112 -1;09824 -1;08631 -1;12757 -1;11989 -1;13066 -1;06355 -1;12530 -1;08818 -1;12609 -1;09168 -1;13012 -1;12109 -1;13371 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-534037) 16777216, degreeTerms% "01976 1;01987 -1;04545 -1;12300 -1;06170 -1;12350 -1;06355 -2;12530 -2;08818 -2;12609 -2;09168 -1;13012 -1;12109 -1;13371 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01987 P002.0921;04545 R000.0223;06170 P002.0923;06355 P002.0924;08818 P002.0925;06355 P002.0926;08818 P002.0927;09168 P002.0928;12109 P002.0929;12300 R004.1381;12350 P002.0931;12530 P002.0932;12609 P002.0933;12530 P002.0934;12609 P002.0935;13012 P002.0936;13371 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-13465045) 67108864, degreeTerms% "06031 1;06036 -1;16521 -1;17289 -1;18625 -2;19531 -2;22904 -1;23268 -1;22076 -1;24283 -1;25854 -2;26748 -2;30450 -1;30933 -1;25126 -1;25157 -1;28257 -2;28314 -2;31343 -1;31692 -1;32051 -1;32122 -1;32201 -2;32322 -2;32412 -1;32518 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06036 R004.1301;16521 R004.1302;17289 R004.1303;18625 R004.1374;19531 R004.1305;18625 R004.1375;19531 R004.1307;22904 R004.1308;23268 R004.1309;22076 R004.1310;24283 R004.1311;25854 R004.1376;26748 R004.1313;25854 R004.1377;26748 R004.1315;30450 R004.1316;30933 R004.1317;25126 R004.1367;25157 R004.1319;28257 R004.1368;28314 R004.1321;28257 R004.1369;28314 R004.1323;31343 R004.1324;31692 R004.1325;32051 R004.1326;32122 R004.1327;32201 R004.1328;32322 R004.1329;32201 R004.1330;32322 R004.1331;32412 R004.1332;32518 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-14203939) 67108864, degreeTerms% "06031 1;06035 -1;16723 -1;17289 -1;19392 -2;19531 -2;23209 -1;23268 -1;24165 -1;24283 -1;26517 -2;26748 -2;30881 -1;30933 -1;24544 -1;25157 -1;27512 -2;28314 -2;31640 -1;31692 -1;32079 -1;32122 -1;32256 -2;32322 -2;32460 -1;32518 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06035 R004.1301;16723 R004.1334;17289 R004.1303;19392 R004.1335;19531 R004.1305;19392 R004.1336;19531 R004.1307;23209 R004.1337;23268 R004.1309;24165 R004.1338;24283 R004.1311;26517 R004.1339;26748 R004.1313;26517 R004.1340;26748 R004.1315;30881 R004.1341;30933 R004.1317;24544 R004.1342;25157 R004.1319;27512 R004.1343;28314 R004.1321;27512 R004.1344;28314 R004.1323;31640 R004.1365;31692 R004.1325;32079 R004.1378;32122 R004.1327;32256 R004.1347;32322 R004.1329;32256 R004.1348;32322 R004.1331;32460 R004.1349;32518 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1596775) 33554432, degreeTerms% "06031 1;06034 -1;17997 -1;18625 -1;19392 -1;19531 -1;22666 -1;22904 -1;23209 -1;23268 -1;24682 -1;25854 -1;26517 -1;26748 -1;30407 -1;30450 -1;30881 -1;30933 -1;27400 -1;28257 -1;27512 -1;28314 -1;31300 -1;31343 -1;31640 -1;31692 -1;32152 -1;32201 -1;32256 -1;32322 -1;32364 -1;32412 -1;32460 -1;32518 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06034 R004.1350;17997 R004.1351;18625 R004.1374;19392 R004.1335;19531 R004.1305;22666 R004.1352;22904 R004.1308;23209 R004.1337;23268 R004.1309;24682 R004.1353;25854 R004.1376;26517 R004.1339;26748 R004.1313;30407 R004.1354;30450 R004.1316;30881 R004.1341;30933 R004.1317;27400 R004.1355;28257 R004.1368;27512 R004.1343;28314 R004.1321;31300 R004.1366;31343 R004.1324;31640 R004.1365;31692 R004.1325;32152 R004.1379;32201 R004.1328;32256 R004.1347;32322 R004.1329;32364 R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1596775) 33554432, degreeTerms% "06031 1;06034 -1;17997 -1;18625 -1;19392 -1;19531 -1;22666 -1;22904 -1;23209 -1;23268 -1;24682 -1;25854 -1;26517 -1;26748 -1;30407 -1;30450 -1;30881 -1;30933 -1;27400 -1;28257 -1;27512 -1;28314 -1;31300 -1;31343 -1;31640 -1;31692 -1;32152 -1;32201 -1;32256 -1;32322 -1;32364 -1;32412 -1;32460 -1;32518 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1283369) 67108864, degreeTerms% "06031 1;06033 -1;21640 -1;22076 -1;24165 -1;24283 -1;24682 -2;25854 -2;26517 -2;26748 -2;30407 -1;30450 -1;30881 -1;30933 -1;23498 -1;32051 -1;32079 -1;32122 -1;32152 -2;32201 -2;32256 -2;32322 -2;32364 -1;32412 -1;32460 -1;32518 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06033 R004.1301;21640 R004.1359;22076 R004.1310;24165 R004.1338;24283 R004.1311;24682 R004.1353;25854 R004.1376;26517 R004.1339;26748 R004.1313;24682 R004.1360;25854 R004.1377;26517 R004.1340;26748 R004.1315;30407 R004.1354;30450 R004.1316;30881 R004.1341;30933 R004.1317;23498 R004.1361;32051 R004.1326;32079 R004.1378;32122 R004.1327;32152 R004.1379;32201 R004.1328;32256 R004.1347;32322 R004.1329;32152 R004.1380;32201 R004.1330;32256 R004.1348;32322 R004.1331;32364 R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06031 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-14055167) 67108864, degreeTerms% "06031 1;06032 -1;22047 -1;25126 -1;24544 -1;25157 -1;27400 -2;28257 -2;27512 -2;28314 -2;31300 -1;31343 -1;31640 -1;31692 -1;23498 -1;32051 -1;32079 -1;32122 -1;32152 -2;32201 -2;32256 -2;32322 -2;32364 -1;32412 -1;32460 -1;32518 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06032 R004.1301;22047 R004.1363;25126 R004.1367;24544 R004.1342;25157 R004.1319;27400 R004.1355;28257 R004.1368;27512 R004.1343;28314 R004.1321;27400 R004.1364;28257 R004.1369;27512 R004.1344;28314 R004.1323;31300 R004.1366;31343 R004.1324;31640 R004.1365;31692 R004.1325;23498 R004.1361;32051 R004.1326;32079 R004.1378;32122 R004.1327;32152 R004.1379;32201 R004.1328;32256 R004.1347;32322 R004.1329;32152 R004.1380;32201 R004.1330;32256 R004.1348;32322 R004.1331;32364 R004.1358;32412 R004.1332;32460 R004.1349;32518 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-487107) 16777216, degreeTerms% "00329 1;00349 -1;00907 -1;01484 -1;01558 -1;02309 -1;02440 -1;02822 -1;02946 -1;03373 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00349 P001.0481;00907 P001.0523;01484 P001.0524;01558 P001.0525;02309 P001.0526;02440 P001.0527;02822 P001.0528;02946 P001.0529;03373 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-529029) 16777216, degreeTerms% "00329 1;00339 -1;01142 -1;01484 -1;02066 -1;02309 -1;02568 -1;02822 -1;03127 -1;03373 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00339 P001.0481;01142 P001.0572;01484 P001.0524;02066 P001.0532;02309 P001.0526;02568 P001.0573;02822 P001.0528;03127 P001.0534;03373 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2122719) 33554432, degreeTerms% "00329 1;00333 -1;01184 -1;01558 -1;02066 -1;02309 -1;02644 -1;02946 -1;03127 -1;03373 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00333 P001.0481;01184 P001.0535;01558 P001.0525;02066 P001.0532;02309 P001.0526;02644 P001.0536;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-310227) 67108864, degreeTerms% "00329 1;00330 -1;01879 -1;02440 -1;02568 -1;02822 -1;02644 -1;02946 -1;03127 -1;03373 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00330 P001.0481;01879 P001.0537;02440 P001.0527;02568 P001.0573;02822 P001.0528;02644 P001.0536;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (190879) 67108864, degreeTerms% "01865 1;01866 -1;06043 -1;07231 -1;09517 -1;09817 -1;09545 -1;09915 -1;12764 -1;13073 -1;12294 -1;12343 -1;12523 -1;12602 -1;12551 -1;12680 -1;12973 -1;13332 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01866 P002.0921;06043 P002.0951;12294 R004.1381;07231 P002.0942;12343 P002.0931;09517 P002.0949;12523 P002.0932;09817 P002.0943;12602 P002.0933;09545 P002.0952;12551 P002.0934;09915 P002.0944;12680 P002.0935;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4795829) 67108864, degreeTerms% "01865 1;01875 -1;04759 -1;07231 -1;07105 -1;09817 -1;07138 -1;09915 -1;11954 -1;13073 -1;06088 -1;12343 -1;08678 -1;12602 -1;08692 -1;12680 -1;12043 -1;13332 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01875 P002.0921;04759 P002.0938;06088 P002.0923;07105 P002.0939;08678 P002.0925;07138 P002.0940;08692 P002.0927;11954 P002.0941;12043 P002.0929;07231 P002.0942;12343 P002.0931;09817 P002.0943;12602 P002.0933;09915 P002.0944;12680 P002.0935;13073 P002.0945;13332 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-677319) 67108864, degreeTerms% "01865 1;01871 -1;05089 -1;09517 -1;07105 -1;09817 -1;08557 -1;12764 -1;11954 -1;13073 -1;06229 -1;12523 -1;08678 -1;12602 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01871 P002.0921;05089 P002.0947;06229 P002.0924;07105 P002.0939;08678 P002.0925;08557 P002.0948;09112 P002.0928;11954 P002.0941;12043 P002.0929;09517 P002.0949;12523 P002.0932;09817 P002.0943;12602 P002.0933;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-914043) 33554432, degreeTerms% "01865 1;01868 -1;05187 -1;09545 -1;07138 -1;09915 -1;08557 -1;12764 -1;11954 -1;13073 -1;06250 -1;12551 -1;08692 -1;12680 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01868 P002.0921;05187 P002.0956;06250 P002.0926;07138 P002.0940;08692 P002.0927;08557 P002.0948;09112 P002.0928;11954 P002.0941;12043 P002.0929;09545 P002.0952;12551 P002.0934;09915 P002.0944;12680 P002.0935;12764 P002.0950;12973 P002.0936;13073 P002.0945;13332 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01865 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (38169) 8388608, degreeTerms% "01865 1;01880 -1;04504 -1;12294 -1;06088 -1;12343 -1;06229 -1;12523 -1;08678 -1;12602 -1;06250 -1;12551 -1;08692 -1;12680 -1;09112 -1;12973 -1;12043 -1;13332 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01880 P002.0921;04504 R000.0223;06088 P002.0923;06229 P002.0924;08678 P002.0925;06250 P002.0926;08692 P002.0927;09112 P002.0928;12043 P002.0929;12294 R004.1381;12343 P002.0931;12523 P002.0932;12602 P002.0933;12551 P002.0934;12680 P002.0935;12973 P002.0936;13332 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-18531) 524288, degreeTerms% "06037 1;06043 -1;16522 -1;17290 -1;18626 -1;19532 -1;18628 -1;19541 -1;22905 -1;23269 -1;22070 -1;24282 -1;25853 -1;26747 -1;25857 -1;26759 -1;30451 -1;30934 -1;25127 -1;25158 -1;28258 -1;28315 -1;28266 -1;28332 -1;31344 -1;31693 -1;32052 -1;32123 -1;32202 -1;32323 -1;32205 -1;32326 -1;32413 -1;32519 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06043 R004.1301;16522 R004.1302;17290 R004.1303;18626 R004.1374;19532 R004.1305;18628 R004.1375;19541 R004.1307;22905 R004.1308;23269 R004.1309;22070 R004.1310;24282 R004.1311;25853 R004.1376;26747 R004.1313;25857 R004.1377;26759 R004.1315;30451 R004.1316;30934 R004.1317;25127 R004.1367;25158 R004.1319;28258 R004.1368;28315 R004.1321;28266 R004.1369;28332 R004.1323;31344 R004.1324;31693 R004.1325;32052 R004.1326;32123 R004.1327;32202 R004.1328;32323 R004.1329;32205 R004.1330;32326 R004.1331;32413 R004.1332;32519 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2187359) 33554432, degreeTerms% "06037 1;06042 -1;16724 -1;17290 -1;19393 -1;19532 -1;19397 -1;19541 -1;23210 -1;23269 -1;24160 -1;24282 -1;26516 -1;26747 -1;26528 -1;26759 -1;30882 -1;30934 -1;24545 -1;25158 -1;27513 -1;28315 -1;27528 -1;28332 -1;31641 -1;31693 -1;32062 -1;32123 -1;32257 -1;32323 -1;32260 -1;32326 -1;32461 -1;32519 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06042 R004.1301;16724 R004.1334;17290 R004.1303;19393 R004.1335;19532 R004.1305;19397 R004.1336;19541 R004.1307;23210 R004.1337;23269 R004.1309;24160 R004.1338;24282 R004.1311;26516 R004.1339;26747 R004.1313;26528 R004.1340;26759 R004.1315;30882 R004.1341;30934 R004.1317;24545 R004.1371;25158 R004.1319;27513 R004.1343;28315 R004.1321;27528 R004.1344;28332 R004.1323;31641 R004.1365;31693 R004.1325;32062 R004.1346;32123 R004.1327;32257 R004.1347;32323 R004.1329;32260 R004.1348;32326 R004.1331;32461 R004.1349;32519 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3047421) 67108864, degreeTerms% "06037 1;06041 -1;17996 -1;18626 -1;19393 -1;19532 -1;22667 -1;22905 -1;23210 -1;23269 -1;24679 -1;25853 -1;26516 -1;26747 -1;30408 -1;30451 -1;30882 -1;30934 -1;27399 -1;28258 -1;27513 -1;28315 -1;31301 -1;31344 -1;31641 -1;31693 -1;32133 -1;32202 -1;32257 -1;32323 -1;32365 -1;32413 -1;32461 -1;32519 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06041 R004.1301;17996 R004.1351;18626 R004.1374;19393 R004.1335;19532 R004.1305;22667 R004.1352;22905 R004.1308;23210 R004.1337;23269 R004.1309;24679 R004.1353;25853 R004.1376;26516 R004.1339;26747 R004.1313;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;27399 R004.1355;28258 R004.1368;27513 R004.1343;28315 R004.1321;31301 R004.1366;31344 R004.1324;31641 R004.1365;31693 R004.1325;32133 R004.1357;32202 R004.1328;32257 R004.1347;32323 R004.1329;32365 R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (501529) 33554432, degreeTerms% "06037 1;06040 -1;18017 -1;18628 -1;19397 -1;19541 -1;22667 -1;22905 -1;23210 -1;23269 -1;24704 -1;25857 -1;26528 -1;26759 -1;30408 -1;30451 -1;30882 -1;30934 -1;27404 -1;28266 -1;27528 -1;28332 -1;31301 -1;31344 -1;31641 -1;31693 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;32519 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06040 R004.1301;18017 R004.1370;18628 R004.1375;19397 R004.1336;19541 R004.1307;22667 R004.1352;22905 R004.1308;23210 R004.1337;23269 R004.1309;24704 R004.1360;25857 R004.1377;26528 R004.1340;26759 R004.1315;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;27404 R004.1364;28266 R004.1369;27528 R004.1344;28332 R004.1323;31301 R004.1366;31344 R004.1324;31641 R004.1365;31693 R004.1325;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (562215) 67108864, degreeTerms% "06037 1;06039 -1;21630 -1;22070 -1;24160 -1;24282 -1;24679 -1;25853 -1;26516 -1;26747 -1;24704 -1;25857 -1;26528 -1;26759 -1;30408 -1;30451 -1;30882 -1;30934 -1;23485 -1;32052 -1;32062 -1;32123 -1;32133 -1;32202 -1;32257 -1;32323 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;32519 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06039 R004.1301;21630 R004.1359;22070 R004.1310;24160 R004.1338;24282 R004.1311;24679 R004.1353;25853 R004.1376;26516 R004.1339;26747 R004.1313;24704 R004.1360;25857 R004.1377;26528 R004.1340;26759 R004.1315;30408 R004.1354;30451 R004.1316;30882 R004.1341;30934 R004.1317;23485 R004.1361;32052 R004.1326;32062 R004.1346;32123 R004.1327;32133 R004.1357;32202 R004.1328;32257 R004.1347;32323 R004.1329;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06037 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-165615) 16777216, degreeTerms% "06037 1;06038 -1;22041 -1;25127 -1;24545 -1;25158 -1;27399 -1;28258 -1;27513 -1;28315 -1;27404 -1;28266 -1;27528 -1;28332 -1;31301 -1;31344 -1;31641 -1;31693 -1;23485 -1;32052 -1;32062 -1;32123 -1;32133 -1;32202 -1;32257 -1;32323 -1;32136 -1;32205 -1;32260 -1;32326 -1;32365 -1;32413 -1;32461 -1;32519 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06038 R004.1301;22041 R004.1363;25127 R004.1367;24545 R004.1371;25158 R004.1319;27399 R004.1355;28258 R004.1368;27513 R004.1343;28315 R004.1321;27404 R004.1364;28266 R004.1369;27528 R004.1344;28332 R004.1323;31301 R004.1366;31344 R004.1324;31641 R004.1365;31693 R004.1325;23485 R004.1361;32052 R004.1326;32062 R004.1346;32123 R004.1327;32133 R004.1357;32202 R004.1328;32257 R004.1347;32323 R004.1329;32136 R004.1362;32205 R004.1330;32260 R004.1348;32326 R004.1331;32365 R004.1358;32413 R004.1332;32461 R004.1349;32519 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2726735) 33554432, degreeTerms% "00092 1;00093 -1;00383 -1;00550 -1;00644 -1;00697 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00093 P001.0443;00383 P001.0483;00550 P001.0482;00644 P001.0479;00697 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-11259031) 67108864, degreeTerms% "00092 1;00101 -1;00308 -1;00550 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0443;00308 P001.0481;00544 P001.0478;00550 P001.0482;00697 P001.0480"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4269325) 67108864, degreeTerms% "00092 1;00096 -1;00367 -1;00644 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00096 P001.0443;00367 P001.0477;00544 P001.0478;00644 P001.0479;00697 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1142585) 33554432, degreeTerms% "00364 1;00384 -1;00926 -1;01500 -1;01579 -1;02325 -1;02464 -1;02885 -1;03001 -1;03444 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00384 P001.0481;00926 P001.0566;01500 P001.0524;01579 P001.0525;02325 P001.0526;02464 P003.0965;02885 P001.0528;03001 P001.0529;03444 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-154301) 4194304, degreeTerms% "00364 1;00374 -1;01123 -1;01500 -1;02087 -1;02325 -1;02592 -1;02885 -1;03198 -1;03444 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00374 P001.0481;01123 P001.0531;01500 P001.0524;02087 P001.0532;02325 P001.0526;02592 P001.0533;02885 P001.0528;03198 P001.0534;03444 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-32445) 16777216, degreeTerms% "00364 1;00368 -1;01205 -1;01579 -1;02087 -1;02325 -1;02741 -1;03001 -1;03198 -1;03444 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00368 P001.0481;01205 P001.0535;01579 P001.0525;02087 P001.0532;02325 P001.0526;02741 P001.0536;03001 P001.0529;03198 P001.0534;03444 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-669075) 16777216, degreeTerms% "00364 1;00365 -1;02006 -1;02464 -1;02592 -1;02885 -1;02741 -1;03001 -1;03198 -1;03444 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00365 P001.0481;02006 P001.0537;02464 P003.0965;02592 P001.0533;02885 P001.0528;02741 P001.0536;03001 P001.0529;03198 P001.0534;03444 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1377269) 67108864, degreeTerms% "01992 1;01993 -1;06050 -1;07244 -1;09524 -1;09838 -1;09584 -1;09964 -1;12794 -1;13103 -1;12305 -1;12355 -1;12530 -1;12623 -1;12575 -1;12719 -1;13018 -1;13377 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01993 P002.0921;06050 P002.0951;12305 R004.1381;07244 P002.0942;12355 P002.0931;09524 P003.0960;12530 P003.0963;09838 P002.0943;12623 P002.0933;09584 P002.0952;12575 P003.0964;09964 P002.0944;12719 P002.0935;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-54975) 8388608, degreeTerms% "01992 1;02002 -1;04811 -1;07244 -1;07119 -1;09838 -1;07171 -1;09964 -1;11995 -1;13103 -1;06183 -1;12355 -1;08832 -1;12623 -1;08881 -1;12719 -1;12126 -1;13377 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02002 P002.0921;04811 P002.0938;06183 P002.0923;07119 P002.0939;08832 P002.0925;07171 P002.0940;08881 P002.0927;11995 P002.0941;12126 P002.0929;07244 P002.0942;12355 P002.0931;09838 P002.0943;12623 P002.0933;09964 P002.0944;12719 P002.0935;13103 P002.0945;13377 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (119989) 16777216, degreeTerms% "01992 1;01998 -1;05075 -1;09524 -1;07119 -1;09838 -1;08603 -1;12794 -1;11995 -1;13103 -1;06341 -1;12530 -1;08832 -1;12623 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01998 P002.0921;05075 P002.0947;06341 P002.0924;07119 P002.0939;08832 P002.0925;08603 P002.0948;09148 P002.0928;11995 P002.0941;12126 P002.0929;09524 P003.0960;12530 P003.0963;09838 P002.0943;12623 P002.0933;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1226041) 67108864, degreeTerms% "01992 1;01995 -1;05138 -1;09584 -1;07171 -1;09964 -1;08603 -1;12794 -1;11995 -1;13103 -1;06376 -1;12575 -1;08881 -1;12719 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01995 P002.0921;05138 P002.0956;06376 P002.0926;07171 P002.0940;08881 P002.0927;08603 P002.0948;09148 P002.0928;11995 P002.0941;12126 P002.0929;09584 P002.0952;12575 P003.0964;09964 P002.0944;12719 P002.0935;12794 P002.0950;13018 P002.0936;13103 P002.0945;13377 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01992 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1342803) 33554432, degreeTerms% "01992 1;02007 -1;04550 -1;12305 -1;06183 -1;12355 -1;06341 -1;12530 -1;08832 -1;12623 -1;06376 -1;12575 -1;08881 -1;12719 -1;09148 -1;13018 -1;12126 -1;13377 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02007 P002.0921;04550 R000.0223;06183 P002.0923;06341 P002.0924;08832 P002.0925;06376 P002.0926;08881 P002.0927;09148 P002.0928;12126 P002.0929;12305 R004.1381;12355 P002.0931;12530 P003.0963;12623 P002.0933;12575 P003.0964;12719 P002.0935;13018 P002.0936;13377 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-444457) 67108864, degreeTerms% "06044 1;06050 -1;16523 -1;17291 -1;18625 -1;19534 -1;18629 -1;19543 -1;22906 -1;23272 -1;22077 -1;24284 -1;25854 -1;26750 -1;25862 -1;26765 -1;30452 -1;30935 -1;25130 -1;25162 -1;28263 -1;28320 -1;28270 -1;28337 -1;31345 -1;31694 -1;32053 -1;32124 -1;32203 -1;32324 -1;32206 -1;32327 -1;32414 -1;32520 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06050 R004.1301;16523 R004.1302;17291 R004.1303;18625 R004.1304;19534 R004.1305;18629 R004.1375;19543 R004.1307;22906 R004.1308;23272 R004.1309;22077 R004.1310;24284 R004.1311;25854 R004.1312;26750 R004.1313;25862 R004.1377;26765 R004.1315;30452 R004.1316;30935 R004.1317;25130 R004.1367;25162 R004.1319;28263 R004.1368;28320 R004.1321;28270 R004.1369;28337 R004.1323;31345 R004.1324;31694 R004.1325;32053 R004.1326;32124 R004.1327;32203 R004.1328;32324 R004.1329;32206 R004.1330;32327 R004.1331;32414 R004.1332;32520 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (522455) 67108864, degreeTerms% "06044 1;06049 -1;16728 -1;17291 -1;19394 -1;19534 -1;19398 -1;19543 -1;23211 -1;23272 -1;24168 -1;24284 -1;26519 -1;26750 -1;26534 -1;26765 -1;30886 -1;30935 -1;24548 -1;25162 -1;27517 -1;28320 -1;27532 -1;28337 -1;31645 -1;31694 -1;32080 -1;32124 -1;32258 -1;32324 -1;32261 -1;32327 -1;32462 -1;32520 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06049 R004.1301;16728 R004.1334;17291 R004.1303;19394 R004.1335;19534 R004.1305;19398 R004.1336;19543 R004.1307;23211 R004.1337;23272 R004.1309;24168 R004.1338;24284 R004.1311;26519 R004.1339;26750 R004.1313;26534 R004.1340;26765 R004.1315;30886 R004.1341;30935 R004.1317;24548 R004.1342;25162 R004.1319;27517 R004.1343;28320 R004.1321;27532 R004.1344;28337 R004.1323;31645 R004.1365;31694 R004.1325;32080 R004.1378;32124 R004.1327;32258 R004.1347;32324 R004.1329;32261 R004.1348;32327 R004.1331;32462 R004.1349;32520 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3515) 2097152, degreeTerms% "06044 1;06048 -1;17992 -1;18625 -1;19394 -1;19534 -1;22668 -1;22906 -1;23211 -1;23272 -1;24676 -1;25854 -1;26519 -1;26750 -1;30412 -1;30452 -1;30886 -1;30935 -1;27400 -1;28263 -1;27517 -1;28320 -1;31305 -1;31345 -1;31645 -1;31694 -1;32152 -1;32203 -1;32258 -1;32324 -1;32366 -1;32414 -1;32462 -1;32520 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06048 R004.1301;17992 R004.1351;18625 R004.1304;19394 R004.1335;19534 R004.1305;22668 R004.1352;22906 R004.1308;23211 R004.1337;23272 R004.1309;24676 R004.1353;25854 R004.1312;26519 R004.1339;26750 R004.1313;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;27400 R004.1372;28263 R004.1368;27517 R004.1343;28320 R004.1321;31305 R004.1366;31345 R004.1324;31645 R004.1365;31694 R004.1325;32152 R004.1357;32203 R004.1328;32258 R004.1347;32324 R004.1329;32366 R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06768
end
