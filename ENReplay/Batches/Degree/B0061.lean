module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (260319) 33554432, degreeTerms% "00193 1;00208 -1;00778 -1;01153 -1;01322 -1;02077 -1;01880 -1;02123 -1;02649 -1;03042 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00208 P001.0464;00778 P001.0452;01153 P001.0453;01322 P001.0454;02077 P001.0455;01880 P001.0456;02123 P001.0457;02649 P001.0458;03042 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1535331) 67108864, degreeTerms% "00193 1;00195 -1;01031 -1;01857 -1;01322 -1;02077 -1;02532 -1;02712 -1;02649 -1;03042 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00195 P001.0464;01031 P001.0460;01322 P001.0454;01857 P002.0640;02077 P001.0455;02532 P001.0462;02649 P001.0458;02712 P001.0463;03042 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3311361) 67108864, degreeTerms% "00193 1;00194 -1;01048 -1;01346 -1;01880 -1;02123 -1;02532 -1;02712 -1;02649 -1;03042 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00194 P001.0464;01048 P001.0474;01880 P001.0456;01346 P001.0466;02123 P001.0457;02532 P001.0462;02649 P001.0458;02712 P001.0463;03042 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2778439) 67108864, degreeTerms% "01024 1;01027 -1;04719 -1;05084 -1;05182 -1;05838 -1;07036 -1;08244 -1;08547 -1;08722 -1;07056 -1;08626 -1;08330 -1;08897 -1;09791 -1;09991 -1;10040 -1;10188 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01027 P001.0608;04719 P001.0633;05084 P001.0611;05182 P001.0626;05838 P001.0612;07036 P001.0634;08244 P001.0615;08547 P001.0628;08722 P001.0616;07056 P001.0635;08626 P001.0619;08330 P001.0630;08897 P001.0620;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (69783) 1048576, degreeTerms% "01024 1;01036 -1;03907 -1;05084 -1;04226 -1;05838 -1;05424 -1;08244 -1;06265 -1;08722 -1;06039 -1;08626 -1;06370 -1;08897 -1;09543 -1;09991 -1;09716 -1;10188 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01036 P001.0608;03907 P001.0609;04226 P001.0610;05084 P001.0611;05838 P001.0612;05424 P001.0613;06265 P001.0614;08244 P001.0615;08722 P001.0616;06039 P001.0617;06370 P001.0618;08626 P001.0619;08897 P001.0620;09543 P001.0621;09716 P001.0622;09991 P001.0623;10188 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2113833) 67108864, degreeTerms% "01024 1;01031 -1;03958 -1;05182 -1;04226 -1;05838 -1;05976 -1;08547 -1;06265 -1;08722 -1;05473 -1;08330 -1;06370 -1;08897 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01031 P001.0608;03958 P001.0625;04226 P001.0610;05182 P001.0626;05838 P001.0612;05976 P001.0627;06265 P001.0614;08547 P001.0628;08722 P001.0616;05473 P001.0629;06370 P001.0618;08330 P001.0630;08897 P001.0620;09609 P002.0642;09716 P001.0622;10040 P001.0632;10188 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5105673) 67108864, degreeTerms% "01024 1;01026 -1;04946 -1;07036 -1;05424 -1;08244 -1;05976 -1;08547 -1;06265 -1;08722 -1;09497 -1;09791 -1;09543 -1;09991 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01026 P001.0608;04946 P001.0637;05424 P001.0613;05976 P001.0627;06265 P001.0614;07036 P001.0634;08244 P001.0615;08547 P001.0628;08722 P001.0616;09497 P002.0643;09543 P001.0621;09609 P002.0642;09716 P001.0622;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1493411) 67108864, degreeTerms% "01024 1;01025 -1;04965 -1;07056 -1;06039 -1;08626 -1;05473 -1;08330 -1;06370 -1;08897 -1;09497 -1;09791 -1;09543 -1;09991 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01025 P001.0608;04965 P002.0644;06039 P001.0617;05473 P001.0629;06370 P001.0618;07056 P001.0635;08626 P001.0619;08330 P001.0630;08897 P001.0620;09497 P002.0643;09543 P001.0621;09609 P002.0642;09716 P001.0622;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4280773) 67108864, degreeTerms% "00190 1;00196 -1;00797 -1;01151 -1;01345 -1;02122 -1;01855 -1;02075 -1;02711 -1;03040 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00196 P001.0464;00797 P001.0465;01151 P001.0453;01855 P001.0461;02075 P001.0455;01345 P001.0466;02122 P001.0457;02711 P001.0463;03040 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1450695) 16777216, degreeTerms% "00190 1;00206 -1;00775 -1;01151 -1;01879 -1;02122 -1;01315 -1;02075 -1;02644 -1;03040 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00206 P001.0464;00775 P001.0452;01151 P001.0453;01315 P001.0454;02075 P001.0455;01879 P001.0456;02122 P001.0457;02644 P001.0458;03040 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (212177) 67108864, degreeTerms% "00190 1;00191 -1;01046 -1;01345 -1;01879 -1;02122 -1;02527 -1;02711 -1;02644 -1;03040 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00191 P001.0464;01046 P001.0474;01879 P001.0456;01345 P001.0466;02122 P001.0457;02527 P001.0467;02644 P001.0458;02711 P001.0463;03040 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1973289) 67108864, degreeTerms% "00190 1;00193 -1;01024 -1;01855 -1;01315 -1;02075 -1;02527 -1;02711 -1;02644 -1;03040 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00193 P001.0464;01024 P001.0460;01315 P001.0454;01855 P001.0461;02075 P001.0455;02527 P001.0467;02644 P001.0458;02711 P001.0463;03040 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2558263) 67108864, degreeTerms% "00787 1;00798 -1;03807 -1;03993 -1;04773 -1;05251 -1;04087 -1;04585 -1;05576 -1;06503 -1;04771 -1;05249 -1;07150 -1;07523 -1;05575 -1;06502 -1;07673 -1;08036 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00798 P001.0452;03807 P004.1366;03993 P001.0502;04087 P001.0503;04585 P001.0504;04771 P001.0486;05249 P001.0488;05575 P001.0490;06502 P001.0492;04773 R001.0380;05251 P001.0506;05576 P001.0507;06503 P001.0508;07150 P001.0494;07523 P001.0496;07673 P001.0498;08036 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-551443) 67108864, degreeTerms% "00787 1;00794 -1;03879 -1;03993 -1;05005 -1;05251 -1;04504 -1;04585 -1;06251 -1;06503 -1;05003 -1;05249 -1;07433 -1;07523 -1;06250 -1;06502 -1;07836 -1;08036 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00794 P001.0452;03879 P001.0519;03993 P001.0502;04504 P001.0510;04585 P001.0504;05003 P001.0520;05249 P001.0488;06250 P001.0491;06502 P001.0492;05005 P001.0521;05251 P001.0506;06251 P001.0512;06503 P001.0508;07433 P001.0495;07523 P001.0496;07836 P001.0499;08036 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4786529) 67108864, degreeTerms% "00787 1;00788 -1;04717 -1;04773 -1;05005 -1;05251 -1;05444 -1;05576 -1;06251 -1;06503 -1;07032 -1;07150 -1;07433 -1;07523 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00788 P001.0452;04717 P001.0515;04773 R001.0380;05005 P001.0521;05251 P001.0506;05444 P004.1303;05576 P001.0507;06251 P001.0512;06503 P001.0508;07032 P001.0493;07150 P001.0494;07433 P001.0495;07523 P001.0496;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2544021) 67108864, degreeTerms% "00787 1;00791 -1;03911 -1;04087 -1;04504 -1;04585 -1;05444 -1;05576 -1;06251 -1;06503 -1;05443 -1;05575 -1;06250 -1;06502 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00791 P001.0452;03911 P001.0513;04087 P001.0503;04504 P001.0510;04585 P001.0504;05443 P004.1302;05575 P001.0490;06250 P001.0491;06502 P001.0492;05444 P004.1303;05576 P001.0507;06251 P001.0512;06503 P001.0508;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (26333) 524288, degreeTerms% "00787 1;00789 -1;04714 -1;04771 -1;05003 -1;05249 -1;07032 -1;07150 -1;07433 -1;07523 -1;05443 -1;05575 -1;06250 -1;06502 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00789 P001.0452;04714 P001.0522;04771 P001.0486;05003 P001.0520;05249 P001.0488;05443 P004.1302;05575 P001.0490;06250 P001.0491;06502 P001.0492;07032 P001.0493;07150 P001.0494;07433 P001.0495;07523 P001.0496;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1646165) 67108864, degreeTerms% "04713 1;04719 -1;16179 -1;16699 -1;16706 -1;17947 -1;16777 -1;18088 -1;21646 -1;21863 -1;16781 -1;21654 -1;18103 -1;21881 -1;18288 -1;22242 -1;22246 -1;24250 -1;21753 -1;21824 -1;21844 -1;22485 -1;24494 -1;24660 -1;24744 -1;24844 -1;24499 -1;24749 -1;24667 -1;24849 -1;24880 -1;24974 -1;24979 -1;25049 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04719 R001.0381;16179 R001.0382;16699 R001.0383;16706 R001.0384;17947 R001.0385;16777 R001.0386;18088 R001.0387;21646 R001.0388;21863 R001.0389;16781 R001.0390;21654 R001.0391;18103 R001.0392;21881 R001.0393;18288 R001.0394;22242 R001.0395;22246 R001.0396;24250 R001.0397;21753 R001.0398;21824 R001.0399;21844 R001.0400;22485 R001.0401;24494 R001.0402;24660 R001.0403;24744 R001.0404;24844 R001.0405;24499 R001.0406;24749 R001.0407;24667 R001.0408;24849 R001.0409;24880 R001.0410;24974 R001.0411;24979 R001.0412;25049 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-9116121) 67108864, degreeTerms% "04713 1;04718 -1;16215 -1;16699 -1;16861 -1;17947 -1;17977 -1;18088 -1;21803 -1;21863 -1;21630 -1;21654 -1;21812 -1;21881 -1;22152 -1;22242 -1;24219 -1;24250 -1;18057 -1;21824 -1;18831 -1;22485 -1;24633 -1;24660 -1;24789 -1;24844 -1;24704 -1;24749 -1;24794 -1;24849 -1;24919 -1;24974 -1;25011 -1;25049 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04718 R001.0381;16215 R001.0414;16699 R001.0383;16861 R001.0415;17947 R001.0385;17977 R001.0449;18088 R001.0387;21803 R001.0450;21863 R001.0389;21630 R001.0418;21654 R001.0391;21812 R001.0419;21881 R001.0393;22152 R001.0420;22242 R001.0395;24219 R001.0421;24250 R001.0397;18057 R001.0422;21824 R001.0399;18831 R001.0423;22485 R001.0401;24633 R001.0424;24660 R001.0403;24789 R001.0425;24844 R001.0405;24704 R001.0426;24749 R001.0407;24794 R001.0427;24849 R001.0409;24919 R001.0428;24974 R001.0411;25011 R001.0429;25049 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7088475) 67108864, degreeTerms% "04713 1;04717 -1;16226 -1;16706 -1;16861 -1;17947 -1;21624 -1;21646 -1;21803 -1;21863 -1;17984 -1;18103 -1;21812 -1;21881 -1;22156 -1;22246 -1;24219 -1;24250 -1;18074 -1;21844 -1;18831 -1;22485 -1;24699 -1;24744 -1;24789 -1;24844 -1;24640 -1;24667 -1;24794 -1;24849 -1;24924 -1;24979 -1;25011 -1;25049 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04717 R001.0381;16226 R001.0430;16706 R001.0384;16861 R001.0415;17947 R001.0385;21624 R001.0431;21646 R001.0388;21803 R001.0450;21863 R001.0389;17984 R001.0432;18103 R001.0392;21812 R001.0419;21881 R001.0393;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;18074 R001.0434;21844 R001.0400;18831 R001.0423;22485 R001.0401;24699 R001.0435;24744 R001.0404;24789 R001.0425;24844 R001.0405;24640 R001.0436;24667 R001.0408;24794 R001.0427;24849 R001.0409;24924 R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (222105) 8388608, degreeTerms% "04713 1;04716 -1;16678 -1;16777 -1;17977 -1;18088 -1;21624 -1;21646 -1;21803 -1;21863 -1;18206 -1;18288 -1;22152 -1;22242 -1;22156 -1;22246 -1;24219 -1;24250 -1;24466 -1;24494 -1;24633 -1;24660 -1;24699 -1;24744 -1;24789 -1;24844 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;24979 -1;25011 -1;25049 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04716 R001.0381;16678 R001.0438;16777 R001.0386;17977 R001.0449;18088 R001.0387;21624 R001.0431;21646 R001.0388;21803 R001.0450;21863 R001.0389;18206 R001.0439;18288 R001.0394;22152 R001.0420;22242 R001.0395;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;24466 R001.0440;24494 R001.0402;24633 R001.0424;24660 R001.0403;24699 R001.0435;24744 R001.0404;24789 R001.0425;24844 R001.0405;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (3595589) 33554432, degreeTerms% "04713 1;04715 -1;16681 -1;16781 -1;21630 -1;21654 -1;17984 -1;18103 -1;21812 -1;21881 -1;18206 -1;18288 -1;22152 -1;22242 -1;22156 -1;22246 -1;24219 -1;24250 -1;24471 -1;24499 -1;24704 -1;24749 -1;24640 -1;24667 -1;24794 -1;24849 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;24979 -1;25011 -1;25049 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04715 R001.0381;16681 R001.0442;16781 R001.0390;21630 R001.0418;21654 R001.0391;17984 R001.0432;18103 R001.0392;21812 R001.0419;21881 R001.0393;18206 R001.0439;18288 R001.0394;22152 R001.0420;22242 R001.0395;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;24471 R001.0443;24499 R001.0406;24704 R001.0426;24749 R001.0407;24640 R001.0436;24667 R001.0408;24794 R001.0427;24849 R001.0409;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3933543) 67108864, degreeTerms% "04713 1;04714 -1;17919 -1;21753 -1;18057 -1;21824 -1;18074 -1;21844 -1;18831 -1;22485 -1;24466 -1;24494 -1;24633 -1;24660 -1;24699 -1;24744 -1;24789 -1;24844 -1;24471 -1;24499 -1;24704 -1;24749 -1;24640 -1;24667 -1;24794 -1;24849 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;24979 -1;25011 -1;25049 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04714 R001.0381;17919 R001.0444;21753 R001.0398;18057 R001.0422;21824 R001.0399;18074 R001.0434;21844 R001.0400;18831 R001.0423;22485 R001.0401;24466 R001.0440;24494 R001.0402;24633 R001.0424;24660 R001.0403;24699 R001.0435;24744 R001.0404;24789 R001.0425;24844 R001.0405;24471 R001.0443;24499 R001.0406;24704 R001.0426;24749 R001.0407;24640 R001.0436;24667 R001.0408;24794 R001.0427;24849 R001.0409;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1807633) 16777216, degreeTerms% "00259 1;00264 -1;00856 -1;01930 -1;01268 -1;02193 -1;01404 -1;02767 -1;02197 -1;03082 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00264 P001.0464;00856 P001.0465;01268 P001.0453;01930 P001.0461;02193 P001.0455;01404 P001.0466;02197 P001.0457;02767 P001.0463;03082 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (580161) 8388608, degreeTerms% "00259 1;00261 -1;01070 -1;01930 -1;01401 -1;02193 -1;02549 -1;02767 -1;02759 -1;03082 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00261 P001.0464;01070 P001.0475;01401 P001.0454;01930 P001.0461;02193 P001.0455;02549 P001.0473;02759 P001.0458;02767 P001.0463;03082 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (7039381) 67108864, degreeTerms% "00259 1;00267 -1;00852 -1;01268 -1;01401 -1;02193 -1;01933 -1;02197 -1;02759 -1;03082 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00267 P001.0451;00852 P001.0452;01268 P001.0453;01401 P001.0454;02193 P001.0455;01933 P001.0456;02197 P001.0457;02759 P001.0458;03082 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1012155) 33554432, degreeTerms% "00259 1;00260 -1;01064 -1;01404 -1;02549 -1;02767 -1;01933 -1;02197 -1;02759 -1;03082 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00260 P001.0464;01064 P001.0474;01933 P001.0456;01404 P001.0466;02197 P001.0457;02549 P001.0473;02759 P001.0458;02767 P001.0463;03082 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8685843) 67108864, degreeTerms% "01058 1;01061 -1;04726 -1;05098 -1;05154 -1;05854 -1;07030 -1;08272 -1;08566 -1;08757 -1;07070 -1;08585 -1;08289 -1;08792 -1;09780 -1;10005 -1;10019 -1;10200 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01061 P001.0608;04726 P001.0633;05098 P001.0611;05154 P001.0626;05854 P001.0612;07030 P001.0634;08272 P001.0615;08566 P001.0628;08757 P001.0616;07070 P001.0635;08585 P001.0619;08289 P001.0630;08792 P001.0620;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-310347) 8388608, degreeTerms% "01058 1;01070 -1;03919 -1;05098 -1;04242 -1;05854 -1;05431 -1;08272 -1;06279 -1;08757 -1;06014 -1;08585 -1;06321 -1;08792 -1;09562 -1;10005 -1;09728 -1;10200 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01070 P001.0608;03919 P001.0609;04242 P001.0610;05098 P001.0611;05854 P001.0612;05431 P001.0613;06279 P001.0614;08272 P001.0615;08757 P001.0616;06014 P001.0617;06321 P001.0618;08585 P001.0619;08792 P001.0620;09562 P001.0621;09728 P001.0622;10005 P001.0623;10200 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2127905) 67108864, degreeTerms% "01058 1;01065 -1;03939 -1;05154 -1;04242 -1;05854 -1;05982 -1;08566 -1;06279 -1;08757 -1;05461 -1;08289 -1;06321 -1;08792 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01065 P001.0608;03939 P001.0625;04242 P001.0610;05154 P001.0626;05854 P001.0612;05982 P001.0627;06279 P001.0614;08566 P001.0628;08757 P001.0616;05461 P001.0629;06321 P001.0618;08289 P001.0630;08792 P001.0620;09595 P002.0642;09728 P001.0622;10019 P001.0632;10200 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5645811) 67108864, degreeTerms% "01058 1;01060 -1;04952 -1;07030 -1;05431 -1;08272 -1;05982 -1;08566 -1;06279 -1;08757 -1;09505 -1;09780 -1;09562 -1;10005 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01060 P001.0608;04952 P001.0637;05431 P001.0613;05982 P001.0627;06279 P001.0614;07030 P001.0634;08272 P001.0615;08566 P001.0628;08757 P001.0616;09505 R001.0451;09562 P001.0621;09595 P002.0642;09728 P001.0622;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6319507) 67108864, degreeTerms% "01058 1;01059 -1;04982 -1;07070 -1;06014 -1;08585 -1;05461 -1;08289 -1;06321 -1;08792 -1;09505 -1;09780 -1;09562 -1;10005 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01059 P001.0608;04982 P001.0639;06014 P001.0617;05461 P001.0629;06321 P001.0618;07070 P001.0635;08585 P001.0619;08289 P001.0630;08792 P001.0620;09505 R001.0451;09562 P001.0621;09595 P002.0642;09728 P001.0622;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5910291) 67108864, degreeTerms% "00842 1;00856 -1;03825 -1;04806 -1;04045 -1;05328 -1;04111 -1;05611 -1;04615 -1;06545 -1;04823 -1;07184 -1;05354 -1;07554 -1;05638 -1;07702 -1;06579 -1;08056 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00856 P001.0452;03825 P001.0501;04045 P001.0502;04111 P001.0503;04615 P001.0504;04806 P001.0486;05328 P001.0488;05611 P001.0490;06545 P001.0492;04823 P001.0505;05354 P001.0506;05638 P001.0507;06579 P001.0508;07184 P001.0494;07554 P001.0496;07702 P001.0498;08056 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2938405) 16777216, degreeTerms% "00842 1;00844 -1;04725 -1;04806 -1;05033 -1;05328 -1;05438 -1;05611 -1;06293 -1;06545 -1;07066 -1;07184 -1;07464 -1;07554 -1;07618 -1;07702 -1;07856 -1;08056 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00844 P001.0452;04725 P001.0485;04806 P001.0486;05033 P001.0487;05328 P001.0488;05438 P001.0489;05611 P001.0490;06293 P001.0491;06545 P001.0492;07066 P001.0493;07184 P001.0494;07464 P001.0495;07554 P001.0496;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (901561) 33554432, degreeTerms% "00842 1;00851 -1;03895 -1;04045 -1;05033 -1;05328 -1;04527 -1;04615 -1;06293 -1;06545 -1;05052 -1;05354 -1;07464 -1;07554 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00851 P001.0452;03895 P001.0509;04045 P001.0502;04527 P001.0510;04615 P001.0504;05033 P001.0487;05328 P001.0488;06293 P001.0491;06545 P001.0492;05052 P001.0511;05354 P001.0506;06327 P001.0512;06579 P001.0508;07464 P001.0495;07554 P001.0496;07856 P001.0499;08056 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4362233) 67108864, degreeTerms% "00842 1;00847 -1;03937 -1;04111 -1;05438 -1;05611 -1;04527 -1;04615 -1;06293 -1;06545 -1;05460 -1;05638 -1;07618 -1;07702 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00847 P001.0452;03937 P001.0513;04111 P001.0503;04527 P001.0510;04615 P001.0504;05438 P001.0489;05611 P001.0490;06293 P001.0491;06545 P001.0492;05460 P001.0514;05638 P001.0507;06327 P001.0512;06579 P001.0508;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-17125371) 67108864, degreeTerms% "00842 1;00843 -1;04733 -1;04823 -1;07066 -1;07184 -1;05052 -1;05354 -1;07464 -1;07554 -1;05460 -1;05638 -1;07618 -1;07702 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00843 P001.0452;04733 P001.0515;04823 P001.0505;05052 P001.0511;05354 P001.0506;05460 P001.0514;05638 P001.0507;06327 P001.0512;06579 P001.0508;07066 P001.0493;07184 P001.0494;07464 P001.0495;07554 P001.0496;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1117997) 8388608, degreeTerms% "04720 1;04726 -1;16180 -1;16700 -1;16705 -1;17949 -1;16776 -1;18090 -1;21648 -1;21866 -1;16783 -1;21652 -1;18101 -1;21878 -1;18286 -1;22239 -1;22249 -1;24251 -1;21755 -1;21826 -1;21838 -1;22488 -1;24493 -1;24661 -1;24745 -1;24845 -1;24500 -1;24748 -1;24666 -1;24848 -1;24879 -1;24975 -1;24978 -1;25050 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04726 R001.0381;16180 R001.0382;16700 R001.0383;16705 R001.0384;17949 R001.0385;16776 R001.0386;18090 R001.0387;21648 R001.0388;21866 R001.0389;16783 R001.0390;21652 R001.0391;18101 R001.0392;21878 R001.0393;18286 R001.0394;22239 R001.0395;22249 R001.0396;24251 R001.0397;21755 R001.0398;21826 R001.0399;21838 R001.0400;22488 R001.0401;24493 R001.0402;24661 R001.0403;24745 R001.0404;24845 R001.0405;24500 R001.0406;24748 R001.0407;24666 R001.0408;24848 R001.0409;24879 R001.0410;24975 R001.0411;24978 R001.0412;25050 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1966401) 33554432, degreeTerms% "04720 1;04725 -1;16218 -1;16700 -1;16864 -1;17949 -1;17978 -1;18090 -1;21805 -1;21866 -1;21629 -1;21652 -1;21809 -1;21878 -1;22149 -1;22239 -1;24220 -1;24251 -1;18059 -1;21826 -1;18834 -1;22488 -1;24634 -1;24661 -1;24790 -1;24845 -1;24703 -1;24748 -1;24793 -1;24848 -1;24920 -1;24975 -1;25012 -1;25050 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04725 R001.0381;16218 R001.0414;16700 R001.0383;16864 R001.0415;17949 R001.0385;17978 R001.0449;18090 R001.0387;21805 R001.0450;21866 R001.0389;21629 R001.0418;21652 R001.0391;21809 R001.0419;21878 R001.0393;22149 R001.0420;22239 R001.0395;24220 R001.0421;24251 R001.0397;18059 R001.0422;21826 R001.0399;18834 R001.0423;22488 R001.0401;24634 R001.0424;24661 R001.0403;24790 R001.0425;24845 R001.0405;24703 R001.0426;24748 R001.0407;24793 R001.0427;24848 R001.0409;24920 R001.0428;24975 R001.0411;25012 R001.0429;25050 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2301647) 67108864, degreeTerms% "04720 1;04724 -1;16221 -1;16705 -1;16864 -1;17949 -1;21625 -1;21648 -1;21805 -1;21866 -1;17982 -1;18101 -1;21809 -1;21878 -1;22159 -1;22249 -1;24220 -1;24251 -1;18069 -1;21838 -1;18834 -1;22488 -1;24700 -1;24745 -1;24790 -1;24845 -1;24639 -1;24666 -1;24793 -1;24848 -1;24923 -1;24978 -1;25012 -1;25050 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04724 R001.0381;16221 R001.0430;16705 R001.0384;16864 R001.0415;17949 R001.0385;21625 R001.0431;21648 R001.0388;21805 R001.0450;21866 R001.0389;17982 R001.0432;18101 R001.0392;21809 R001.0419;21878 R001.0393;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;18069 R001.0434;21838 R001.0400;18834 R001.0423;22488 R001.0401;24700 R001.0435;24745 R001.0404;24790 R001.0425;24845 R001.0405;24639 R001.0436;24666 R001.0408;24793 R001.0427;24848 R001.0409;24923 R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-74487) 8388608, degreeTerms% "04720 1;04723 -1;16676 -1;16776 -1;17978 -1;18090 -1;21625 -1;21648 -1;21805 -1;21866 -1;18204 -1;18286 -1;22149 -1;22239 -1;22159 -1;22249 -1;24220 -1;24251 -1;24465 -1;24493 -1;24634 -1;24661 -1;24700 -1;24745 -1;24790 -1;24845 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;24978 -1;25012 -1;25050 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04723 R001.0381;16676 R001.0438;16776 R001.0386;17978 R001.0449;18090 R001.0387;21625 R001.0431;21648 R001.0388;21805 R001.0450;21866 R001.0389;18204 R001.0439;18286 R001.0394;22149 R001.0420;22239 R001.0395;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;24465 R001.0440;24493 R001.0402;24634 R001.0424;24661 R001.0403;24700 R001.0435;24745 R001.0404;24790 R001.0425;24845 R001.0405;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1843045) 33554432, degreeTerms% "04720 1;04722 -1;16683 -1;16783 -1;21629 -1;21652 -1;17982 -1;18101 -1;21809 -1;21878 -1;18204 -1;18286 -1;22149 -1;22239 -1;22159 -1;22249 -1;24220 -1;24251 -1;24472 -1;24500 -1;24703 -1;24748 -1;24639 -1;24666 -1;24793 -1;24848 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;24978 -1;25012 -1;25050 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04722 R001.0381;16683 R001.0442;16783 R001.0390;21629 R001.0418;21652 R001.0391;17982 R001.0432;18101 R001.0392;21809 R001.0419;21878 R001.0393;18204 R001.0439;18286 R001.0394;22149 R001.0420;22239 R001.0395;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;24472 R001.0443;24500 R001.0406;24703 R001.0426;24748 R001.0407;24639 R001.0436;24666 R001.0408;24793 R001.0427;24848 R001.0409;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1315983) 16777216, degreeTerms% "04720 1;04721 -1;17921 -1;21755 -1;18059 -1;21826 -1;18069 -1;21838 -1;18834 -1;22488 -1;24465 -1;24493 -1;24634 -1;24661 -1;24700 -1;24745 -1;24790 -1;24845 -1;24472 -1;24500 -1;24703 -1;24748 -1;24639 -1;24666 -1;24793 -1;24848 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;24978 -1;25012 -1;25050 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04721 R001.0381;17921 R001.0444;21755 R001.0398;18059 R001.0422;21826 R001.0399;18069 R001.0434;21838 R001.0400;18834 R001.0423;22488 R001.0401;24465 R001.0440;24493 R001.0402;24634 R001.0424;24661 R001.0403;24700 R001.0435;24745 R001.0404;24790 R001.0425;24845 R001.0405;24472 R001.0443;24500 R001.0406;24703 R001.0426;24748 R001.0407;24639 R001.0436;24666 R001.0408;24793 R001.0427;24848 R001.0409;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1387853) 8388608, degreeTerms% "00002 1;00003 -1;00037 -1;00078 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00003 P001.0469;00037 P001.0470;00078 P001.0443"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3070777) 33554432, degreeTerms% "00002 1;00007 -1;00021 -1;00078 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00007 P001.0469;00021 P001.0442;00078 P001.0443"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-12285) 33554432, degreeTerms% "00028 1;00038 -1;00127 -1;00414 -1;00290 -1;00596 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00038 P001.0442;00127 P001.0471;00290 P001.0445;00414 P001.0472;00596 P001.0447"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3524545) 67108864, degreeTerms% "00028 1;00029 -1;00241 -1;00414 -1;00482 -1;00596 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00029 P001.0442;00241 P001.0450;00414 P001.0472;00482 P001.0582;00596 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1373923) 16777216, degreeTerms% "00028 1;00032 -1;00170 -1;00290 -1;00482 -1;00596 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00170 P001.0583;00290 P001.0445;00482 P001.0582;00596 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2114313) 67108864, degreeTerms% "00117 1;00129 -1;00729 -1;00948 -2;01626 -1;00879 -1;01524 -2;01778 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00129 P001.0448;00729 R001.0452;00879 P001.0585;00948 R001.0453;01524 P001.0587;00948 P001.0588;01524 P001.0589;01626 P001.0590;01778 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-110403) 16777216, degreeTerms% "00117 1;00118 -1;00813 -1;00948 -1;01378 -1;01626 -1;01276 -1;01524 -1;01697 -1;01778 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00118 P001.0471;00813 P001.0598;00948 R001.0453;01276 P001.0597;01524 P001.0587;01378 P001.0594;01626 P001.0590;01697 P001.0595;01778 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-110403) 16777216, degreeTerms% "00117 1;00118 -1;00813 -1;00948 -1;01378 -1;01626 -1;01276 -1;01524 -1;01697 -1;01778 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1062701) 67108864, degreeTerms% "00117 1;00122 -1;00752 -1;00879 -1;01276 -2;01524 -2;01697 -1;01778 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00122 P001.0448;00752 P001.0596;00879 P001.0585;01276 P001.0597;01524 P001.0587;01276 P001.0593;01524 P001.0589;01697 P001.0595;01778 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-507889) 16777216, degreeTerms% "00235 1;00245 -1;00817 -1;01253 -1;01383 -1;02160 -1;01964 -1;02249 -1;02732 -1;03065 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00245 P001.0464;00817 P001.0452;01253 P001.0453;01383 P001.0454;02160 P001.0455;01964 P001.0456;02249 P001.0457;02732 P001.0458;03065 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1804185) 67108864, degreeTerms% "00235 1;00241 -1;00867 -1;01253 -1;01912 -1;02160 -1;01415 -1;02249 -1;02775 -1;03065 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00241 P001.0464;00867 P001.0465;01253 P001.0453;01912 P001.0461;02160 P001.0455;01415 P001.0466;02249 P001.0457;02775 P001.0463;03065 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-229375) 4194304, degreeTerms% "00235 1;00238 -1;01088 -1;01383 -1;01912 -1;02160 -1;02516 -1;02732 -1;02775 -1;03065 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00238 P001.0464;01088 P001.0460;01383 P001.0454;01912 P001.0461;02160 P001.0455;02516 P001.0473;02732 P001.0458;02775 P001.0463;03065 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5920095) 67108864, degreeTerms% "00235 1;00236 -1;01003 -1;01964 -1;01415 -1;02249 -1;02516 -1;02732 -1;02775 -1;03065 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00236 P001.0464;01003 P001.0474;01964 P001.0456;01415 P001.0466;02249 P001.0457;02516 P001.0473;02732 P001.0458;02775 P001.0463;03065 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1641859) 67108864, degreeTerms% "00803 1;00818 -1;03812 -1;04819 -1;04024 -1;05342 -1;04099 -1;05618 -1;04597 -1;06552 -1;04783 -1;07156 -1;05305 -1;07529 -1;05582 -1;07679 -1;06509 -1;08042 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00818 P001.0452;03812 P004.1366;04024 P001.0502;04099 P001.0503;04597 P001.0504;04783 P001.0486;05305 P001.0488;05582 P001.0490;06509 P001.0492;04819 R001.0380;05342 P001.0506;05618 P001.0507;06552 P001.0508;07156 P001.0494;07529 P001.0496;07679 P001.0498;08042 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-150547) 33554432, degreeTerms% "00803 1;00804 -1;04730 -1;04819 -1;05047 -1;05342 -1;05451 -1;05618 -1;06300 -1;06552 -1;07038 -1;07156 -1;07439 -1;07529 -1;07595 -1;07679 -1;07842 -1;08042 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00804 P001.0452;04730 P001.0515;04819 R001.0380;05047 P001.0511;05342 P001.0506;05451 P004.1303;05618 P001.0507;06300 P001.0512;06552 P001.0508;07038 P001.0493;07156 P001.0494;07439 P001.0495;07529 P001.0496;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-729693) 16777216, degreeTerms% "00803 1;00813 -1;03883 -1;04024 -1;05047 -1;05342 -1;04515 -1;04597 -1;06300 -1;06552 -1;05013 -1;05305 -1;07439 -1;07529 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00813 P001.0452;03883 P001.0509;04024 P001.0502;04515 P001.0510;04597 P001.0504;05013 P001.0487;05305 P001.0488;06257 P001.0491;06509 P001.0492;05047 P001.0511;05342 P001.0506;06300 P001.0512;06552 P001.0508;07439 P001.0495;07529 P001.0496;07842 P001.0499;08042 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (128491) 4194304, degreeTerms% "00803 1;00809 -1;03923 -1;04099 -1;05451 -1;05618 -1;04515 -1;04597 -1;06300 -1;06552 -1;05410 -1;05582 -1;07595 -1;07679 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00809 P001.0452;03923 P001.0513;04099 P001.0503;04515 P001.0510;04597 P001.0504;05410 P001.0489;05582 P001.0490;06257 P001.0491;06509 P001.0492;05451 P004.1303;05618 P001.0507;06300 P001.0512;06552 P001.0508;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1839385) 33554432, degreeTerms% "00803 1;00806 -1;04695 -1;04783 -1;07038 -1;07156 -1;05013 -1;05305 -1;07439 -1;07529 -1;05410 -1;05582 -1;07595 -1;07679 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00806 P001.0452;04695 P001.0485;04783 P001.0486;05013 P001.0487;05305 P001.0488;05410 P001.0489;05582 P001.0490;06257 P001.0491;06509 P001.0492;07038 P001.0493;07156 P001.0494;07439 P001.0495;07529 P001.0496;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (788303) 67108864, degreeTerms% "04727 1;04731 -1;16181 -1;16712 -2;17954 -1;16784 -2;18104 -2;21656 -2;21882 -2;18289 -1;22250 -2;24252 -1;21762 -1;21855 -2;22498 -1;24501 -2;24668 -2;24750 -2;24850 -2;24881 -1;24980 -2;25051 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04731 R001.0445;16181 R001.0382;16712 R001.0383;16712 R001.0384;17954 R001.0385;16784 R001.0386;18104 R001.0387;21656 R001.0388;21882 R001.0389;16784 R001.0390;21656 R001.0391;18104 R001.0392;21882 R001.0393;18289 R001.0394;22250 R001.0395;22250 R001.0396;24252 R001.0397;21762 R001.0398;21855 R001.0399;21855 R001.0400;22498 R001.0401;24501 R001.0402;24668 R001.0403;24750 R001.0404;24850 R001.0405;24501 R001.0406;24750 R001.0407;24668 R001.0408;24850 R001.0409;24881 R001.0410;24980 R001.0411;24980 R001.0412;25051 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-597275) 16777216, degreeTerms% "04727 1;04730 -1;16227 -1;16712 -1;16874 -1;17954 -1;17985 -1;18104 -1;21813 -2;21882 -2;21632 -1;21656 -1;22160 -1;22250 -1;24221 -1;24252 -1;18080 -1;21855 -1;18840 -1;22498 -1;24641 -1;24668 -1;24795 -2;24850 -2;24705 -1;24750 -1;24925 -1;24980 -1;25013 -1;25051 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04730 R001.0445;16227 R001.0414;16712 R001.0383;16874 R001.0415;17954 R001.0385;17985 R001.0416;18104 R001.0387;21813 R001.0417;21882 R001.0389;21632 R001.0418;21656 R001.0391;21813 R001.0419;21882 R001.0393;22160 R001.0420;22250 R001.0395;24221 R001.0421;24252 R001.0397;18080 R001.0422;21855 R001.0399;18840 R001.0423;22498 R001.0401;24641 R001.0424;24668 R001.0403;24795 R001.0425;24850 R001.0405;24705 R001.0426;24750 R001.0407;24795 R001.0427;24850 R001.0409;24925 R001.0428;24980 R001.0411;25013 R001.0429;25051 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-597275) 16777216, degreeTerms% "04727 1;04730 -1;16227 -1;16712 -1;16874 -1;17954 -1;21632 -1;21656 -1;21813 -2;21882 -2;17985 -1;18104 -1;22160 -1;22250 -1;24221 -1;24252 -1;18080 -1;21855 -1;18840 -1;22498 -1;24705 -1;24750 -1;24795 -2;24850 -2;24641 -1;24668 -1;24925 -1;24980 -1;25013 -1;25051 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04730 R001.0445;16227 R001.0414;16712 R001.0383;16874 R001.0415;17954 R001.0385;17985 R001.0416;18104 R001.0387;21813 R001.0417;21882 R001.0389;21632 R001.0418;21656 R001.0391;21813 R001.0419;21882 R001.0393;22160 R001.0420;22250 R001.0395;24221 R001.0421;24252 R001.0397;18080 R001.0422;21855 R001.0399;18840 R001.0423;22498 R001.0401;24641 R001.0424;24668 R001.0403;24795 R001.0425;24850 R001.0405;24705 R001.0426;24750 R001.0407;24795 R001.0427;24850 R001.0409;24925 R001.0428;24980 R001.0411;25013 R001.0429;25051 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03952
end
