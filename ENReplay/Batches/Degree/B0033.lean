module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P001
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P036

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (205) 32768, degreeTerms% "00048 1;00052 -1;00181 -1;00329 -1;00490 -1;00611 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00052 P001.0442;00181 P001.0444;00329 P001.0445;00490 P001.0446;00611 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2445077) 33554432, degreeTerms% "00187 1;00189 -1;01032 -1;01323 -1;01853 -1;02070 -1;02533 -1;02650 -1;02698 -1;03039 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00189 P001.0464;01032 P001.0460;01323 P001.0454;01853 P002.0640;02070 P001.0455;02533 P001.0462;02650 P001.0458;02698 P001.0463;03039 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1374811) 33554432, degreeTerms% "00187 1;00205 -1;00774 -1;01323 -1;01146 -1;02070 -1;01866 -1;02650 -1;02109 -1;03039 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00205 P001.0464;00774 P001.0452;01146 P001.0453;01323 P001.0454;02070 P001.0455;01866 P001.0456;02109 P001.0457;02650 P001.0458;03039 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2393887) 67108864, degreeTerms% "00187 1;00195 -1;00788 -1;01853 -1;01146 -1;02070 -1;01332 -1;02698 -1;02109 -1;03039 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00195 P001.0464;00788 P002.0641;01146 P001.0453;01853 P002.0640;02070 P001.0455;01332 P001.0466;02109 P001.0457;02698 P001.0463;03039 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5493) 67108864, degreeTerms% "00187 1;00188 -1;01041 -1;02533 -1;01866 -1;02650 -1;01332 -1;02698 -1;02109 -1;03039 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00188 P001.0464;01041 P001.0468;01866 P001.0456;01332 P001.0466;02109 P001.0457;02533 P001.0462;02650 P001.0458;02698 P001.0463;03039 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2706767) 33554432, degreeTerms% "01028 1;01032 -1;03960 -1;04227 -1;05184 -1;05839 -1;05477 -1;06374 -1;08331 -1;08900 -1;05978 -1;06268 -1;08548 -1;08723 -1;09611 -1;09717 -1;10042 -1;10189 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01032 P001.0608;03960 P001.0625;04227 P001.0610;05184 P001.0626;05839 P001.0612;05978 P001.0627;06268 P001.0614;08548 P005.1606;08723 P001.0616;05477 P001.0629;06374 P001.0618;08331 P001.0630;08900 P001.0620;09611 P001.0631;09717 P001.0622;10042 P001.0632;10189 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3966805) 33554432, degreeTerms% "01028 1;01037 -1;03908 -1;04227 -1;05085 -1;05839 -1;06043 -1;06374 -1;08629 -1;08900 -1;05425 -1;06268 -1;08241 -1;08723 -1;09545 -1;09717 -1;09992 -1;10189 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01037 P001.0608;03908 P001.0609;04227 P001.0610;05085 P001.0611;05839 P001.0612;05425 P001.0613;06268 P001.0614;08241 P001.0615;08723 P001.0616;06043 P001.0617;06374 P001.0618;08629 P001.0619;08900 P001.0620;09545 P001.0621;09717 P001.0622;09992 P001.0623;10189 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (168677) 33554432, degreeTerms% "01028 1;01031 -1;04717 -1;05184 -1;05085 -1;05839 -1;07054 -1;08331 -1;08629 -1;08900 -1;07032 -1;08548 -1;08241 -1;08723 -1;09786 -1;10042 -1;09992 -1;10189 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01031 P001.0608;04717 P001.0633;05085 P001.0611;05184 P001.0626;05839 P001.0612;07032 P005.1607;08241 P001.0615;08548 P005.1606;08723 P001.0616;07054 P001.0635;08629 P001.0619;08331 P001.0630;08900 P001.0620;09786 P001.0636;09992 P001.0623;10042 P001.0632;10189 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (66961) 4194304, degreeTerms% "01028 1;01029 -1;04966 -1;05477 -1;06043 -1;06374 -1;07054 -1;08331 -1;08629 -1;08900 -1;09499 -1;09611 -1;09545 -1;09717 -1;09786 -1;10042 -1;09992 -1;10189 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01029 P001.0608;04966 P002.0644;06043 P001.0617;05477 P001.0629;06374 P001.0618;07054 P001.0635;08629 P001.0619;08331 P001.0630;08900 P001.0620;09499 P005.1611;09545 P001.0621;09611 P001.0631;09717 P001.0622;09786 P001.0636;09992 P001.0623;10042 P001.0632;10189 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2618805) 67108864, degreeTerms% "01028 1;01030 -1;04947 -1;05978 -1;05425 -1;06268 -1;07032 -1;08548 -1;08241 -1;08723 -1;09499 -1;09611 -1;09545 -1;09717 -1;09786 -1;10042 -1;09992 -1;10189 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01030 P001.0608;04947 P001.0637;05425 P001.0613;05978 P001.0627;06268 P001.0614;07032 P005.1607;08241 P001.0615;08548 P005.1606;08723 P001.0616;09499 P005.1611;09545 P001.0621;09611 P001.0631;09717 P001.0622;09786 P001.0636;09992 P001.0623;10042 P001.0632;10189 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (69023) 2097152, degreeTerms% "03955 1;03960 -1;15973 -1;16044 -1;16299 -1;16480 -1;16344 -1;16574 -1;17696 -1;17821 -1;16739 -2;16964 -2;18146 -2;18548 -2;18250 -2;18676 -2;19096 -2;19603 -2;19381 -1;19443 -1;20031 -1;20101 -1;20134 -1;20203 -1;20273 -1;20360 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03960 P001.0609;15973 P004.1532;16044 P004.1533;16299 P004.1534;16480 P004.1535;16344 P005.1601;16574 P004.1537;17696 P004.1538;17821 P004.1539;16739 P004.1540;16964 P004.1541;18146 P004.1542;18548 P004.1543;18250 P004.1544;18676 P004.1545;19096 P004.1546;19603 P004.1547;16739 P004.1548;16964 P004.1549;18146 P004.1550;18548 P004.1551;18250 P004.1552;18676 P004.1553;19096 P004.1554;19603 P004.1555;19381 P004.1556;19443 P004.1557;20031 P004.1558;20101 P004.1559;20134 P004.1560;20203 P004.1561;20273 P004.1562;20360 P004.1563"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2365565) 67108864, degreeTerms% "03955 1;03959 -1;16016 -1;16044 -1;16429 -1;16480 -1;16522 -1;16574 -1;17781 -1;17821 -1;16904 -2;16964 -2;18458 -2;18548 -2;18628 -2;18676 -2;19548 -2;19603 -2;18969 -1;19443 -1;20062 -1;20101 -1;20164 -1;20203 -1;20312 -1;20360 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03959 P001.0609;16016 P005.1604;16044 P004.1533;16429 P004.1565;16480 P004.1535;16522 P004.1566;16574 P004.1537;17781 P004.1567;17821 P004.1539;16904 P005.1609;16964 P004.1541;18458 P004.1569;18548 P004.1543;18628 P004.1596;18676 P004.1545;19548 P004.1571;19603 P004.1547;16904 P005.1605;16964 P004.1549;18458 P004.1573;18548 P004.1551;18628 P005.1602;18676 P004.1553;19548 P004.1575;19603 P004.1555;18969 P004.1576;19443 P004.1557;20062 P004.1577;20101 P004.1559;20164 P004.1578;20203 P004.1561;20312 P004.1579;20360 P004.1563"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (4457377) 67108864, degreeTerms% "03955 1;03958 -1;16226 -1;16299 -1;16429 -1;16480 -1;17663 -1;17696 -1;17781 -1;17821 -1;18074 -2;18146 -2;18458 -2;18548 -2;19051 -2;19096 -2;19548 -2;19603 -2;20011 -1;20031 -1;20062 -1;20101 -1;20234 -1;20273 -1;20312 -1;20360 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03958 P001.0609;16226 P004.1580;16299 P004.1534;16429 P004.1565;16480 P004.1535;17663 P004.1581;17696 P004.1538;17781 P004.1567;17821 P004.1539;18074 P004.1582;18146 P004.1542;18458 P004.1569;18548 P004.1543;19051 P004.1583;19096 P004.1546;19548 P004.1571;19603 P004.1547;18074 P004.1584;18146 P004.1550;18458 P004.1573;18548 P004.1551;19051 P004.1585;19096 P004.1554;19548 P004.1575;19603 P004.1555;20011 P004.1586;20031 P004.1558;20062 P004.1577;20101 P004.1559;20234 P004.1587;20273 P004.1562;20312 P004.1579;20360 P004.1563"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1296595) 33554432, degreeTerms% "03955 1;03957 -1;16256 -1;16344 -1;16522 -1;16574 -1;17663 -1;17696 -1;17781 -1;17821 -1;18211 -2;18250 -2;18628 -2;18676 -2;19051 -2;19096 -2;19548 -2;19603 -2;20116 -1;20134 -1;20164 -1;20203 -1;20234 -1;20273 -1;20312 -1;20360 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03957 P001.0609;16256 P004.1588;16344 P005.1601;16522 P004.1566;16574 P004.1537;17663 P004.1581;17696 P004.1538;17781 P004.1567;17821 P004.1539;18211 P004.1597;18250 P004.1544;18628 P004.1596;18676 P004.1545;19051 P004.1583;19096 P004.1546;19548 P004.1571;19603 P004.1547;18211 P005.1603;18250 P004.1552;18628 P005.1602;18676 P004.1553;19051 P004.1585;19096 P004.1554;19548 P004.1575;19603 P004.1555;20116 P004.1591;20134 P004.1560;20164 P004.1578;20203 P004.1561;20234 P004.1587;20273 P004.1562;20312 P004.1579;20360 P004.1563"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-197387) 16777216, degreeTerms% "03955 1;03956 -1;16689 -1;16739 -1;16904 -1;16964 -1;18074 -1;18146 -1;18458 -1;18548 -1;18211 -1;18250 -1;18628 -1;18676 -1;19051 -1;19096 -1;19548 -1;19603 -1;18921 -1;19381 -1;18969 -1;19443 -1;20011 -1;20031 -1;20062 -1;20101 -1;20116 -1;20134 -1;20164 -1;20203 -1;20234 -1;20273 -1;20312 -1;20360 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03956 P004.1592;16689 P004.1593;16739 P004.1540;16904 P005.1609;16964 P004.1541;18074 P004.1582;18146 P004.1542;18458 P004.1569;18548 P004.1543;18211 P004.1597;18250 P004.1544;18628 P004.1596;18676 P004.1545;19051 P004.1583;19096 P004.1546;19548 P004.1571;19603 P004.1547;18921 P004.1594;19381 P004.1556;18969 P004.1576;19443 P004.1557;20011 P004.1586;20031 P004.1558;20062 P004.1577;20101 P004.1559;20116 P004.1591;20134 P004.1560;20164 P004.1578;20203 P004.1561;20234 P004.1587;20273 P004.1562;20312 P004.1579;20360 P004.1563"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-197387) 16777216, degreeTerms% "03955 1;03956 -1;16689 -1;16739 -1;16904 -1;16964 -1;18074 -1;18146 -1;18458 -1;18548 -1;18211 -1;18250 -1;18628 -1;18676 -1;19051 -1;19096 -1;19548 -1;19603 -1;18921 -1;19381 -1;18969 -1;19443 -1;20011 -1;20031 -1;20062 -1;20101 -1;20116 -1;20134 -1;20164 -1;20203 -1;20234 -1;20273 -1;20312 -1;20360 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;00002 -1;00027 -1;00074 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -1;00017 -1;00074 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-144333) 16777216, degreeTerms% "00013 1;00028 -1;00114 -1;00402 -1;00270 -1;00576 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00028 P001.0442;00114 P001.0471;00270 P001.0445;00402 P001.0472;00576 P001.0447"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14699699) 67108864, degreeTerms% "00013 1;00014 -1;00225 -1;00402 -1;00471 -1;00576 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00014 P001.0442;00225 P001.0450;00402 P001.0472;00471 P001.0446;00576 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1608243) 67108864, degreeTerms% "00013 1;00018 -1;00162 -1;00270 -1;00471 -1;00576 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00018 P001.0442;00162 P001.0444;00270 P001.0445;00471 P001.0446;00576 P001.0447"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-378125) 4194304, degreeTerms% "00222 1;00224 -1;01087 -1;01382 -1;01906 -1;02154 -1;02524 -1;02726 -1;02774 -1;03060 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00224 P001.0464;01087 P001.0460;01382 P001.0454;01906 P002.0640;02154 P001.0455;02524 P001.0473;02726 P001.0458;02774 P001.0463;03060 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-337335) 8388608, degreeTerms% "00222 1;00240 -1;00811 -1;01382 -1;01243 -1;02154 -1;01956 -1;02726 -1;02241 -1;03060 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00240 P001.0464;00811 P001.0452;01243 P001.0453;01382 P001.0454;02154 P001.0455;01956 P001.0456;02241 P001.0457;02726 P001.0458;03060 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3306701) 67108864, degreeTerms% "00222 1;00230 -1;00862 -1;01906 -1;01243 -1;02154 -1;01411 -1;02774 -1;02241 -1;03060 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00230 P001.0464;00862 P002.0641;01243 P001.0453;01906 P002.0640;02154 P001.0455;01411 P001.0466;02241 P001.0457;02774 P001.0463;03060 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1137015) 67108864, degreeTerms% "00222 1;00223 -1;01002 -1;02524 -1;01956 -1;02726 -1;01411 -1;02774 -1;02241 -1;03060 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00223 P001.0464;01002 P001.0474;01956 P001.0456;01411 P001.0466;02241 P001.0457;02524 P001.0473;02726 P001.0458;02774 P001.0463;03060 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-913009) 33554432, degreeTerms% "01083 1;01087 -1;03966 -1;04249 -1;05198 -1;05868 -1;05470 -1;06367 -1;08336 -1;08907 -1;06003 -1;06303 -1;08574 -1;08765 -1;09606 -1;09736 -1;10049 -1;10208 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01087 P001.0608;03966 P001.0625;04249 P001.0610;05198 P001.0626;05868 P001.0612;06003 P001.0627;06303 P001.0614;08574 P005.1606;08765 P001.0616;05470 P001.0629;06367 P001.0618;08336 P001.0630;08907 P001.0620;09606 P002.0642;09736 P001.0622;10049 P001.0632;10208 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6638415) 67108864, degreeTerms% "01083 1;01092 -1;03927 -1;04249 -1;05148 -1;05868 -1;06030 -1;06367 -1;08649 -1;08907 -1;05452 -1;06303 -1;08276 -1;08765 -1;09578 -1;09736 -1;10013 -1;10208 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01092 P001.0608;03927 P001.0609;04249 P001.0610;05148 P001.0611;05868 P001.0612;05452 P001.0613;06303 P001.0614;08276 P001.0615;08765 P001.0616;06030 P001.0617;06367 P001.0618;08649 P001.0619;08907 P001.0620;09578 P001.0621;09736 P001.0622;10013 P001.0623;10208 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-64657) 1048576, degreeTerms% "01083 1;01086 -1;04743 -1;05198 -1;05148 -1;05868 -1;07075 -1;08336 -1;08649 -1;08907 -1;07092 -1;08574 -1;08276 -1;08765 -1;09794 -1;10049 -1;10013 -1;10208 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01086 P001.0608;04743 P001.0633;05148 P001.0611;05198 P001.0626;05868 P001.0612;07092 P005.1607;08276 P001.0615;08574 P005.1606;08765 P001.0616;07075 P001.0635;08649 P001.0619;08336 P001.0630;08907 P001.0620;09794 P005.1600;10013 P001.0623;10049 P001.0632;10208 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (498803) 33554432, degreeTerms% "01083 1;01084 -1;04941 -1;05470 -1;06030 -1;06367 -1;07075 -1;08336 -1;08649 -1;08907 -1;09495 -1;09606 -1;09578 -1;09736 -1;09794 -1;10049 -1;10013 -1;10208 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01084 P001.0608;04941 P002.0644;06030 P001.0617;05470 P001.0629;06367 P001.0618;07075 P001.0635;08649 P001.0619;08336 P001.0630;08907 P001.0620;09495 P002.0648;09578 P001.0621;09606 P002.0642;09736 P001.0622;09794 P005.1600;10013 P001.0623;10049 P001.0632;10208 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-86629) 8388608, degreeTerms% "01083 1;01085 -1;04972 -1;06003 -1;05452 -1;06303 -1;07092 -1;08574 -1;08276 -1;08765 -1;09495 -1;09606 -1;09578 -1;09736 -1;09794 -1;10049 -1;10013 -1;10208 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01085 P001.0608;04972 P001.0637;05452 P001.0613;06003 P001.0627;06303 P001.0614;07092 P005.1607;08276 P001.0615;08574 P005.1606;08765 P001.0616;09495 P002.0648;09578 P001.0621;09606 P002.0642;09736 P001.0622;09794 P005.1600;10013 P001.0623;10049 P001.0632;10208 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7281955) 67108864, degreeTerms% "03961 1;03966 -1;15974 -1;16045 -1;16301 -1;16482 -1;16343 -1;16573 -1;17697 -1;17822 -1;16741 -2;16966 -2;18149 -2;18551 -2;18249 -2;18675 -2;19097 -2;19604 -2;19386 -1;19448 -1;20032 -1;20102 -1;20133 -1;20204 -1;20274 -1;20361 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03966 P001.0609;15974 P004.1532;16045 P004.1533;16301 P004.1534;16482 P004.1535;16343 P005.1601;16573 P004.1537;17697 P004.1538;17822 P004.1539;16741 P004.1540;16966 P004.1541;18149 P004.1542;18551 P004.1543;18249 P004.1544;18675 P004.1545;19097 P004.1546;19604 P004.1547;16741 P004.1548;16966 P004.1549;18149 P004.1550;18551 P004.1551;18249 P004.1552;18675 P004.1553;19097 P004.1554;19604 P004.1555;19386 P004.1556;19448 P004.1557;20032 P004.1558;20102 P004.1559;20133 P004.1560;20204 P004.1561;20274 P004.1562;20361 P004.1563"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-465857) 67108864, degreeTerms% "03961 1;03965 -1;16019 -1;16045 -1;16434 -1;16482 -1;16520 -1;16573 -1;17784 -1;17822 -1;16908 -2;16966 -2;18461 -2;18551 -2;18627 -2;18675 -2;19549 -2;19604 -2;18973 -1;19448 -1;20063 -1;20102 -1;20165 -1;20204 -1;20313 -1;20361 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03965 P001.0609;16019 P005.1604;16045 P004.1533;16434 P004.1565;16482 P004.1535;16520 P004.1566;16573 P004.1537;17784 P004.1567;17822 P004.1539;16908 P005.1609;16966 P004.1541;18461 P004.1569;18551 P004.1543;18627 P004.1596;18675 P004.1545;19549 P004.1571;19604 P004.1547;16908 P005.1605;16966 P004.1549;18461 P004.1573;18551 P004.1551;18627 P005.1602;18675 P004.1553;19549 P004.1575;19604 P004.1555;18973 P004.1576;19448 P004.1557;20063 P004.1577;20102 P004.1559;20165 P004.1578;20204 P004.1561;20313 P004.1579;20361 P004.1563"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-821509) 33554432, degreeTerms% "03961 1;03964 -1;16229 -1;16301 -1;16434 -1;16482 -1;17665 -1;17697 -1;17784 -1;17822 -1;18077 -2;18149 -2;18461 -2;18551 -2;19052 -2;19097 -2;19549 -2;19604 -2;20012 -1;20032 -1;20063 -1;20102 -1;20235 -1;20274 -1;20313 -1;20361 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03964 P001.0609;16229 P004.1580;16301 P004.1534;16434 P004.1565;16482 P004.1535;17665 P004.1581;17697 P004.1538;17784 P004.1567;17822 P004.1539;18077 P004.1582;18149 P004.1542;18461 P004.1569;18551 P004.1543;19052 P004.1583;19097 P004.1546;19549 P004.1571;19604 P004.1547;18077 P004.1584;18149 P004.1550;18461 P004.1573;18551 P004.1551;19052 P004.1585;19097 P004.1554;19549 P004.1575;19604 P004.1555;20012 P004.1586;20032 P004.1558;20063 P004.1577;20102 P004.1559;20235 P004.1587;20274 P004.1562;20313 P004.1579;20361 P004.1563"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2827485) 67108864, degreeTerms% "03961 1;03963 -1;16254 -1;16343 -1;16520 -1;16573 -1;17665 -1;17697 -1;17784 -1;17822 -1;18210 -2;18249 -2;18627 -2;18675 -2;19052 -2;19097 -2;19549 -2;19604 -2;20115 -1;20133 -1;20165 -1;20204 -1;20235 -1;20274 -1;20313 -1;20361 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03963 P001.0609;16254 P004.1588;16343 P005.1601;16520 P004.1566;16573 P004.1537;17665 P004.1581;17697 P004.1538;17784 P004.1567;17822 P004.1539;18210 P004.1597;18249 P004.1544;18627 P004.1596;18675 P004.1545;19052 P004.1583;19097 P004.1546;19549 P004.1571;19604 P004.1547;18210 P005.1603;18249 P004.1552;18627 P005.1602;18675 P004.1553;19052 P004.1585;19097 P004.1554;19549 P004.1575;19604 P004.1555;20115 P004.1591;20133 P004.1560;20165 P004.1578;20204 P004.1561;20235 P004.1587;20274 P004.1562;20313 P004.1579;20361 P004.1563"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (364073) 67108864, degreeTerms% "03961 1;03962 -1;16691 -1;16741 -1;16908 -1;16966 -1;18077 -1;18149 -1;18461 -1;18551 -1;18210 -1;18249 -1;18627 -1;18675 -1;19052 -1;19097 -1;19549 -1;19604 -1;18925 -1;19386 -1;18973 -1;19448 -1;20012 -1;20032 -1;20063 -1;20102 -1;20115 -1;20133 -1;20165 -1;20204 -1;20235 -1;20274 -1;20313 -1;20361 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03962 P004.1592;16691 P004.1593;16741 P004.1540;16908 P005.1609;16966 P004.1541;18077 P004.1582;18149 P004.1542;18461 P004.1569;18551 P004.1543;18210 P004.1597;18249 P004.1544;18627 P004.1596;18675 P004.1545;19052 P004.1583;19097 P004.1546;19549 P004.1571;19604 P004.1547;18925 P004.1594;19386 P004.1556;18973 P004.1576;19448 P004.1557;20012 P004.1586;20032 P004.1558;20063 P004.1577;20102 P004.1559;20115 P004.1591;20133 P004.1560;20165 P004.1578;20204 P004.1561;20235 P004.1587;20274 P004.1562;20313 P004.1579;20361 P004.1563"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (364073) 67108864, degreeTerms% "03961 1;03962 -1;16691 -1;16741 -1;16908 -1;16966 -1;18077 -1;18149 -1;18461 -1;18551 -1;18210 -1;18249 -1;18627 -1;18675 -1;19052 -1;19097 -1;19549 -1;19604 -1;18925 -1;19386 -1;18973 -1;19448 -1;20012 -1;20032 -1;20063 -1;20102 -1;20115 -1;20133 -1;20165 -1;20204 -1;20235 -1;20274 -1;20313 -1;20361 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3064305) 67108864, degreeTerms% "00087 1;00089 -1;00302 -1;00539 -1;00607 -1;00692 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00089 P001.0443;00302 P001.0477;00539 P001.0478;00607 P001.0479;00692 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3278157) 67108864, degreeTerms% "00087 1;00090 -1;00298 -1;00539 -1;00600 -1;00692 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00090 P001.0443;00298 P001.0481;00539 P001.0478;00600 P001.0482;00692 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3076073) 33554432, degreeTerms% "00087 1;00088 -1;00458 -1;00607 -1;00600 -1;00692 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00088 P001.0443;00458 P001.0483;00600 P001.0482;00607 P001.0479;00692 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-632151) 67108864, degreeTerms% "00285 1;00288 -1;01118 -1;01456 -1;02042 -1;02286 -1;02563 -1;02799 -1;03098 -1;03344 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00288 P001.0481;01118 P001.0572;01456 P001.0524;02042 P001.0532;02286 P001.0526;02563 P001.0573;02799 P001.0528;03098 P001.0534;03344 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2538639) 67108864, degreeTerms% "00285 1;00298 -1;00886 -1;01456 -1;01529 -1;02286 -1;02430 -1;02799 -1;02929 -1;03344 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00298 P001.0481;00886 P001.0523;01456 P001.0524;01529 P001.0525;02286 P001.0526;02430 P001.0527;02799 P001.0528;02929 P001.0529;03344 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (332499) 33554432, degreeTerms% "00285 1;00287 -1;01171 -1;02042 -1;01529 -1;02286 -1;02719 -1;03098 -1;02929 -1;03344 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00287 P001.0481;01171 P001.0535;01529 P001.0525;02042 P001.0532;02286 P001.0526;02719 P001.0536;02929 P001.0529;03098 P001.0534;03344 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (803323) 67108864, degreeTerms% "00285 1;00286 -1;01963 -1;02563 -1;02430 -1;02799 -1;02719 -1;03098 -1;02929 -1;03344 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00286 P001.0481;01963 P001.0537;02430 P001.0527;02563 P001.0573;02799 P001.0528;02719 P001.0536;02929 P001.0529;03098 P001.0534;03344 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1069453) 33554432, degreeTerms% "00295 1;00302 -1;00890 -1;01460 -1;01538 -1;02290 -1;02434 -1;02804 -1;02941 -1;03353 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00302 P001.0481;00890 P001.0523;01460 P001.0524;01538 P001.0525;02290 P001.0526;02434 P001.0527;02804 P001.0528;02941 P001.0529;03353 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2089369) 67108864, degreeTerms% "00295 1;00298 -1;01119 -1;01460 -1;02047 -1;02290 -1;02564 -1;02804 -1;03107 -1;03353 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00298 P001.0481;01119 P001.0572;01460 P001.0524;02047 P001.0532;02290 P001.0526;02564 P001.0573;02804 P001.0528;03107 P001.0534;03353 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1215581) 33554432, degreeTerms% "00295 1;00297 -1;01180 -1;01538 -1;02047 -1;02290 -1;02733 -1;02941 -1;03107 -1;03353 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00297 P001.0481;01180 P001.0535;01538 P001.0525;02047 P001.0532;02290 P001.0526;02733 P001.0536;02941 P001.0529;03107 P001.0534;03353 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-607571) 33554432, degreeTerms% "00295 1;00296 -1;01967 -1;02434 -1;02564 -1;02804 -1;02733 -1;02941 -1;03107 -1;03353 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00296 P001.0481;01967 P001.0537;02434 P001.0527;02564 P001.0573;02804 P001.0528;02733 P001.0536;02941 P001.0529;03107 P001.0534;03353 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-375561) 33554432, degreeTerms% "01114 1;01118 -1;03972 -1;04258 -1;05219 -1;05887 -1;05496 -1;06409 -1;08343 -1;08914 -1;06073 -1;06408 -1;08661 -1;08913 -1;09618 -1;10220 -1;10626 -1;10875 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01118 P002.0680;03972 P002.0681;04258 P002.0653;05219 P002.0669;05887 P002.0655;06073 P002.0677;06408 P002.0657;08661 P002.0671;08913 P002.0659;05496 P002.0682;06409 P002.0661;08343 P002.0673;08914 P002.0663;09618 P002.0679;10220 P002.0665;10626 P002.0675;10875 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (778309) 67108864, degreeTerms% "01114 1;01119 -1;03971 -1;04258 -1;05218 -1;05887 -1;06074 -1;06409 -1;08662 -1;08914 -1;05495 -1;06408 -1;08342 -1;08913 -1;09617 -1;10220 -1;10625 -1;10875 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01119 P002.0651;03971 P002.0652;04258 P002.0653;05218 P002.0654;05887 P002.0655;05495 P002.0656;06408 P002.0657;08342 P002.0658;08913 P002.0659;06074 P002.0660;06409 P002.0661;08662 P002.0662;08914 P002.0663;09617 P002.0664;10220 P002.0665;10625 P002.0666;10875 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-14545) 33554432, degreeTerms% "01114 1;01117 -1;04908 -1;05219 -1;05218 -1;05887 -1;08233 -1;08343 -1;08662 -1;08914 -1;08232 -1;08661 -1;08342 -1;08913 -1;10357 -1;10626 -1;10625 -1;10875 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01117 P002.0680;04908 P002.0668;05218 P002.0654;05219 P002.0669;05887 P002.0655;08232 P002.0670;08342 P002.0658;08661 P002.0671;08913 P002.0659;08233 P002.0672;08662 P002.0662;08343 P002.0673;08914 P002.0663;10357 P002.0674;10625 P002.0666;10626 P002.0675;10875 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-121371) 4194304, degreeTerms% "01114 1;01115 -1;05072 -1;05496 -1;06074 -1;06409 -1;08233 -1;08343 -1;08662 -1;08914 -1;09512 -1;09618 -1;09617 -1;10220 -1;10357 -1;10626 -1;10625 -1;10875 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01115 P002.0680;05072 P002.0683;06074 P002.0660;05496 P002.0682;06409 P002.0661;08233 P002.0672;08662 P002.0662;08343 P002.0673;08914 P002.0663;09512 P002.0678;09617 P002.0664;09618 P002.0679;10220 P002.0665;10357 P002.0674;10625 P002.0666;10626 P002.0675;10875 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (149677) 67108864, degreeTerms% "01114 1;01116 -1;05070 -1;06073 -1;05495 -1;06408 -1;08232 -1;08661 -1;08342 -1;08913 -1;09512 -1;09618 -1;09617 -1;10220 -1;10357 -1;10626 -1;10625 -1;10875 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01116 P002.0680;05070 P002.0676;05495 P002.0656;06073 P002.0677;06408 P002.0657;08232 P002.0670;08342 P002.0658;08661 P002.0671;08913 P002.0659;09512 P002.0678;09617 P002.0664;09618 P002.0679;10220 P002.0665;10357 P002.0674;10625 P002.0666;10626 P002.0675;10875 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1797469) 67108864, degreeTerms% "00883 1;00890 -1;03837 -1;04130 -1;04153 -1;04645 -1;04856 -2;05691 -2;05743 -2;06859 -2;07328 -1;07914 -1;07951 -1;08160 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00890 P001.0523;03837 P001.0538;04130 P001.0539;04153 P001.0540;04645 P001.0541;04856 P001.0542;05691 P001.0543;05743 P001.0544;06859 P001.0545;04856 P001.0546;05691 P001.0547;05743 P001.0548;06859 P001.0549;07328 P001.0550;07914 P001.0551;07951 P001.0552;08160 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-104763) 67108864, degreeTerms% "00883 1;00886 -1;03971 -1;04130 -1;04564 -1;04645 -1;05495 -2;05691 -2;06659 -2;06859 -2;07714 -1;07914 -1;08070 -1;08160 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00886 P001.0523;03971 P001.0554;04130 P001.0539;04564 P001.0555;04645 P001.0541;05495 P001.0556;05691 P001.0543;06659 P001.0557;06859 P001.0545;05495 P001.0558;05691 P001.0547;06659 P001.0559;06859 P001.0549;07714 P001.0560;07914 P001.0551;08070 P001.0561;08160 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (121009) 33554432, degreeTerms% "00883 1;00885 -1;04001 -1;04153 -1;04564 -1;04645 -1;05583 -2;05743 -2;06659 -2;06859 -2;07751 -1;07951 -1;08070 -1;08160 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00885 P001.0523;04001 P001.0562;04153 P001.0540;04564 P001.0555;04645 P001.0541;05583 P001.0563;05743 P001.0544;06659 P001.0557;06859 P001.0545;05583 P001.0564;05743 P001.0548;06659 P001.0559;06859 P001.0549;07751 P001.0565;07951 P001.0552;08070 P001.0561;08160 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (812459) 67108864, degreeTerms% "00883 1;00884 -1;04786 -1;04856 -1;05495 -1;05691 -1;05583 -1;05743 -1;06659 -1;06859 -1;07218 -1;07328 -1;07714 -1;07914 -1;07751 -1;07951 -1;08070 -1;08160 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00884 P001.0566;04786 P001.0567;04856 P001.0542;05495 P001.0556;05691 P001.0543;05583 P001.0563;05743 P001.0544;06659 P001.0557;06859 P001.0545;07218 P001.0568;07328 P001.0550;07714 P001.0560;07914 P001.0551;07751 P001.0565;07951 P001.0552;08070 P001.0561;08160 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (812459) 67108864, degreeTerms% "00883 1;00884 -1;04786 -1;04856 -1;05495 -1;05691 -1;05583 -1;05743 -1;06659 -1;06859 -1;07218 -1;07328 -1;07714 -1;07914 -1;07751 -1;07951 -1;08070 -1;08160 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1523063) 67108864, degreeTerms% "03967 1;03972 -1;15975 -1;16046 -1;16304 -1;16485 -1;16347 -1;16579 -1;17698 -1;17823 -1;16744 -2;16969 -2;18155 -2;18557 -2;18252 -2;18678 -2;19153 -2;19671 -2;19404 -1;19466 -1;20072 -1;20391 -1;20174 -1;20441 -1;20534 -1;20640 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03972 P002.0652;15975 P005.1612;16046 P005.1613;16304 P005.1614;16485 P005.1615;16347 P005.1616;16579 P005.1617;17698 P005.1618;17823 P005.1619;16744 P005.1620;16969 P005.1621;18155 P005.1622;18557 P005.1623;18252 P005.1624;18678 P005.1625;19153 P005.1626;19671 P005.1627;16744 P005.1628;16969 P005.1629;18155 P005.1630;18557 P005.1631;18252 P005.1632;18678 P005.1633;19153 P005.1634;19671 P005.1635;19404 P005.1636;19466 P005.1637;20072 P005.1638;20391 P005.1639;20174 P005.1640;20441 P005.1641;20534 P005.1642;20640 P005.1643"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-261921) 67108864, degreeTerms% "03967 1;03971 -1;16022 -1;16046 -1;16437 -1;16485 -1;16527 -1;16579 -1;17786 -1;17823 -1;16912 -2;16969 -2;18467 -2;18557 -2;18633 -2;18678 -2;19605 -2;19671 -2;18986 -1;19466 -1;20362 -1;20391 -1;20414 -1;20441 -1;20582 -1;20640 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03971 P002.0652;16022 P005.1644;16046 P005.1613;16437 P005.1645;16485 P005.1615;16527 P005.1646;16579 P005.1617;17786 P005.1647;17823 P005.1619;16912 P005.1648;16969 P005.1621;18467 P005.1649;18557 P005.1623;18633 P005.1650;18678 P005.1625;19605 P005.1651;19671 P005.1627;16912 P005.1652;16969 P005.1629;18467 P005.1653;18557 P005.1631;18633 P005.1654;18678 P005.1633;19605 P005.1655;19671 P005.1635;18986 P005.1656;19466 P005.1637;20362 P005.1657;20391 P005.1639;20414 P005.1658;20441 P005.1641;20582 P005.1659;20640 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (919881) 67108864, degreeTerms% "03967 1;03970 -1;16230 -1;16304 -1;16437 -1;16485 -1;17679 -1;17698 -1;17786 -1;17823 -1;18083 -2;18155 -2;18467 -2;18557 -2;19098 -2;19153 -2;19605 -2;19671 -2;20033 -1;20072 -1;20362 -1;20391 -1;20486 -1;20534 -1;20582 -1;20640 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03970 P002.0652;16230 P005.1660;16304 P005.1614;16437 P005.1645;16485 P005.1615;17679 P005.1661;17698 P005.1618;17786 P005.1647;17823 P005.1619;18083 P005.1662;18155 P005.1622;18467 P005.1649;18557 P005.1623;19098 P005.1663;19153 P005.1626;19605 P005.1651;19671 P005.1627;18083 P005.1664;18155 P005.1630;18467 P005.1653;18557 P005.1631;19098 P005.1665;19153 P005.1634;19605 P005.1655;19671 P005.1635;20033 P005.1666;20072 P005.1638;20362 P005.1657;20391 P005.1639;20486 P005.1667;20534 P005.1642;20582 P005.1659;20640 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-402599) 33554432, degreeTerms% "03967 1;03969 -1;16282 -1;16347 -1;16527 -1;16579 -1;17679 -1;17698 -1;17786 -1;17823 -1;18216 -2;18252 -2;18633 -2;18678 -2;19098 -2;19153 -2;19605 -2;19671 -2;20135 -1;20174 -1;20414 -1;20441 -1;20486 -1;20534 -1;20582 -1;20640 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03969 P002.0652;16282 P005.1668;16347 P005.1616;16527 P005.1646;16579 P005.1617;17679 P005.1661;17698 P005.1618;17786 P005.1647;17823 P005.1619;18216 P005.1669;18252 P005.1624;18633 P005.1650;18678 P005.1625;19098 P005.1663;19153 P005.1626;19605 P005.1651;19671 P005.1627;18216 P005.1670;18252 P005.1632;18633 P005.1654;18678 P005.1633;19098 P005.1665;19153 P005.1634;19605 P005.1655;19671 P005.1635;20135 P005.1671;20174 P005.1640;20414 P005.1658;20441 P005.1641;20486 P005.1667;20534 P005.1642;20582 P005.1659;20640 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (835305) 67108864, degreeTerms% "03967 1;03968 -1;16694 -1;16744 -1;16912 -1;16969 -1;18083 -1;18155 -1;18467 -1;18557 -1;18216 -1;18252 -1;18633 -1;18678 -1;19098 -1;19153 -1;19605 -1;19671 -1;18938 -1;19404 -1;18986 -1;19466 -1;20033 -1;20072 -1;20362 -1;20391 -1;20135 -1;20174 -1;20414 -1;20441 -1;20486 -1;20534 -1;20582 -1;20640 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03968 P005.1672;16694 P005.1673;16744 P005.1620;16912 P005.1648;16969 P005.1621;18083 P005.1662;18155 P005.1622;18467 P005.1649;18557 P005.1623;18216 P005.1669;18252 P005.1624;18633 P005.1650;18678 P005.1625;19098 P005.1663;19153 P005.1626;19605 P005.1651;19671 P005.1627;18938 P005.1674;19404 P005.1636;18986 P005.1656;19466 P005.1637;20033 P005.1666;20072 P005.1638;20362 P005.1657;20391 P005.1639;20135 P005.1671;20174 P005.1640;20414 P005.1658;20441 P005.1641;20486 P005.1667;20534 P005.1642;20582 P005.1659;20640 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (835305) 67108864, degreeTerms% "03967 1;03968 -1;16694 -1;16744 -1;16912 -1;16969 -1;18083 -1;18155 -1;18467 -1;18557 -1;18216 -1;18252 -1;18633 -1;18678 -1;19098 -1;19153 -1;19605 -1;19671 -1;18938 -1;19404 -1;18986 -1;19466 -1;20033 -1;20072 -1;20362 -1;20391 -1;20135 -1;20174 -1;20414 -1;20441 -1;20486 -1;20534 -1;20582 -1;20640 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2349315) 67108864, degreeTerms% "00107 1;00111 -1;00326 -1;00573 -1;00572 -1;00715 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00111 P001.0443;00326 P001.0481;00572 P001.0478;00573 P001.0482;00715 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02160
end
