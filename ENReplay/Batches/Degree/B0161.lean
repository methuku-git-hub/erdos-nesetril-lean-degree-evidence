module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10176
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (735531) 67108864, degreeTerms% "08616 1;08618 -1;21923 -1;22914 -1;26527 -1;27005 -1;26541 -1;27012 -1;30887 -1;31013 -1;25062 -1;30438 -1;34716 -1;36796 -1;34729 -1;36813 -1;37867 -1;37918 -1;31299 -1;38252 -1;38256 -1;38343 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08618 B10176.17;21923 B10176.75;22914 B10176.26;26527 B10176.55;27005 B10176.27;26541 B10176.76;27012 B10176.109;30887 B10176.56;31013 B10176.29;25062 B10176.69;30438 B10176.30;34716 B10176.57;36796 B10176.31;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;31299 B10176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1588971) 33554432, degreeTerms% "08616 1;08617 -1;22665 -1;32038 -1;27519 -1;32174 -1;27549 -1;32189 -1;29682 -1;33137 -1;23526 -1;38137 -1;32210 -1;38162 -1;32220 -1;38176 -1;37015 -1;38227 -1;31299 -1;38252 -1;38256 -1;38343 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08617 B10176.17;22665 B10176.79;32038 B10176.34;27519 B10176.59;32174 B10176.35;27549 B10176.80;32189 B10176.36;29682 B10176.104;33137 B10176.37;23526 B10176.71;38137 B10176.97;32210 B10176.61;38162 B10176.98;32220 B10176.72;38176 B10176.99;37015 B10176.62;38227 B10176.41;31299 B10176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1007847) 16777216, degreeTerms% "00611 1;00624 -1;01544 -1;01794 -1;02829 -1;03378 -1;02822 -1;03373 -1;03540 -1;03719 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00624 B10176.125;01544 B10176.117;01794 B10176.138;02822 B10176.142;03373 B10176.120;02829 B10176.143;03378 B10176.139;03540 B10176.144;03719 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1449139) 16777216, degreeTerms% "00611 1;00617 -1;01681 -1;01794 -1;03040 -1;03378 -1;03035 -1;03373 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00617 B10176.125;01681 B10176.140;01794 B10176.138;03035 B10176.131;03373 B10176.120;03040 B10176.127;03378 B10176.139;03617 B10176.129;03719 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4632887) 67108864, degreeTerms% "00611 1;00612 -1;02122 -1;02829 -1;03040 -1;03378 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00612 B10176.125;02122 B10176.126;02829 B10176.143;03040 B10176.127;03378 B10176.139;03157 B10176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1014603) 16777216, degreeTerms% "00611 1;00614 -1;02110 -1;02822 -1;03035 -1;03373 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00614 B10176.125;02110 B10176.130;02822 B10176.142;03035 B10176.131;03373 B10176.120;03157 B10176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64953) 67108864, degreeTerms% "02108 1;02109 -1;08629 -1;09873 -1;09992 -1;11012 -1;12396 -1;12659 -1;12704 -1;13428 -1;12781 -1;13499 -1;13560 -1;13993 -1;12909 -1;13702 -1;13763 -1;14269 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02109 B10176.0;08629 B10176.82;12396 B10176.132;09873 B10176.84;12659 B10176.85;09992 B10176.86;12704 B10176.101;11012 B10176.88;13428 B10176.89;12781 B10176.9;12909 B10176.10;13499 B10176.11;13702 B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (354999) 67108864, degreeTerms% "02108 1;02118 -1;05229 -1;09873 -1;07506 -1;11012 -1;06439 -1;12659 -1;08950 -1;13428 -1;08678 -1;13499 -1;12043 -1;13993 -1;09198 -1;13702 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02118 B10176.0;05229 B10176.91;06439 B10176.92;07506 B10176.93;08950 B10176.94;08678 B10176.3;09198 B10176.4;12043 B10176.7;12163 B10176.8;09873 B10176.84;12659 B10176.85;11012 B10176.88;13428 B10176.89;13499 B10176.11;13702 B10176.12;13993 B10176.15;14269 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-225261) 67108864, degreeTerms% "02108 1;02114 -1;05383 -1;09992 -1;07506 -1;11012 -1;06502 -1;12704 -1;08950 -1;13428 -1;08748 -1;13560 -1;12043 -1;13993 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02114 B10176.0;05383 B10176.103;06502 B10176.96;07506 B10176.93;08950 B10176.94;08748 B10176.5;09259 B10176.6;12043 B10176.7;12163 B10176.8;09992 B10176.86;12704 B10176.101;11012 B10176.88;13428 B10176.89;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-143019) 67108864, degreeTerms% "02108 1;02123 -1;04585 -1;12396 -1;06439 -1;12659 -1;06502 -1;12704 -1;08950 -1;13428 -1;06683 -1;12909 -1;09198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02123 B10176.0;04585 B10176.137;06439 B10176.92;06502 B10176.96;08950 B10176.94;06683 B10176.2;09198 B10176.4;09259 B10176.6;12163 B10176.8;12396 B10176.132;12659 B10176.85;12704 B10176.101;13428 B10176.89;12909 B10176.10;13702 B10176.12;13763 B10176.14;14269 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-234075) 16777216, degreeTerms% "02108 1;02111 -1;05842 -1;12781 -1;08678 -1;13499 -1;08748 -1;13560 -1;12043 -1;13993 -1;06683 -1;12909 -1;09198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02111 B10176.0;05842 B10176.1;06683 B10176.2;08678 B10176.3;09198 B10176.4;08748 B10176.5;09259 B10176.6;12043 B10176.7;12163 B10176.8;12781 B10176.9;12909 B10176.10;13499 B10176.11;13702 B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (24493) 67108864, degreeTerms% "08623 1;08629 -1;17781 -1;19536 -1;19548 -1;20947 -1;22700 -1;26754 -1;26768 -1;30767 -1;22907 -1;27000 -1;27011 -1;31009 -1;30441 -1;36797 -1;36815 -1;37919 -1;32039 -1;32175 -1;32190 -1;33138 -1;38138 -1;38163 -1;38177 -1;38228 -1;38253 -1;38344 -1;38351 -1;38441 -1;38489 -1;38601 -1;38608 -1;38717 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08629 B10176.17;17781 B10176.18;19536 B10176.19;19548 B10176.20;20947 B10176.21;22700 B10176.22;26754 B10176.23;26768 B10176.24;30767 B10176.25;22907 B10176.26;27000 B10176.27;27011 B10176.109;31009 B10176.29;30441 B10176.30;36797 B10176.31;36815 B10176.32;37919 B10176.33;32039 B10176.34;32175 B10176.35;32190 B10176.36;33138 B10176.37;38138 B10176.97;38163 B10176.98;38177 B10176.99;38228 B10176.41;38253 B10176.42;38344 B10176.43;38351 B10176.44;38441 B10176.45;38489 B10176.46;38601 B10176.47;38608 B10176.48;38717 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1433) 4194304, degreeTerms% "08623 1;08628 -1;18128 -1;19536 -1;20019 -1;20947 -1;24713 -1;26754 -1;28110 -1;30767 -1;26516 -1;27000 -1;30882 -1;31009 -1;34719 -1;36797 -1;37868 -1;37919 -1;27520 -1;32175 -1;29684 -1;33138 -1;32217 -1;38163 -1;37017 -1;38228 -1;38261 -1;38344 -1;38390 -1;38441 -1;38500 -1;38601 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08628 B10176.17;18128 B10176.51;19536 B10176.19;20019 B10176.52;20947 B10176.21;24713 B10176.53;26754 B10176.23;28110 B10176.54;30767 B10176.25;26516 B10176.55;27000 B10176.27;30882 B10176.56;31009 B10176.29;34719 B10176.57;36797 B10176.31;37868 B10176.58;37919 B10176.33;27520 B10176.59;32175 B10176.35;29684 B10176.104;33138 B10176.37;32217 B10176.61;38163 B10176.98;37017 B10176.62;38228 B10176.41;38261 B10176.63;38344 B10176.43;38390 B10176.64;38441 B10176.45;38500 B10176.65;38601 B10176.47;38656 B10176.66;38717 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-335441) 67108864, degreeTerms% "08623 1;08627 -1;18153 -1;19548 -1;20019 -1;20947 -1;24749 -1;26768 -1;28110 -1;30767 -1;26538 -1;27011 -1;30882 -1;31009 -1;34734 -1;36815 -1;37868 -1;37919 -1;27550 -1;32190 -1;29684 -1;33138 -1;32228 -1;38177 -1;37017 -1;38228 -1;38273 -1;38351 -1;38390 -1;38441 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08627 B10176.17;18153 B10176.105;19548 B10176.20;20019 B10176.52;20947 B10176.21;24749 B10176.68;26768 B10176.24;28110 B10176.54;30767 B10176.25;26538 B10176.76;27011 B10176.109;30882 B10176.56;31009 B10176.29;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;27550 B10176.80;32190 B10176.36;29684 B10176.104;33138 B10176.37;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1533417) 67108864, degreeTerms% "08623 1;08626 -1;21654 -1;22700 -1;24713 -1;26754 -1;24749 -1;26768 -1;28110 -1;30767 -1;25065 -1;30441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;23531 -1;38138 -1;32217 -1;38163 -1;32228 -1;38177 -1;37017 -1;38228 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08626 B10176.17;21654 B10176.67;22700 B10176.22;24713 B10176.53;26754 B10176.23;24749 B10176.68;26768 B10176.24;28110 B10176.54;30767 B10176.25;25065 B10176.69;30441 B10176.30;34719 B10176.57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;23531 B10176.71;38138 B10176.97;32217 B10176.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1423355) 67108864, degreeTerms% "08623 1;08625 -1;21908 -1;22907 -1;26516 -1;27000 -1;26538 -1;27011 -1;30882 -1;31009 -1;25065 -1;30441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;31302 -1;38253 -1;38261 -1;38344 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08625 B10176.17;21908 B10176.75;22907 B10176.26;26516 B10176.55;27000 B10176.27;26538 B10176.76;27011 B10176.109;30882 B10176.56;31009 B10176.29;25065 B10176.69;30441 B10176.30;34719 B10176.57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;31302 B10176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (363907) 16777216, degreeTerms% "08623 1;08624 -1;22669 -1;32039 -1;27520 -1;32175 -1;27550 -1;32190 -1;29684 -1;33138 -1;23531 -1;38138 -1;32217 -1;38163 -1;32228 -1;38177 -1;37017 -1;38228 -1;31302 -1;38253 -1;38261 -1;38344 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08624 B10176.17;22669 B10176.79;32039 B10176.34;27520 B10176.59;32175 B10176.35;27550 B10176.80;32190 B10176.36;29684 B10176.104;33138 B10176.37;23531 B10176.71;38138 B10176.97;32217 B10176.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;31302 B10176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;00647 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00647 B10176.116;01584 B10176.117;01811 B10176.138;02871 B10176.142;03399 B10176.120;03003 B10176.143;03481 B10176.139;03571 B10176.144;03733 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;00647 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3570389) 67108864, degreeTerms% "00638 1;00641 -1;02060 -1;02871 -2;03399 -1;03121 -1;03571 -2;03733 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00641 B10176.125;02060 B10176.130;02871 B10176.142;02871 B10176.145;03399 B10176.120;03121 B10176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4581) 65536, degreeTerms% "00638 1;00639 -1;02263 -1;03003 -2;03481 -1;03121 -1;03571 -2;03733 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00639 B10176.125;02263 B10176.126;03003 B10176.143;03003 B10176.147;03481 B10176.139;03121 B10176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1311729) 67108864, degreeTerms% "02050 1;02051 -1;08635 -1;09880 -2;11019 -1;12379 -1;12651 -2;13421 -1;12754 -1;13466 -2;13973 -1;12882 -1;13669 -2;14249 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02051 B10176.0;08635 B10176.82;12379 B10176.132;09880 B10176.84;12651 B10176.100;09880 B10176.86;12651 B10176.101;11019 B10176.88;13421 B10176.102;12754 B10176.9;12882 B10176.10;13466 B10176.11;13669 B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;12026 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02056 B10176.90;05243 B10176.91;06411 B10176.92;07512 B10176.93;08916 B10176.94;08664 B10176.3;09185 B10176.4;12026 B10176.7;12144 B10176.8;09880 B10176.84;12651 B10176.100;11019 B10176.88;13421 B10176.102;13466 B10176.11;13669 B10176.12;13973 B10176.15;14249 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;12026 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (350267) 67108864, degreeTerms% "02050 1;02061 -1;04567 -1;12379 -1;06411 -2;12651 -2;08916 -1;13421 -1;06663 -1;12882 -1;09185 -2;13669 -2;12144 -1;14249 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02061 B10176.0;04567 B10176.137;06411 B10176.92;06411 B10176.96;08916 B10176.94;06663 B10176.2;09185 B10176.4;09185 B10176.6;12144 B10176.8;12379 B10176.132;12651 B10176.100;12651 B10176.101;13421 B10176.102;12882 B10176.10;13669 B10176.12;13669 B10176.14;14249 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (800077) 67108864, degreeTerms% "02050 1;02053 -1;05829 -1;12754 -1;08664 -2;13466 -2;12026 -1;13973 -1;06663 -1;12882 -1;09185 -2;13669 -2;12144 -1;14249 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02053 B10176.0;05829 B10176.1;06663 B10176.2;08664 B10176.3;09185 B10176.4;08664 B10176.5;09185 B10176.6;12026 B10176.7;12144 B10176.8;12754 B10176.9;12882 B10176.10;13466 B10176.11;13669 B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1282103) 67108864, degreeTerms% "08630 1;08635 -1;17782 -1;19538 -2;20948 -1;22697 -1;26755 -2;30768 -1;22915 -1;27009 -2;31014 -1;30439 -1;36801 -2;37920 -1;32040 -1;32176 -2;33139 -1;38139 -1;38164 -2;38229 -1;38254 -1;38345 -2;38442 -1;38490 -1;38602 -2;38718 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08635 B10176.17;17782 B10176.18;19538 B10176.19;19538 B10176.20;20948 B10176.21;22697 B10176.22;26755 B10176.23;26755 B10176.24;30768 B10176.25;22915 B10176.26;27009 B10176.27;27009 B10176.28;31014 B10176.29;30439 B10176.30;36801 B10176.31;36801 B10176.32;37920 B10176.33;32040 B10176.34;32176 B10176.35;32176 B10176.36;33139 B10176.37;38139 B10176.97;38164 B10176.98;38164 B10176.99;38229 B10176.41;38254 B10176.141;38345 B10176.43;38345 B10176.44;38442 B10176.45;38490 B10176.46;38602 B10176.47;38602 B10176.48;38718 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38602 -1;38657 -1;38718 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08634 B10176.50;18132 B10176.51;19538 B10176.19;20020 B10176.52;20948 B10176.21;24716 B10176.53;26755 B10176.23;28111 B10176.54;30768 B10176.25;26531 B10176.55;27009 B10176.27;30888 B10176.56;31014 B10176.29;34718 B10176.57;36801 B10176.31;37869 B10176.58;37920 B10176.33;27524 B10176.59;32176 B10176.35;29685 B10176.104;33139 B10176.37;32211 B10176.61;38164 B10176.98;37018 B10176.62;38229 B10176.41;38257 B10176.63;38345 B10176.43;38391 B10176.64;38442 B10176.45;38496 B10176.65;38602 B10176.47;38657 B10176.66;38718 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38602 -1;38657 -1;38718 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-521805) 67108864, degreeTerms% "08630 1;08633 -1;21650 -1;22697 -1;24716 -2;26755 -2;28111 -1;30768 -1;25063 -1;30439 -1;34718 -2;36801 -2;37869 -1;37920 -1;23527 -1;38139 -1;32211 -2;38164 -2;37018 -1;38229 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08633 B10176.17;21650 B10176.67;22697 B10176.22;24716 B10176.53;26755 B10176.23;24716 B10176.68;26755 B10176.24;28111 B10176.54;30768 B10176.25;25063 B10176.69;30439 B10176.30;34718 B10176.57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;23527 B10176.71;38139 B10176.97;32211 B10176.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B10176.62;38229 B10176.41;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-314759) 67108864, degreeTerms% "08630 1;08632 -1;21924 -1;22915 -1;26531 -2;27009 -2;30888 -1;31014 -1;25063 -1;30439 -1;34718 -2;36801 -2;37869 -1;37920 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08632 B10176.17;21924 B10176.75;22915 B10176.26;26531 B10176.55;27009 B10176.27;26531 B10176.76;27009 B10176.28;30888 B10176.56;31014 B10176.29;25063 B10176.69;30439 B10176.30;34718 B10176.57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;31300 B10176.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 B10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1255035) 16777216, degreeTerms% "08630 1;08631 -1;22666 -1;32040 -1;27524 -2;32176 -2;29685 -1;33139 -1;23527 -1;38139 -1;32211 -2;38164 -2;37018 -1;38229 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08631 B10176.17;22666 B10176.79;32040 B10176.34;27524 B10176.59;32176 B10176.35;27524 B10176.80;32176 B10176.36;29685 B10176.104;33139 B10176.37;23527 B10176.71;38139 B10176.97;32211 B10176.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B10176.62;38229 B10176.41;31300 B10176.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 B10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31037677) 67108864, degreeTerms% "00659 1;00665 -1;01605 -1;01822 -1;02913 -1;03428 -1;02961 -1;03423 -1;03592 -1;03747 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00665 B10176.125;01605 B10176.148;01822 B10176.138;02961 B10176.145;03423 B10176.120;02913 B10176.147;03428 B10176.149;03592 B10176.150;03747 B10176.124"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1950911) 33554432, degreeTerms% "00659 1;00667 -1;01602 -1;01822 -1;02968 -1;03428 -1;02906 -1;03423 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00667 B10176.151;01602 B10176.117;01822 B10176.138;02906 B10176.142;03423 B10176.120;02968 B10176.143;03428 B10176.149;03588 B10176.144;03747 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-15969201) 67108864, degreeTerms% "00659 1;00660 -1;02143 -1;02913 -1;02968 -1;03428 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00660 B10176.125;02143 B10176.152;02968 B10176.143;02913 B10176.147;03428 B10176.149;03170 B10176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1290765) 67108864, degreeTerms% "00659 1;00662 -1;02131 -1;02961 -1;02906 -1;03423 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00662 B10176.125;02131 B10176.130;02906 B10176.142;02961 B10176.145;03423 B10176.120;03170 B10176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1956129) 33554432, degreeTerms% "02129 1;02130 -1;08642 -1;09887 -1;09957 -1;11030 -1;12402 -1;12666 -1;12697 -1;13438 -1;12786 -1;13513 -1;13546 -1;14000 -1;12916 -1;13716 -1;13749 -1;14276 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02130 B10176.0;08642 B10176.82;12402 B10176.132;09887 B10176.84;12666 B10176.85;09957 B10176.86;12697 B10176.101;11030 B10176.88;13438 B10176.89;12786 B10176.9;12916 B10176.10;13513 B10176.11;13716 B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-986415) 67108864, degreeTerms% "02129 1;02139 -1;05257 -1;09887 -1;07518 -1;11030 -1;06453 -1;12666 -1;08964 -1;13438 -1;08699 -1;13513 -1;12050 -1;14000 -1;09211 -1;13716 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02139 B10176.0;05257 B10176.91;06453 B10176.92;07518 B10176.93;08964 B10176.94;08699 B10176.3;09211 B10176.4;12050 B10176.7;12175 B10176.8;09887 B10176.84;12666 B10176.85;11030 B10176.88;13438 B10176.89;13513 B10176.11;13716 B10176.12;14000 B10176.15;14276 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3000305) 67108864, degreeTerms% "02129 1;02135 -1;05320 -1;09957 -1;07518 -1;11030 -1;06488 -1;12697 -1;08964 -1;13438 -1;08727 -1;13546 -1;12050 -1;14000 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02135 B10176.0;05320 B10176.103;06488 B10176.96;07518 B10176.93;08964 B10176.94;08727 B10176.5;09238 B10176.6;12050 B10176.7;12175 B10176.8;09957 B10176.86;12697 B10176.101;11030 B10176.88;13438 B10176.89;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1619379) 67108864, degreeTerms% "02129 1;02144 -1;04591 -1;12402 -1;06453 -1;12666 -1;06488 -1;12697 -1;08964 -1;13438 -1;06690 -1;12916 -1;09211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02144 B10176.0;04591 B10176.137;06453 B10176.92;06488 B10176.96;08964 B10176.94;06690 B10176.2;09211 B10176.4;09238 B10176.6;12175 B10176.8;12402 B10176.132;12666 B10176.85;12697 B10176.101;13438 B10176.89;12916 B10176.10;13716 B10176.12;13749 B10176.14;14276 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1688549) 67108864, degreeTerms% "02129 1;02132 -1;05847 -1;12786 -1;08699 -1;13513 -1;08727 -1;13546 -1;12050 -1;14000 -1;06690 -1;12916 -1;09211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02132 B10176.0;05847 B10176.1;06690 B10176.2;08699 B10176.3;09211 B10176.4;08727 B10176.5;09238 B10176.6;12050 B10176.7;12175 B10176.8;12786 B10176.9;12916 B10176.10;13513 B10176.11;13716 B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-454047) 4194304, degreeTerms% "08636 1;08642 -1;17783 -1;19539 -1;19542 -1;20950 -1;22701 -1;26756 -1;26764 -1;30770 -1;22908 -1;27007 -1;27004 -1;31011 -1;30442 -1;36803 -1;36807 -1;37921 -1;32041 -1;32177 -1;32183 -1;33140 -1;38140 -1;38165 -1;38171 -1;38230 -1;38255 -1;38346 -1;38348 -1;38443 -1;38491 -1;38603 -1;38605 -1;38719 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08642 B10176.17;17783 B10176.18;19539 B10176.19;19542 B10176.20;20950 B10176.21;22701 B10176.22;26756 B10176.23;26764 B10176.24;30770 B10176.25;22908 B10176.153;27007 B10176.27;27004 B10176.28;31011 B10176.154;30442 B10176.30;36803 B10176.31;36807 B10176.32;37921 B10176.33;32041 B10176.34;32177 B10176.35;32183 B10176.36;33140 B10176.37;38140 B10176.97;38165 B10176.98;38171 B10176.99;38230 B10176.41;38255 B10176.155;38346 B10176.43;38348 B10176.44;38443 B10176.45;38491 B10176.46;38603 B10176.47;38605 B10176.48;38719 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1067869) 67108864, degreeTerms% "08636 1;08641 -1;18133 -1;19539 -1;20021 -1;20950 -1;24719 -1;26756 -1;28113 -1;30770 -1;26529 -1;27007 -1;30885 -1;31011 -1;34721 -1;36803 -1;37870 -1;37921 -1;27525 -1;32177 -1;29687 -1;33140 -1;32219 -1;38165 -1;37020 -1;38230 -1;38265 -1;38346 -1;38392 -1;38443 -1;38504 -1;38603 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08641 B10176.17;18133 B10176.51;19539 B10176.19;20021 B10176.52;20950 B10176.21;24719 B10176.53;26756 B10176.23;28113 B10176.54;30770 B10176.25;26529 B10176.55;27007 B10176.27;30885 B10176.156;31011 B10176.154;34721 B10176.57;36803 B10176.31;37870 B10176.58;37921 B10176.33;27525 B10176.59;32177 B10176.35;29687 B10176.104;33140 B10176.37;32219 B10176.61;38165 B10176.98;37020 B10176.62;38230 B10176.41;38265 B10176.63;38346 B10176.43;38392 B10176.64;38443 B10176.45;38504 B10176.65;38603 B10176.47;38658 B10176.66;38719 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1104135) 67108864, degreeTerms% "08636 1;08640 -1;18138 -1;19542 -1;20021 -1;20950 -1;24731 -1;26764 -1;28113 -1;30770 -1;26520 -1;27004 -1;30885 -1;31011 -1;34731 -1;36807 -1;37870 -1;37921 -1;27531 -1;32183 -1;29687 -1;33140 -1;32226 -1;38171 -1;37020 -1;38230 -1;38270 -1;38348 -1;38392 -1;38443 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08640 B10176.17;18138 B10176.105;19542 B10176.20;20021 B10176.52;20950 B10176.21;24731 B10176.68;26764 B10176.24;28113 B10176.54;30770 B10176.25;26520 B10176.76;27004 B10176.28;30885 B10176.156;31011 B10176.154;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;27531 B10176.80;32183 B10176.36;29687 B10176.104;33140 B10176.37;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (150973) 16777216, degreeTerms% "08636 1;08639 -1;21655 -1;22701 -1;24719 -1;26756 -1;24731 -1;26764 -1;28113 -1;30770 -1;25066 -1;30442 -1;34721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;23532 -1;38140 -1;32219 -1;38165 -1;32226 -1;38171 -1;37020 -1;38230 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08639 B10176.17;21655 B10176.67;22701 B10176.22;24719 B10176.53;26756 B10176.23;24731 B10176.68;26764 B10176.24;28113 B10176.54;30770 B10176.25;25066 B10176.69;30442 B10176.30;34721 B10176.57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;23532 B10176.71;38140 B10176.97;32219 B10176.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10614021) 67108864, degreeTerms% "08636 1;08638 -1;21909 -1;22908 -1;26529 -1;27007 -1;26520 -1;27004 -1;30885 -1;31011 -1;25066 -1;30442 -1;34721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;31303 -1;38255 -1;38265 -1;38346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08638 B10176.17;21909 B10176.157;22908 B10176.153;26529 B10176.55;27007 B10176.27;26520 B10176.76;27004 B10176.28;30885 B10176.156;31011 B10176.154;25066 B10176.69;30442 B10176.30;34721 B10176.57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;31303 B10176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1729775) 16777216, degreeTerms% "08636 1;08637 -1;22670 -1;32041 -1;27525 -1;32177 -1;27531 -1;32183 -1;29687 -1;33140 -1;23532 -1;38140 -1;32219 -1;38165 -1;32226 -1;38171 -1;37020 -1;38230 -1;31303 -1;38255 -1;38265 -1;38346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08637 B10176.17;22670 B10176.79;32041 B10176.34;27525 B10176.59;32177 B10176.35;27531 B10176.80;32183 B10176.36;29687 B10176.104;33140 B10176.37;23532 B10176.71;38140 B10176.97;32219 B10176.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;31303 B10176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-64329) 33554432, degreeTerms% "00576 1;00596 -1;01523 -1;01776 -1;02934 -1;03467 -1;02788 -1;03336 -1;03524 -1;03703 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00596 B10176.125;01523 B10176.117;01776 B10176.118;02788 B10176.142;03336 B10176.120;02934 B10176.143;03467 B10176.122;03524 B10176.144;03703 B10176.124"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2060803) 67108864, degreeTerms% "00576 1;00586 -1;01660 -1;01776 -1;03061 -1;03467 -1;03022 -1;03336 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00586 B10176.125;01660 B10176.140;01776 B10176.118;03022 B10176.131;03336 B10176.120;03061 B10176.127;03467 B10176.122;03604 B10176.129;03703 B10176.124"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-804511) 8388608, degreeTerms% "00576 1;00577 -1;02254 -1;02934 -1;03061 -1;03467 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00577 B10176.125;02254 B10176.126;02934 B10176.143;03061 B10176.127;03467 B10176.122;03099 B10176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3561735) 67108864, degreeTerms% "00576 1;00580 -1;02031 -1;02788 -1;03022 -1;03336 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00580 B10176.125;02031 B10176.130;02788 B10176.142;03022 B10176.131;03336 B10176.120;03099 B10176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-330457) 33554432, degreeTerms% "02240 1;02241 -1;08649 -1;09950 -1;10013 -1;11050 -1;12435 -1;12712 -1;12737 -1;13445 -1;12751 -1;13600 -1;13619 -1;14039 -1;13005 -1;13803 -1;13822 -1;14315 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02241 B10176.0;08649 B10176.82;12435 B10176.132;09950 B10176.84;12712 B10176.85;10013 B10176.86;12737 B10176.87;11050 B10176.88;13445 B10176.89;12751 B10176.106;13005 B10176.10;13600 B10176.11;13803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (127121) 67108864, degreeTerms% "02240 1;02250 -1;05306 -1;09950 -1;07531 -1;11050 -1;06614 -1;12712 -1;09076 -1;13445 -1;08804 -1;13600 -1;12102 -1;14039 -1;09299 -1;13803 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02250 B10176.0;05306 B10176.91;06614 B10176.92;07531 B10176.93;09076 B10176.94;08804 B10176.3;09299 B10176.4;12102 B10176.7;12224 B10176.8;09950 B10176.84;12712 B10176.85;11050 B10176.88;13445 B10176.89;13600 B10176.11;13803 B10176.12;14039 B10176.15;14315 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-487799) 33554432, degreeTerms% "02240 1;02246 -1;05404 -1;10013 -1;07531 -1;11050 -1;06649 -1;12737 -1;09076 -1;13445 -1;08888 -1;13619 -1;12102 -1;14039 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02246 B10176.0;05404 B10176.103;06649 B10176.96;07531 B10176.93;09076 B10176.94;08888 B10176.5;09346 B10176.6;12102 B10176.7;12224 B10176.8;10013 B10176.86;12737 B10176.87;11050 B10176.88;13445 B10176.89;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2027877) 67108864, degreeTerms% "02240 1;02255 -1;04632 -1;12435 -1;06614 -1;12712 -1;06649 -1;12737 -1;09076 -1;13445 -1;06767 -1;13005 -1;09299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02255 B10176.0;04632 B10176.137;06614 B10176.92;06649 B10176.96;09076 B10176.94;06767 B10176.2;09299 B10176.4;09346 B10176.6;12224 B10176.8;12435 B10176.132;12712 B10176.85;12737 B10176.87;13445 B10176.89;13005 B10176.10;13803 B10176.12;13822 B10176.14;14315 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (929777) 67108864, degreeTerms% "02240 1;02243 -1;05823 -1;12751 -1;08804 -1;13600 -1;08888 -1;13619 -1;12102 -1;14039 -1;06767 -1;13005 -1;09299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02243 B10176.0;05823 B10176.107;06767 B10176.2;08804 B10176.3;09299 B10176.4;08888 B10176.5;09346 B10176.6;12102 B10176.7;12224 B10176.8;12751 B10176.106;13005 B10176.10;13600 B10176.11;13803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1854481) 67108864, degreeTerms% "08643 1;08649 -1;17784 -1;19540 -1;19549 -1;20951 -1;22707 -1;26763 -1;26770 -1;30772 -1;22903 -1;26998 -1;27010 -1;31008 -1;30449 -1;36804 -1;36816 -1;37922 -1;32045 -1;32182 -1;32195 -1;33145 -1;38143 -1;38170 -1;38180 -1;38231 -1;38252 -1;38347 -1;38352 -1;38444 -1;38492 -1;38604 -1;38609 -1;38720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08649 B10176.17;17784 B10176.18;19540 B10176.19;19549 B10176.20;20951 B10176.21;22707 B10176.22;26763 B10176.23;26770 B10176.24;30772 B10176.25;22903 B10176.26;26998 B10176.27;27010 B10176.109;31008 B10176.29;30449 B10176.30;36804 B10176.31;36816 B10176.32;37922 B10176.33;32045 B10176.34;32182 B10176.35;32195 B10176.36;33145 B10176.37;38143 B10176.97;38170 B10176.98;38180 B10176.99;38231 B10176.41;38252 B10176.42;38347 B10176.43;38352 B10176.44;38444 B10176.45;38492 B10176.46;38604 B10176.47;38609 B10176.48;38720 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3049507) 67108864, degreeTerms% "08643 1;08648 -1;18134 -1;19540 -1;20024 -1;20951 -1;24728 -1;26763 -1;28124 -1;30772 -1;26514 -1;26998 -1;30880 -1;31008 -1;34737 -1;36804 -1;37871 -1;37922 -1;27527 -1;32182 -1;29691 -1;33145 -1;32259 -1;38170 -1;37025 -1;38231 -1;38283 -1;38347 -1;38393 -1;38444 -1;38528 -1;38604 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08648 B10176.17;18134 B10176.51;19540 B10176.19;20024 B10176.52;20951 B10176.21;24728 B10176.53;26763 B10176.23;28124 B10176.54;30772 B10176.25;26514 B10176.55;26998 B10176.27;30880 B10176.56;31008 B10176.29;34737 B10176.57;36804 B10176.31;37871 B10176.58;37922 B10176.33;27527 B10176.59;32182 B10176.35;29691 B10176.60;33145 B10176.37;32259 B10176.61;38170 B10176.98;37025 B10176.62;38231 B10176.41;38283 B10176.63;38347 B10176.43;38393 B10176.64;38444 B10176.45;38528 B10176.65;38604 B10176.47;38659 B10176.66;38720 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (124809) 67108864, degreeTerms% "08643 1;08647 -1;18154 -1;19549 -1;20024 -1;20951 -1;24755 -1;26770 -1;28124 -1;30772 -1;26536 -1;27010 -1;30880 -1;31008 -1;34746 -1;36816 -1;37871 -1;37922 -1;27552 -1;32195 -1;29691 -1;33145 -1;32264 -1;38180 -1;37025 -1;38231 -1;38286 -1;38352 -1;38393 -1;38444 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08647 B10176.17;18154 B10176.105;19549 B10176.20;20024 B10176.52;20951 B10176.21;24755 B10176.68;26770 B10176.24;28124 B10176.54;30772 B10176.25;26536 B10176.76;27010 B10176.109;30880 B10176.56;31008 B10176.29;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;27552 B10176.80;32195 B10176.36;29691 B10176.60;33145 B10176.37;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4991699) 67108864, degreeTerms% "08643 1;08646 -1;21665 -1;22707 -1;24728 -1;26763 -1;24755 -1;26770 -1;28124 -1;30772 -1;25075 -1;30449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;23545 -1;38143 -1;32259 -1;38170 -1;32264 -1;38180 -1;37025 -1;38231 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08646 B10176.17;21665 B10176.67;22707 B10176.22;24728 B10176.53;26763 B10176.23;24755 B10176.68;26770 B10176.24;28124 B10176.54;30772 B10176.25;25075 B10176.69;30449 B10176.30;34737 B10176.57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;23545 B10176.71;38143 B10176.97;32259 B10176.61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3771795) 67108864, degreeTerms% "08643 1;08645 -1;21903 -1;22903 -1;26514 -1;26998 -1;26536 -1;27010 -1;30880 -1;31008 -1;25075 -1;30449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;31299 -1;38252 -1;38283 -1;38347 -1;38286 -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08645 B10176.17;21903 B10176.75;22903 B10176.26;26514 B10176.55;26998 B10176.27;26536 B10176.76;27010 B10176.109;30880 B10176.56;31008 B10176.29;25075 B10176.69;30449 B10176.30;34737 B10176.57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;31299 B10176.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-107581) 2097152, degreeTerms% "08643 1;08644 -1;22676 -1;32045 -1;27527 -1;32182 -1;27552 -1;32195 -1;29691 -1;33145 -1;23545 -1;38143 -1;32259 -1;38170 -1;32264 -1;38180 -1;37025 -1;38231 -1;31299 -1;38252 -1;38283 -1;38347 -1;38286 -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08644 B10176.17;22676 B10176.79;32045 B10176.34;27527 B10176.59;32182 B10176.35;27552 B10176.80;32195 B10176.36;29691 B10176.60;33145 B10176.37;23545 B10176.71;38143 B10176.97;32259 B10176.61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;31299 B10176.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00645 B10176.116;01581 B10176.117;01808 B10176.118;02864 B10176.142;03394 B10176.120;03010 B10176.143;03483 B10176.122;03567 B10176.144;03731 B10176.124"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10352
end
