module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (501759) 16777216, degreeTerms% "01932 1;01935 -1;05099 -1;06311 -1;07126 -1;08774 -1;08588 -1;09141 -1;11975 -1;12078 -1;09530 -1;12542 -1;09850 -1;12642 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01935 P002.0921;05099 P002.0947;06311 P002.0924;07126 P002.0939;08774 P002.0925;08588 P002.0948;09141 P002.0928;11975 P002.0941;12078 P002.0929;09530 P003.0960;12542 P003.0963;09850 P002.0943;12642 P002.0933;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1771321) 67108864, degreeTerms% "01932 1;01934 -1;05204 -1;06332 -1;07186 -1;08788 -1;08588 -1;09141 -1;11975 -1;12078 -1;09595 -1;12584 -1;09976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01934 P002.0921;05204 P002.0956;06332 P002.0926;07186 P002.0940;08788 P002.0927;08588 P002.0948;09141 P002.0928;11975 P002.0941;12078 P002.0929;09595 P002.0952;12584 P002.0934;09976 P002.0944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2346211) 16777216, degreeTerms% "01932 1;01933 -1;05982 -1;12312 -1;07235 -1;12369 -1;09530 -1;12542 -1;09850 -1;12642 -1;09595 -1;12584 -1;09976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01933 P002.0921;05982 P002.0951;12312 P002.0955;07235 P002.0942;12369 P002.0931;09530 P003.0960;12542 P003.0963;09850 P002.0943;12642 P002.0933;09595 P002.0952;12584 P002.0934;09976 P002.0944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5575895) 67108864, degreeTerms% "04525 1;04531 -1;16146 -1;16540 -1;16565 -1;17803 -1;16568 -1;17805 -1;17860 -1;21582 -1;21690 -1;22127 -1;22202 -1;22778 -1;22204 -1;22779 -1;22936 -1;23302 -1;21699 -1;22132 -1;22208 -1;22785 -1;22210 -1;22786 -1;22941 -1;23308 -1;23516 -1;23642 -1;23682 -1;23767 -1;23684 -1;23768 -1;23831 -1;23907 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04531 P002.0922;16146 R000.0166;16540 R000.0167;16565 R000.0168;17803 R000.0169;16568 R000.0170;17805 R000.0171;17860 R000.0172;21582 R000.0173;21690 R000.0174;22127 R000.0175;22202 R000.0176;22778 R000.0177;22204 R000.0178;22779 R000.0179;22936 R000.0180;23302 R000.0181;21699 R000.0182;22132 R000.0183;22208 R000.0184;22785 R000.0185;22210 R000.0186;22786 R000.0187;22941 R000.0188;23308 R000.0189;23516 R000.0190;23642 R000.0191;23682 R000.0192;23767 R000.0193;23684 R000.0194;23768 R000.0195;23831 R000.0196;23907 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-992893) 67108864, degreeTerms% "04525 1;04530 -1;16405 -1;16540 -1;17739 -1;17803 -1;17740 -1;17805 -1;21564 -1;21582 -1;22090 -1;22127 -1;22723 -1;22778 -1;22724 -1;22779 -1;23254 -1;23302 -1;22095 -1;22132 -1;22730 -1;22785 -1;22731 -1;22786 -1;23260 -1;23308 -1;23621 -1;23642 -1;23719 -1;23767 -1;23720 -1;23768 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04530 P002.0922;16405 R000.0198;16540 R000.0167;17739 R000.0199;17803 R000.0169;17740 R000.0200;17805 R000.0171;21564 R000.0201;21582 R000.0173;22090 R000.0202;22127 R000.0175;22723 R000.0203;22778 R000.0177;22724 R000.0204;22779 R000.0179;23254 R000.0205;23302 R000.0181;22095 R000.0206;22132 R000.0183;22730 R000.0207;22785 R000.0185;22731 R000.0208;22786 R000.0187;23260 R000.0209;23308 R000.0189;23621 R000.0210;23642 R000.0191;23719 R000.0211;23767 R000.0193;23720 R000.0212;23768 R000.0195;23865 R000.0213;23907 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2844525) 67108864, degreeTerms% "04525 1;04529 -1;16423 -1;16565 -1;17739 -1;17803 -1;17775 -1;17860 -1;21564 -1;21582 -1;22157 -1;22202 -1;22723 -1;22778 -1;22897 -1;22936 -1;23254 -1;23302 -1;22163 -1;22208 -1;22730 -1;22785 -1;22902 -1;22941 -1;23260 -1;23308 -1;23659 -1;23682 -1;23719 -1;23767 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04529 P002.0922;16423 R000.0215;16565 R000.0168;17739 R000.0199;17803 R000.0169;17775 R000.0216;17860 R000.0172;21564 R000.0201;21582 R000.0173;22157 R000.0217;22202 R000.0176;22723 R000.0203;22778 R000.0177;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22163 R000.0219;22208 R000.0184;22730 R000.0207;22785 R000.0185;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-739885) 67108864, degreeTerms% "04525 1;04528 -1;16426 -1;16568 -1;17740 -1;17805 -1;17775 -1;17860 -1;21564 -1;21582 -1;22159 -1;22204 -1;22724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;22165 -1;22210 -1;22731 -1;22786 -1;22902 -1;22941 -1;23260 -1;23308 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04528 P002.0922;16426 R000.0230;16568 R000.0170;17740 R000.0200;17805 R000.0171;17775 R000.0216;17860 R000.0172;21564 R000.0201;21582 R000.0173;22159 R000.0225;22204 R000.0178;22724 R000.0204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22165 R000.0229;22210 R000.0186;22731 R000.0208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1403005) 8388608, degreeTerms% "04525 1;04527 -1;21625 -1;21690 -1;22090 -1;22127 -1;22157 -1;22202 -1;22723 -1;22778 -1;22159 -1;22204 -1;22724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04527 P002.0922;21625 R000.0224;21690 R000.0174;22090 R000.0202;22127 R000.0175;22157 R000.0217;22202 R000.0176;22723 R000.0203;22778 R000.0177;22159 R000.0225;22204 R000.0178;22724 R000.0204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;23491 R000.0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1076141) 8388608, degreeTerms% "04525 1;04526 -1;21634 -1;21699 -1;22095 -1;22132 -1;22163 -1;22208 -1;22730 -1;22785 -1;22165 -1;22210 -1;22731 -1;22786 -1;22902 -1;22941 -1;23260 -1;23308 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04526 P002.0922;21634 R000.0228;21699 R000.0182;22095 R000.0206;22132 R000.0183;22163 R000.0219;22208 R000.0184;22730 R000.0207;22785 R000.0185;22165 R000.0229;22210 R000.0186;22731 R000.0208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23491 R000.0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4376103) 67108864, degreeTerms% "01949 1;01953 -1;04537 -1;06161 -1;06318 -2;08802 -2;09134 -1;12083 -1;12318 -1;12421 -1;12581 -2;12744 -2;13002 -1;13361 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01953 P002.0921;04537 P002.0922;06161 P002.0923;06318 P002.0924;08802 P002.0925;06318 P002.0926;08802 P002.0927;09134 P002.0928;12083 P002.0929;12318 P002.0930;12421 P002.0931;12581 P003.0963;12744 P002.0933;12581 P003.0964;12744 P002.0935;13002 P002.0936;13361 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3642785) 67108864, degreeTerms% "01949 1;01952 -1;04844 -1;06161 -1;07206 -2;08802 -2;11981 -1;12083 -1;07288 -1;12421 -1;10025 -2;12744 -2;13132 -1;13361 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01952 P002.0921;04844 P002.0938;06161 P002.0923;07206 P002.0939;08802 P002.0925;07206 P002.0940;08802 P002.0927;11981 P002.0941;12083 P002.0929;07288 P002.0942;12421 P002.0931;10025 P002.0943;12744 P002.0933;10025 P002.0944;12744 P002.0935;13132 P002.0945;13361 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;01951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;12581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01951 P002.0946;05134 P002.0947;06318 P002.0924;07206 P002.0939;08802 P002.0925;08581 P002.0948;09134 P002.0928;11981 P002.0941;12083 P002.0929;09589 P003.0960;12581 P003.0963;10025 P002.0943;12744 P002.0933;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;01951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;12581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-419947) 16777216, degreeTerms% "01949 1;01950 -1;05995 -1;12318 -1;07288 -1;12421 -1;09589 -2;12581 -2;10025 -2;12744 -2;12823 -1;13002 -1;13132 -1;13361 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01950 P002.0921;05995 P002.0951;12318 P002.0930;07288 P002.0942;12421 P002.0931;09589 P003.0960;12581 P003.0963;10025 P002.0943;12744 P002.0933;09589 P003.0962;12581 P003.0964;10025 P002.0944;12744 P002.0935;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-700513) 67108864, degreeTerms% "04532 1;04537 -1;16147 -1;16542 -1;16566 -2;17807 -2;17859 -1;21583 -1;21691 -1;22128 -1;22203 -2;22780 -2;22935 -1;23303 -1;21700 -1;22133 -1;22209 -2;22787 -2;22940 -1;23309 -1;23517 -1;23643 -1;23683 -2;23769 -2;23832 -1;23908 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04537 P002.0922;16147 R000.0166;16542 R000.0167;16566 R000.0168;17807 R000.0169;16566 R000.0170;17807 R000.0171;17859 R000.0172;21583 R000.0173;21691 R000.0174;22128 R000.0175;22203 R000.0176;22780 R000.0177;22203 R000.0178;22780 R000.0179;22935 R000.0180;23303 R000.0181;21700 R000.0182;22133 R000.0183;22209 R000.0184;22787 R000.0185;22209 R000.0186;22787 R000.0187;22940 R000.0188;23309 R000.0189;23517 R000.0190;23643 R000.0191;23683 R000.0192;23769 R000.0193;23683 R000.0194;23769 R000.0195;23832 R000.0196;23908 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (719643) 33554432, degreeTerms% "04532 1;04536 -1;16407 -1;16542 -1;17741 -2;17807 -2;21565 -1;21583 -1;22091 -1;22128 -1;22725 -2;22780 -2;23255 -1;23303 -1;22096 -1;22133 -1;22732 -2;22787 -2;23261 -1;23309 -1;23622 -1;23643 -1;23721 -2;23769 -2;23866 -1;23908 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04536 P002.0922;16407 R000.0198;16542 R000.0167;17741 R000.0199;17807 R000.0169;17741 R000.0200;17807 R000.0171;21565 R000.0201;21583 R000.0173;22091 R000.0202;22128 R000.0175;22725 R000.0203;22780 R000.0177;22725 R000.0204;22780 R000.0179;23255 R000.0205;23303 R000.0181;22096 R000.0206;22133 R000.0183;22732 R000.0207;22787 R000.0185;22732 R000.0208;22787 R000.0187;23261 R000.0209;23309 R000.0189;23622 R000.0210;23643 R000.0191;23721 R000.0211;23769 R000.0193;23721 R000.0212;23769 R000.0195;23866 R000.0213;23908 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04535 R000.0214;16424 R000.0215;16566 R000.0168;17741 R000.0199;17807 R000.0169;17774 R000.0216;17859 R000.0172;21565 R000.0201;21583 R000.0173;22158 R000.0217;22203 R000.0176;22725 R000.0203;22780 R000.0177;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;22164 R000.0219;22209 R000.0184;22732 R000.0207;22787 R000.0185;22901 R000.0220;22940 R000.0188;23261 R000.0209;23309 R000.0189;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23832 -1;23866 -1;23908 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-987991) 67108864, degreeTerms% "04532 1;04534 -1;21626 -1;21691 -1;22091 -1;22128 -1;22158 -2;22203 -2;22725 -2;22780 -2;22896 -1;22935 -1;23255 -1;23303 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;23769 -2;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04534 P002.0922;21626 R000.0224;21691 R000.0174;22091 R000.0202;22128 R000.0175;22158 R000.0217;22203 R000.0176;22725 R000.0203;22780 R000.0177;22158 R000.0225;22203 R000.0178;22725 R000.0204;22780 R000.0179;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;23492 R000.0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (299279) 33554432, degreeTerms% "04532 1;04533 -1;21635 -1;21700 -1;22096 -1;22133 -1;22164 -2;22209 -2;22732 -2;22787 -2;22901 -1;22940 -1;23261 -1;23309 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;23769 -2;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04533 P002.0922;21635 R000.0228;21700 R000.0182;22096 R000.0206;22133 R000.0183;22164 R000.0219;22209 R000.0184;22732 R000.0207;22787 R000.0185;22164 R000.0229;22209 R000.0186;22732 R000.0208;22787 R000.0187;22901 R000.0220;22940 R000.0188;23261 R000.0209;23309 R000.0189;23492 R000.0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-8362567) 67108864, degreeTerms% "00074 1;00078 -1;00289 -1;00530 -1;00595 -1;00683 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00078 P001.0443;00289 P001.0477;00530 P001.0478;00595 P001.0479;00683 P001.0480"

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4861317) 67108864, degreeTerms% "00074 1;00084 -1;00279 -1;00530 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00084 P001.0443;00279 P001.0481;00530 P001.0478;00579 P001.0482;00683 P001.0480"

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3084933) 67108864, degreeTerms% "00074 1;00075 -1;00450 -1;00595 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00075 P001.0443;00450 P001.0483;00579 P001.0482;00595 P001.0479;00683 P001.0480"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-416809) 33554432, degreeTerms% "00271 1;00272 -1;01974 -1;02425 -1;02557 -1;02790 -1;02722 -1;02926 -1;03091 -1;03337 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00272 P001.0481;01974 P001.0537;02425 P003.0965;02557 P001.0573;02790 P001.0528;02722 P001.0536;02926 P001.0529;03091 P001.0534;03337 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-91119) 8388608, degreeTerms% "00271 1;00291 -1;00878 -1;02425 -1;01448 -1;02790 -1;01522 -1;02926 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00291 P001.0481;00878 P001.0566;01448 P001.0524;01522 P001.0525;02278 P001.0526;02425 P003.0965;02790 P001.0528;02926 P001.0529;03337 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-251037) 16777216, degreeTerms% "00271 1;00281 -1;01109 -1;02557 -1;01448 -1;02790 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00281 P001.0481;01109 P001.0572;01448 P001.0524;02030 P001.0532;02278 P001.0526;02557 P001.0573;02790 P001.0528;03091 P001.0534;03337 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-128291) 33554432, degreeTerms% "00271 1;00275 -1;01164 -1;02722 -1;01522 -1;02926 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00275 P001.0481;01164 P001.0535;01522 P001.0525;02030 P001.0532;02278 P001.0526;02722 P001.0536;02926 P001.0529;03091 P001.0534;03337 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2682649) 67108864, degreeTerms% "01969 1;01974 -1;04543 -1;06168 -1;06339 -1;08809 -1;06402 -1;08872 -1;09160 -1;12107 -1;12289 -1;12338 -1;12519 -1;12589 -1;12569 -1;12713 -1;13009 -1;13368 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01974 P002.0921;04543 P002.0922;06168 P002.0923;06339 P002.0924;08809 P002.0925;06402 P002.0926;08872 P002.0927;09160 P002.0928;12107 P002.0929;12289 P002.0955;12338 R000.0231;12519 P002.0932;12589 P002.0933;12569 P002.0934;12713 P002.0935;13009 P002.0936;13368 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (170357) 67108864, degreeTerms% "01969 1;01973 -1;04787 -1;06168 -1;07100 -1;08809 -1;07159 -1;08872 -1;11987 -1;12107 -1;07216 -1;12338 -1;09801 -1;12589 -1;09948 -1;12713 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01973 P002.0921;04787 P002.0938;06168 P002.0923;07100 P002.0939;08809 P002.0925;07159 P002.0940;08872 P002.0927;11987 P002.0941;12107 P002.0929;07216 R000.0232;12338 R000.0231;09801 P002.0943;12589 P002.0933;09948 P002.0944;12713 P002.0935;13056 P002.0945;13368 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1678899) 67108864, degreeTerms% "01969 1;01972 -1;05071 -1;06339 -1;07100 -1;08809 -1;08622 -1;09160 -1;11987 -1;12107 -1;09510 -1;12519 -1;09801 -1;12589 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01972 P002.0921;05071 P002.0947;06339 P002.0924;07100 P002.0939;08809 P002.0925;08622 P002.0948;09160 P002.0928;11987 P002.0941;12107 P002.0929;09510 P002.0949;12519 P002.0932;09801 P002.0943;12589 P002.0933;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (40297) 33554432, degreeTerms% "01969 1;01971 -1;05211 -1;06402 -1;07159 -1;08872 -1;08622 -1;09160 -1;11987 -1;12107 -1;09576 -1;12569 -1;09948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01971 P002.0921;05211 P002.0956;06402 P002.0926;07159 P002.0940;08872 P002.0927;08622 P002.0948;09160 P002.0928;11987 P002.0941;12107 P002.0929;09576 P002.0952;12569 P002.0934;09948 P002.0944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-949903) 67108864, degreeTerms% "01969 1;01970 -1;06026 -1;12289 -1;07216 -1;12338 -1;09510 -1;12519 -1;09801 -1;12589 -1;09576 -1;12569 -1;09948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01970 P002.0921;06026 P002.0951;12289 P002.0955;07216 R000.0232;12338 R000.0231;09510 P002.0949;12519 P002.0932;09801 P002.0943;12589 P002.0933;09576 P002.0952;12569 P002.0934;09948 P002.0944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2553349) 67108864, degreeTerms% "04538 1;04543 -1;16148 -1;16543 -1;16569 -1;17808 -1;16578 -1;17817 -1;17863 -1;21587 -1;21704 -2;22141 -2;22220 -2;22803 -2;22225 -2;22806 -2;22953 -2;23324 -2;23522 -1;23644 -1;23685 -1;23770 -1;23687 -1;23773 -1;23833 -1;23909 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04543 P002.0922;16148 R000.0166;16543 R000.0167;16569 R000.0168;17808 R000.0169;16578 R000.0170;17817 R000.0171;17863 R000.0172;21587 R000.0173;21704 R000.0174;22141 R000.0175;22220 R000.0176;22803 R000.0177;22225 R000.0178;22806 R000.0179;22953 R000.0180;23324 R000.0181;21704 R000.0182;22141 R000.0183;22220 R000.0184;22803 R000.0185;22225 R000.0186;22806 R000.0187;22953 R000.0188;23324 R000.0189;23522 R000.0190;23644 R000.0191;23685 R000.0192;23770 R000.0193;23687 R000.0233;23773 R000.0195;23833 R000.0196;23909 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (990217) 67108864, degreeTerms% "04538 1;04542 -1;16408 -1;16543 -1;17742 -1;17808 -1;17745 -1;17817 -1;21566 -1;21587 -1;22104 -2;22141 -2;22748 -2;22803 -2;22751 -2;22806 -2;23276 -2;23324 -2;23623 -1;23644 -1;23722 -1;23770 -1;23725 -1;23773 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04542 P002.0922;16408 R000.0198;16543 R000.0167;17742 R000.0199;17808 R000.0169;17745 R000.0200;17817 R000.0171;21566 R000.0201;21587 R000.0173;22104 R000.0202;22141 R000.0175;22748 R000.0203;22803 R000.0177;22751 R000.0204;22806 R000.0179;23276 R000.0205;23324 R000.0181;22104 R000.0206;22141 R000.0183;22748 R000.0207;22803 R000.0185;22751 R000.0208;22806 R000.0187;23276 R000.0209;23324 R000.0189;23623 R000.0210;23644 R000.0191;23722 R000.0211;23770 R000.0193;23725 R000.0212;23773 R000.0195;23867 R000.0213;23909 R000.0197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1674897) 33554432, degreeTerms% "04538 1;04541 -1;16427 -1;16569 -1;17742 -1;17808 -1;17780 -1;17863 -1;21566 -1;21587 -1;22175 -2;22220 -2;22748 -2;22803 -2;22914 -2;22953 -2;23276 -2;23324 -2;23662 -1;23685 -1;23722 -1;23770 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04541 P002.0922;16427 R000.0215;16569 R000.0168;17742 R000.0199;17808 R000.0169;17780 R000.0216;17863 R000.0172;21566 R000.0201;21587 R000.0173;22175 R000.0217;22220 R000.0176;22748 R000.0203;22803 R000.0177;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22175 R000.0219;22220 R000.0184;22748 R000.0207;22803 R000.0185;22914 R000.0220;22953 R000.0188;23276 R000.0209;23324 R000.0189;23662 R000.0221;23685 R000.0192;23722 R000.0211;23770 R000.0193;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (40721) 67108864, degreeTerms% "04538 1;04540 -1;16436 -1;16578 -1;17745 -1;17817 -1;17780 -1;17863 -1;21566 -1;21587 -1;22180 -2;22225 -2;22751 -2;22806 -2;22914 -2;22953 -2;23276 -2;23324 -2;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04540 P002.0922;16436 R000.0230;16578 R000.0170;17745 R000.0200;17817 R000.0171;17780 R000.0216;17863 R000.0172;21566 R000.0201;21587 R000.0173;22180 R000.0225;22225 R000.0178;22751 R000.0204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22180 R000.0229;22225 R000.0186;22751 R000.0208;22806 R000.0187;22914 R000.0220;22953 R000.0188;23276 R000.0209;23324 R000.0189;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04539 R000.0223;21639 R000.0224;21704 R000.0174;22104 R000.0202;22141 R000.0175;22175 R000.0217;22220 R000.0176;22748 R000.0203;22803 R000.0177;22180 R000.0225;22225 R000.0178;22751 R000.0204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;23497 R000.0226;23522 R000.0190;23623 R000.0210;23644 R000.0191;23662 R000.0221;23685 R000.0192;23722 R000.0211;23770 R000.0193;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-11029667) 67108864, degreeTerms% "00100 1;00106 -1;00317 -1;00560 -2;00706 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00106 P001.0443;00317 P001.0481;00560 P001.0478;00560 P001.0482;00706 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0569;00373 P001.0477;00560 P001.0478;00638 P001.0479;00706 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4605677) 67108864, degreeTerms% "00306 1;00307 -1;01990 -1;02454 -1;02591 -2;02845 -2;03112 -1;03358 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00307 P001.0481;01990 P001.0537;02454 P003.0965;02591 P001.0573;02845 P001.0528;02591 P001.0536;02845 P001.0570;03112 P001.0534;03358 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-497929) 16777216, degreeTerms% "00306 1;00319 -1;00894 -1;02454 -1;01464 -2;02845 -2;02294 -1;03358 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00319 P001.0481;00894 P001.0566;01464 P001.0524;01464 P001.0525;02294 P001.0526;02454 P003.0965;02845 P001.0528;02845 P001.0570;03358 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00310 P001.0571;01122 P001.0572;01464 P001.0524;02051 P001.0532;02294 P001.0526;02591 P001.0573;02845 P001.0528;03112 P001.0534;03358 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1265845) 33554432, degreeTerms% "01986 1;01990 -1;04548 -1;06174 -1;06360 -2;08823 -2;09172 -1;12113 -1;12301 -1;12351 -1;12531 -2;12610 -2;13015 -1;13374 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01990 P002.0921;04548 P002.0922;06174 P002.0923;06360 P002.0924;08823 P002.0925;06360 P002.0926;08823 P002.0927;09172 P002.0928;12113 P002.0929;12301 P002.0955;12351 R000.0231;12531 P002.0932;12610 P002.0933;12531 P002.0934;12610 P002.0935;13015 P002.0936;13374 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-154311) 67108864, degreeTerms% "01986 1;01989 -1;04793 -1;06174 -1;07113 -2;08823 -2;11993 -1;12113 -1;07222 -1;12351 -1;09822 -2;12610 -2;13063 -1;13374 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01989 P002.0921;04793 P002.0938;06174 P002.0923;07113 P002.0939;08823 P002.0925;07113 P002.0940;08823 P002.0927;11993 P002.0941;12113 P002.0929;07222 R000.0232;12351 R000.0231;09822 P002.0943;12610 P002.0933;09822 P002.0944;12610 P002.0935;13063 P002.0945;13374 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;01988 -1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;12531 -1;09822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.0948;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;01988 -1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;12531 -1;09822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.0948;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-176701) 4194304, degreeTerms% "01986 1;01987 -1;06033 -1;12301 -1;07222 -1;12351 -1;09522 -2;12531 -2;09822 -2;12610 -2;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01987 P002.0921;06033 P002.0951;12301 P002.0955;07222 R000.0232;12351 R000.0231;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;09522 P002.0952;12531 P002.0934;09822 P002.0944;12610 P002.0935;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2952921) 33554432, degreeTerms% "04544 1;04548 -1;16149 -1;16544 -1;16572 -2;17810 -2;17865 -1;21588 -1;21705 -2;22142 -2;22222 -4;22804 -4;22954 -2;23325 -2;23523 -1;23645 -1;23686 -2;23771 -2;23834 -1;23910 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04548 P002.0922;16149 R000.0166;16544 R000.0167;16572 R000.0168;17810 R000.0169;16572 R000.0170;17810 R000.0171;17865 R000.0172;21588 R000.0173;21705 R000.0174;22142 R000.0175;22222 R000.0176;22804 R000.0177;22222 R000.0178;22804 R000.0179;22954 R000.0180;23325 R000.0181;21705 R000.0182;22142 R000.0183;22222 R000.0184;22804 R000.0185;22222 R000.0186;22804 R000.0187;22954 R000.0188;23325 R000.0189;23523 R000.0190;23645 R000.0191;23686 R000.0235;23771 R000.0193;23686 R000.0233;23771 R000.0195;23834 R000.0196;23910 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-963089) 67108864, degreeTerms% "04544 1;04547 -1;16409 -1;16544 -1;17743 -2;17810 -2;21567 -1;21588 -1;22105 -2;22142 -2;22749 -4;22804 -4;23277 -2;23325 -2;23624 -1;23645 -1;23723 -2;23771 -2;23868 -1;23910 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04547 P002.0922;16409 R000.0198;16544 R000.0167;17743 R000.0199;17810 R000.0169;17743 R000.0200;17810 R000.0171;21567 R000.0201;21588 R000.0173;22105 R000.0202;22142 R000.0175;22749 R000.0203;22804 R000.0177;22749 R000.0204;22804 R000.0179;23277 R000.0205;23325 R000.0181;22105 R000.0206;22142 R000.0183;22749 R000.0207;22804 R000.0185;22749 R000.0208;22804 R000.0187;23277 R000.0209;23325 R000.0189;23624 R000.0210;23645 R000.0191;23723 R000.0211;23771 R000.0193;23723 R000.0212;23771 R000.0195;23868 R000.0213;23910 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;23800 -1;23834 -1;23868 -1;23910 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04546 R000.0214;16430 R000.0215;16572 R000.0168;17743 R000.0199;17810 R000.0169;17782 R000.0216;17865 R000.0172;21567 R000.0201;21588 R000.0173;22177 R000.0217;22222 R000.0176;22749 R000.0203;22804 R000.0177;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;22177 R000.0219;22222 R000.0184;22749 R000.0207;22804 R000.0185;22915 R000.0220;22954 R000.0188;23277 R000.0209;23325 R000.0189;23663 R000.0236;23686 R000.0235;23723 R000.0211;23771 R000.0193;23800 R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;23800 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;23277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;23800 -1;23834 -1;23868 -1;23910 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04545 R000.0223;21640 R000.0224;21705 R000.0174;22105 R000.0202;22142 R000.0175;22177 R000.0217;22222 R000.0176;22749 R000.0203;22804 R000.0177;22177 R000.0225;22222 R000.0178;22749 R000.0204;22804 R000.0179;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;23498 R000.0226;23523 R000.0190;23624 R000.0210;23645 R000.0191;23663 R000.0236;23686 R000.0235;23723 R000.0211;23771 R000.0193;23663 R000.0234;23686 R000.0233;23723 R000.0212;23771 R000.0195;23800 R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;23277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;23800 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2726735) 33554432, degreeTerms% "00092 1;00093 -1;00383 -1;00550 -1;00644 -1;00697 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00093 P001.0443;00383 P001.0483;00550 P001.0482;00644 P001.0479;00697 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-11259031) 67108864, degreeTerms% "00092 1;00101 -1;00308 -1;00550 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0443;00308 P001.0481;00544 P001.0478;00550 P001.0482;00697 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4269325) 67108864, degreeTerms% "00092 1;00096 -1;00367 -1;00644 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00096 P001.0443;00367 P001.0477;00544 P001.0478;00644 P001.0479;00697 P001.0480"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-629851) 33554432, degreeTerms% "00365 1;00366 -1;02011 -1;02466 -1;02595 -1;02887 -1;02743 -1;03002 -1;03199 -1;03445 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00366 P001.0481;02011 P001.0537;02466 P003.0965;02595 P001.0533;02887 P001.0528;02743 P001.0536;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1848869) 67108864, degreeTerms% "00365 1;00385 -1;00927 -1;02466 -1;01501 -1;02887 -1;01580 -1;03002 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00385 P001.0481;00927 P001.0566;01501 P001.0524;01580 P001.0525;02326 P001.0526;02466 P003.0965;02887 P001.0528;03002 P001.0529;03445 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (277245) 33554432, degreeTerms% "00365 1;00375 -1;01125 -1;02595 -1;01501 -1;02887 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00375 P001.0481;01125 P001.0531;01501 P001.0524;02088 P001.0532;02326 P001.0526;02595 P001.0533;02887 P001.0528;03199 P001.0534;03445 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (627785) 67108864, degreeTerms% "00365 1;00369 -1;01206 -1;02743 -1;01580 -1;03002 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00369 P001.0481;01206 P001.0535;01580 P001.0525;02088 P001.0532;02326 P001.0526;02743 P001.0536;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2728937) 67108864, degreeTerms% "02006 1;02011 -1;04554 -1;06188 -1;06346 -1;08837 -1;06381 -1;08886 -1;09153 -1;12131 -1;12306 -1;12356 -1;12532 -1;12624 -1;12576 -1;12720 -1;13022 -1;13381 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02011 P002.0921;04554 P002.0922;06188 P002.0923;06346 P002.0924;08837 P002.0925;06381 P002.0926;08886 P002.0927;09153 P002.0928;12131 P002.0929;12306 P002.0955;12356 R000.0231;12532 P003.0963;12624 P002.0933;12576 P002.0934;12720 P002.0935;13022 P002.0936;13381 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03440
end
